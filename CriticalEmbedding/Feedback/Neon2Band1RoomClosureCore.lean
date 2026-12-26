import CriticalEmbedding.Feedback.Neon2Stage0WeightedJets
import CriticalEmbedding.Feedback.Neon2Band0TriangleSources
import CriticalEmbedding.Feedback.Neon2TwoBandRegisterTransport
import CriticalEmbedding.Feedback.Neon2TwoBandRoomTransport
import CriticalEmbedding.Feedback.Neon2Band1DensityFloor
import CriticalEmbedding.Coefficients.NativeChargedPrimaryReceivers
import CriticalEmbedding.Coefficients.NativeChargedGridComponentJets
import CriticalEmbedding.Coefficients.NativeRadialMomentSlotGrids
import CriticalEmbedding.Coefficients.NativeElectionScalarEntries

/-!
# Stage-2 Band-1 Room Closure Core (`Neon2Band1RoomClosureCore`)

Abstract room-parameterized core of `stage2_band1_primary_and_mean_of_radial_rooms`, factored
cleanly over opaque `(R₂, E₀₂)` so Lean never unfolds `originalSpatialSiteRoom_withDemand`
during elaboration of the component-jet, receiver, mean-source, and relabeling proofs:
- `stage2MeanSourceCoeff`
- `stage2_band1_primary_and_mean_on_room`
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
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
open CriticalEmbedding.Feedback.Neon2Stage0GaussianBridge
open CriticalEmbedding.Feedback.Neon2Band0Stage0Closure

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev coreDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2300] coreDualSeminorm

private abbrev coreFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev coreFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] coreFormNorm coreFormSeminorm

private abbrev coreFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] coreFormSpace

private abbrev coreReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2300] coreReaderNorm

universe u v

section Stage2Band1Core

/-- Explicit pre-state Stage-2 mean source coefficient, depending ONLY on the pre-state
parameters `(site.atlas, geometry, j₀, stage, m, p₂, J₂, sheets, rate, value, mass, joint, M₀, γ, slow, rowCost, inverseCost)`
(ZERO dependence on `T_unit` or `p`!). -/
def stage2MeanSourceCoeff {n : ℕ} {M : Type u}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M]
    {«ι» : Type v} [Fintype «ι»] [DecidableEq «ι»]
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (stage m p₂ J₂ sheets : ℕ)
    (rate value mass joint M₀ γ slow rowCost inverseCost : ℝ)
    (hratePos : 0 < rate) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) : ℝ≥0 :=
  let depth := nativeGridFeedbackDepth n stage
  let grade := quarticFeedbackBase m depth (0 : Fin 2).castSucc
  let Jₘ := grade + 2
  let geometry : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
  let scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ *
    (1 + ‖integerFeedbackStressRead j₀‖)
  let fees₂ := physicalSolvedSourcePrices site.atlas geometry j₀ J₂ sheets
    (‖integerFeedbackStressRead j₀‖ * 1) mass joint rate value M₀ γ slow scalar₂ hratePos hγ
  let invFee : ℝ := max 0 inverseCost
  let A_amp : ℝ := materialNativeAmplitudePrice site.atlas geometry (Jₘ + 2)
  let targetFee : Fin (p₂ + 1) → ℝ := fun j => (fees₂ j.val).1
  let densityFee : Fin (p₂ + 1) → ℝ := fun j => |(fees₂ j.val).2|
  let primaryFee : Fin (p₂ + 1) → ℝ := fun j =>
    (1 + mass * densityFee j) *
      band0MaterialCoeffPrice n sheets (Jₘ + 1) 0 A_amp mass joint rate value hratePos
  let meanFee : Fin (p₂ + 1) → ℝ := fun j =>
    max 0 (originalMeanGeometryFee (h := criticalDim n - n) j₀ Jₘ rowCost 2 invFee *
      ((2 : ℝ) ^ (Jₘ + 1) * (2 ^ (Jₘ + 1) * A_amp * A_amp) * targetFee j +
        ‖integerFeedbackStressRead j₀‖ * primaryFee j))
  ((physicalMaterialOverlap (n := n) M «ι» : ℝ) *
    (normalMeanChartPrice site Jₘ : ℝ) * (∑ j : Fin (p₂ + 1), meanFee j)).toNNReal

private theorem stage2_band1_ratios {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {«ι» : Type v} [Fintype «ι»]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (hsiteExp : site.exponent = blockExponent stage + 2 * par.β)
    (d₀ : {t : ℝ // 0 < t}) (hd₀Eq : (d₀ : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage))
    (step₁ : {t : ℝ // 0 < t}) (hstep₁ : (step₁ : ℝ) = Real.sqrt site.δ * site.amplitude ^ par.β) :
    let d₁ : {t : ℝ // 0 < t} := ⟨Real.sqrt site.δ, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (d₁ : ℝ) / (d₀ : ℝ) = site.amplitude ^ par.β ∧
    (d₁ : ℝ) ≤ (d₀ : ℝ) ∧
    (step₁ : ℝ) / (d₁ : ℝ) = site.amplitude ^ par.β ∧
    (step₁ : ℝ) ≤ (d₁ : ℝ) ∧
    site.δ ≤ 1 := by
  intro d₁
  have hRatioEq : (d₁ : ℝ) / (d₀ : ℝ) = site.amplitude ^ par.β := by
    change Real.sqrt site.δ / (d₀ : ℝ) = _
    rw [hd₀Eq]
    have hδeq : site.δ = site.amplitude ^ blockExponent stage * (site.amplitude ^ par.β) ^ 2 := by
      change site.amplitude ^ site.exponent = _
      rw [hsiteExp, Real.rpow_add site.positive, mul_comm (2 : ℝ) par.β,
        Real.rpow_mul site.positive.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hδeq, Real.sqrt_mul (Real.rpow_nonneg site.positive.le _),
      Real.sqrt_sq (Real.rpow_nonneg site.positive.le _)]
    have hd₀Pos : 0 < Real.sqrt (site.amplitude ^ blockExponent stage) :=
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)
    field_simp [hd₀Pos.ne']
  have hd₁LeD₀ : (d₁ : ℝ) ≤ (d₀ : ℝ) := by
    have h1 : (d₁ : ℝ) / (d₀ : ℝ) ≤ 1 := by
      rw [hRatioEq]; exact Real.rpow_le_one site.positive.le site.small par.beta_pos.le
    exact (div_le_one d₀.property).mp h1
  have hStepRatioEq : (step₁ : ℝ) / (d₁ : ℝ) = site.amplitude ^ par.β := by
    change (step₁ : ℝ) / Real.sqrt site.δ = _
    rw [hstep₁]
    exact mul_div_cancel_left₀ _ d₁.property.ne'
  have hStepLeD₁ : (step₁ : ℝ) ≤ (d₁ : ℝ) := by
    change (step₁ : ℝ) ≤ Real.sqrt site.δ
    rw [hstep₁]
    exact mul_le_of_le_one_right d₁.property.le
      (Real.rpow_le_one site.positive.le site.small par.beta_pos.le)
  have hδLeOne : site.δ ≤ 1 := by
    change site.amplitude ^ site.exponent ≤ 1
    rw [hsiteExp]
    exact Real.rpow_le_one site.positive.le site.small
      (by linarith only [blockExponent_pos stage, par.beta_pos])
  exact ⟨hRatioEq, hd₁LeD₀, hStepRatioEq, hStepLeD₁, hδLeOne⟩

/-- Abstract room-level Stage-2 Band-1 component jets & density jets (zero unfolding of `withDemand`). -/
private theorem stage2_band1_component_jets_on_room {n : ℕ} {M : Type u}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M]
    {«ι» : Type v} [Fintype «ι»] [DecidableEq «ι»]
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {site₂ : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    {H₀ : «ι» → Type*}
    {own : M → «ι»} {chart : «ι» → M}
    (stage order p₂ grade J₂ degree slots sheets : ℕ)
    (radius rate value mass joint M₀ γ slow angleCost coord epsAt : ℝ)
    (hradiusNN : 0 ≤ radius) (hratePos : 0 < rate) (hMassOne : 1 ≤ mass)
    (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) (hOneSlow : 1 ≤ slow) (hOneCoord : 1 ≤ coord)
    (hcharts : ∀ i, (site₂.atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ, E n) (chart i))
    (hcover : ∀ i, originalCutoffBody site₂.atlas chart i ⊆ interior (site₂.window i))
    (par : PhysicalFeedbackParameters n stage)
    (hsiteExp : site₂.exponent = blockExponent stage + 2 * par.β)
    (hShape : grade + p₂ + 5 ≤ J₂)
    (R₂ : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) (Hh := H₀ (own xm)) site₂ (own xm) j₀ met
      (constRadialLaw H₀ (own xm)) (constRadialBody H₀ (own xm))
      (radius * site₂.amplitude ^ par.β) xm)
    (E₀₂ : ReachedGaussianPartition
      (H := H₀) (law := constRadialLaw H₀) (body := constRadialBody H₀) R₂)
    (d₀ : {t : ℝ // 0 < t}) (hd₀Eq : (d₀ : ℝ) = Real.sqrt (site₂.amplitude ^ blockExponent stage))
    (hd₀One : (d₀ : ℝ) ≤ 1)
    (hBumps₂ : E₀₂.PhysicalBumps R₂ d₀)
    (hDemandJet : ∀ o : «ι», ForcingJet J₂ d₀ (site₂.chart o).target (site₂.obs o)
      (chartTensorField (site₂.chart o) site₂.demand.val) 1)
    (m₀ : ↥E₀₂.labels → ℕ) (slotsEq : ∀ i, Fin (m₀ i) ≃ Fin (R₂ i.val).packet.count)
    (hSize : ∀ i, m₀ i ≤ sheets)
    (hCount : ∀ i : ↥E₀₂.labels, (R₂ i.val).packet.count ≤ sheets)
    (hCut₂ : ∀ i : ↥E₀₂.labels, (R₂ i.val).ground.cut = physicalGroundCutoff n)
    (hObsDom₂ : ∀ i : ↥E₀₂.labels, (E₀₂.equation R₂ i).domain ⊆ site₂.obs (own i.val))
    (hDamp₂ : ∀ i : ↥E₀₂.labels,
      (R₂ i.val).packet.PolynomialGaussianBounds (radius * site₂.amplitude ^ par.β) rate value)
    (hLawMass : ∀ i : ↥E₀₂.labels,
      (compactMaterialHaar (R₂ i.val).packet.commonBody (R₂ i.val).packet.commonHaar).real Set.univ ≤ mass)
    (hSheetMass : ∀ (i : ↥E₀₂.labels) a, ((R₂ i.val).packet.density a : ℝ) ≤ mass)
    (hNorm₂ : ∀ i : ↥E₀₂.labels, ∀ z ∈ (E₀₂.equation R₂ i).domain,
      ‖(R₂ i.val).packet.templateRaw (slotsEq i) z‖ ≤ M₀)
    (hMargin₂ : ∀ i : ↥E₀₂.labels, ∀ z ∈ (E₀₂.equation R₂ i).domain, ∀ a : Fin (m₀ i),
      ∀ u : E n, ‖u‖ = 1 →
        let p := (R₂ i.val).packet.templateRaw (slotsEq i) z a
        ∃ q, γ ≤ inner ℝ (p.2.1 (p.1 q)) u)
    (hRawJet₂ : ∀ i : ↥E₀₂.labels,
      WeightedJetBound J₂ d₀ (E₀₂.equation R₂ i).domain ((R₂ i.val).packet.templateRaw (slotsEq i)) slow)
    (hGaussJet₂ : ∀ (i : ↥E₀₂.labels) K, K ⊆ (R₂ i.val).packet.window →
      (R₂ i.val).packet.JointCoefficientPrice J₂ d₀ K joint)
    (hFrozen₂ : ∀ i : ↥E₀₂.labels, ∀ k ≤ grade,
      (R₂ i.val).packet.FrozenAngularJets (degree + 1 + k) angleCost)
    (arity : ∀ i : ↥E₀₂.labels, Fin (R₂ i.val).packet.count → ℕ)
    (layout : ∀ i, (R₂ i.val).packet.arity = fun j => arity i j + 1)
    (hForward : ∀ i, ‖(nativeMomentEuclidean (fun j => arity i j + 1)).toContinuousLinearMap‖ ≤ coord)
    (hBackward : ∀ i, ‖(nativeMomentEuclidean (fun j => arity i j + 1)).symm.toContinuousLinearMap‖ ≤ coord)
    (hAdmits₂ : ∀ i a, E₀₂.admitsBand R₂ order par site₂.exponent site₂.amplitude i a)
    (step₁ : {t : ℝ // 0 < t}) (hstep₁ : (step₁ : ℝ) = Real.sqrt site₂.δ * site₂.amplitude ^ par.β)
    (packets₂ : ∀ i : ↥E₀₂.labels, Fin (Fintype.card (E₀₂.chargedGridIndex R₂ i step₁)) →
      RadialFixedMomentPacket (arity i) degree slots)
    (hBudget₂ :
      let geometry : MixedPriceGeometry site₂.atlas := ⟨site₂.window, site₂.closed, site₂.inside⟩
      let scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ *
        (1 + ‖integerFeedbackStressRead j₀‖)
      let fees₂ := physicalSolvedSourcePrices site₂.atlas geometry j₀ J₂ sheets
        (‖integerFeedbackStressRead j₀‖ * 1) mass joint rate value M₀ γ slow scalar₂ hratePos hγ
      let tail₂ : ℝ := 1 + ∑ s : Fin p₂, |(fees₂ (s.val + 1)).2|
      let Ngrid := fixedPrimaryMeshOrder par p₂
      let gridFee := physicalFrozenGridPairFee site₂.atlas geometry p₂ grade Ngrid sheets par mass
        joint rate value hratePos (fun j => (fees₂ j).2)
      let contFee := physicalPositivePrimaryPairFee site₂.atlas geometry p₂ grade sheets par mass
        joint rate value hratePos (fun j => (fees₂ j).2)
      let angFee := physicalMomentPairFee site₂.atlas geometry p₂ grade degree sheets par rate value
        mass angleCost coord hratePos fees₂
      site₂.amplitude ^ par.β * tail₂ ≤ 1 / 2 ∧
      (radius * site₂.amplitude ^ par.β) ^ (degree + 1) * angFee ≤ epsAt * site₂.amplitude ^ (9 / 8 : ℝ) ∧
      ((site₂.amplitude ^ par.β) ^ (p₂ + 1) + (site₂.amplitude ^ par.β) ^ Ngrid) * gridFee +
        epsAt * site₂.amplitude ^ (9 / 8 : ℝ) ≤ 2 * epsAt * site₂.amplitude ^ (9 / 8 : ℝ) ∧
      contFee * (site₂.amplitude ^ par.β) ^ (p₂ + 1) ≤ epsAt * site₂.amplitude ^ (9 / 8 : ℝ)) :
    let geometry : MixedPriceGeometry site₂.atlas := ⟨site₂.window, site₂.closed, site₂.inside⟩
    let scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ *
      (1 + ‖integerFeedbackStressRead j₀‖)
    let fees₂ := physicalSolvedSourcePrices site₂.atlas geometry j₀ J₂ sheets
      (‖integerFeedbackStressRead j₀‖ * 1) mass joint rate value M₀ γ slow scalar₂ hratePos hγ
    let d₁ : {t : ℝ // 0 < t} := ⟨Real.sqrt site₂.δ, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site₂.positive _)⟩
    let band₁ : site₂.exponent = blockExponent stage ∨ site₂.exponent = blockExponent stage + 2 * par.β :=
      Or.inr hsiteExp
    let atoms₂ := fun i l => ReachedGaussianPartition.radialSiteMomentAtoms (H := H₀) (owner := own)
      R₂ E₀₂ order i (arity i) (layout i) (packets₂ i l)
    let prim₂ := fun i => ReachedGaussianPartition.chargedGridPrimary (H := H₀) (owner := own)
      (law := constRadialLaw H₀) (body := constRadialBody H₀)
      R₂ E₀₂ order p₂ scalar₂ par band₁ i d₁ step₁
    (∀ k ≤ J₂, ∀ i : ↥E₀₂.labels,
      WeightedJetBound (J₂ - k) d₀ (E₀₂.equation R₂ i).domain
        (fun z => (d₀ : ℝ) ^ k • (E₀₂.sharedTargets R₂ order scalar₂ k).chartRead i z) (fees₂ k).1 ∧
      ∀ a, WeightedJetBound (J₂ - k) d₀ (E₀₂.equation R₂ i).domain
        (fun z => (d₀ : ℝ) ^ k • (E₀₂.sharedTargets R₂ order scalar₂ k).densityRead R₂ E₀₂ order k scalar₂ i a z)
        (fees₂ k).2) ∧
    (∀ o : «ι», ∀ z ∈ site₂.obs o, z ∈ CenteredGaussianMenu.sourceInterior site₂ o →
      ∀ k ≤ grade, ∀ u v : E n,
        let e := site₂.chart o
        let physical := fun y => ∑ i : ↥E₀₂.labels, chartTensorField e
          (E₀₂.integratedRoomTensor R₂ order p₂ scalar₂ par band₁ i d₁).val y
        let sampled := fun y => ∑ i : ↥E₀₂.labels, ∑ l, (atoms₂ i l).diagonal (prim₂ i l) e y
        let leading := chartTensorField e site₂.demand.val - chartTensorField e
          (linearStrain (I := 𝓘(ℝ, E n)) site₂.σ site₂.reference
            (E₀₂.triangleMean R₂ order p₂ scalar₂ d₁).field)
        Nonempty (QuarticComponentJet (fun y => (physical y - sampled y) u v) z k
          (site₂.amplitude ^ site₂.exponent)
          (((2 * epsAt) * site₂.amplitude ^ (9 / 8 : ℝ)) * (‖u‖ * ‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y => (leading y - physical y) u v) z k
          (site₂.amplitude ^ site₂.exponent)
          ((epsAt * site₂.amplitude ^ (9 / 8 : ℝ)) * (‖u‖ * ‖v‖)))) := by
  intro geometry scalar₂ fees₂ d₁ band₁ atoms₂ prim₂
  have hp₂LeJ₂ : p₂ ≤ J₂ := by omega
  obtain ⟨hRatioEq, hd₁LeD₀, hStepRatioEq, hStepLeD₁, _⟩ :=
    stage2_band1_ratios site₂ stage par hsiteExp d₀ hd₀Eq step₁ hstep₁
  obtain ⟨hJets₂, hFloor₂_imp⟩ :=
    stage2_band1_density_floor_and_jets E₀₂ stage order p₂ J₂ sheets hp₂LeJ₂ par hsiteExp
      d₀ hd₀Eq hd₀One hBumps₂ site₂.smallScale rate value mass joint M₀ γ slow hratePos hMassOne hM₀
      hγ hOneSlow m₀ slotsEq hSize hCut₂ hDamp₂ hLawMass hSheetMass hObsDom₂ hNorm₂ hMargin₂
      hRawJet₂ hGaussJet₂ hDemandJet
  have hFloor₂ := hFloor₂_imp hBudget₂.1
  have hRadNN : 0 ≤ radius * site₂.amplitude ^ par.β :=
    mul_nonneg hradiusNN (Real.rpow_nonneg site₂.positive.le _)
  have hAngRaw := ReachedGaussianPartition.radial_site_moment_observer_error (H := H₀) (owner := own)
    R₂ E₀₂ order p₂ grade J₂ degree slots sheets
    hp₂LeJ₂ scalar₂ par band₁ site₂.positive rate value mass angleCost coord hratePos hRadNN
    hCount hCut₂ hDamp₂ hLawMass hSheetMass arity layout hFrozen₂ hOneCoord hForward hBackward
    d₀ hBumps₂ site₂.smallScale step₁ hd₁LeD₀ hd₀One hStepLeD₁ hAdmits₂ fees₂
    (fun i a k hk => (hJets₂ k (hk.trans hp₂LeJ₂) i).2 a)
    (fun i a z => by rw [E₀₂.actualStrength_eq R₂ order p₂ scalar₂ i a _ z]; exact hFloor₂ i a z)
    packets₂
  have hAngObs : ∀ o : «ι», let ob := site₂.chart o
      let sampled := fun z => ∑ i : ↥E₀₂.labels, ∑ l, (atoms₂ i l).diagonal (prim₂ i l) ob z
      let grid := fun z => ∑ i : ↥E₀₂.labels, E₀₂.chargedGridObserverMean R₂ order p₂ scalar₂ par band₁ i d₁ step₁ ob z
      ∀ z ∈ site₂.obs o, ∀ k ≤ grade,
        (site₂.amplitude ^ site₂.exponent) ^ k * ‖iteratedFDeriv ℝ k (sampled - grid) z‖ ≤
          epsAt * site₂.amplitude ^ (9 / 8 : ℝ) := by
    have hObsIn : ∀ o : «ι», site₂.obs o ⊆ CenteredGaussianMenu.sourceInterior site₂ o :=
      observed_inside_physical_source site₂ chart hcharts hcover
    have hAngFeeLe :
        physicalMomentObserverFee site₂.atlas geometry p₂ grade degree sheets rate value
          (2 * par.β / site₂.exponent) mass angleCost coord hratePos (physical_band_radius par band₁).1 fees₂ ≤
          physicalMomentPairFee site₂.atlas geometry p₂ grade degree sheets par rate value
            mass angleCost coord hratePos fees₂ := by
      have hSub : ∀ (x : ℝ) (hx : x = blockExponent stage + 2 * par.β),
          physicalMomentObserverFee site₂.atlas geometry p₂ grade degree sheets rate value (2 * par.β / x)
            mass angleCost coord hratePos (physical_band_radius par (Or.inr hx)).1 fees₂ ≤
            physicalMomentPairFee site₂.atlas geometry p₂ grade degree sheets par rate value
              mass angleCost coord hratePos fees₂ := by
        rintro _ rfl
        unfold physicalMomentPairFee
        exact (le_max_right _ _).trans (le_max_right _ _)
      exact hSub site₂.exponent hsiteExp
    intro o ob sampled grid z hz k hk
    have hpt := (hAngRaw o).2 k hk z (hObsIn o hz)
    exact hpt.trans (le_trans (mul_le_mul_of_nonneg_left hAngFeeLe (pow_nonneg hRadNN _)) hBudget₂.2.1)
  let Ngrid := fixedPrimaryMeshOrder par p₂
  have hLeftCap :
      (((d₁ : ℝ) / (d₀ : ℝ)) ^ (p₂ + 1) + ((step₁ : ℝ) / (d₁ : ℝ)) ^ Ngrid) *
        physicalFrozenGridPairFee site₂.atlas geometry p₂ grade
          Ngrid sheets par mass joint rate value hratePos (fun j => (fees₂ j).2) +
        epsAt * site₂.amplitude ^ (9 / 8 : ℝ) ≤ (2 * epsAt) * site₂.amplitude ^ (9 / 8 : ℝ) := by
    rw [hRatioEq, hStepRatioEq]
    exact hBudget₂.2.2.1
  have hRightCap :
      physicalPositivePrimaryPairFee site₂.atlas geometry p₂ grade
        sheets par mass joint rate value hratePos (fun j => (fees₂ j).2) *
        ((d₁ : ℝ) / (d₀ : ℝ)) ^ (p₂ + 1) ≤ epsAt * site₂.amplitude ^ (9 / 8 : ℝ) := by
    rw [hRatioEq]
    exact hBudget₂.2.2.2
  have hComponents :=
    E₀₂.charged_grid_component_jets_of_site_atoms R₂ order p₂ grade J₂ Ngrid hShape scalar₂
      sheets hCount hCut₂ par band₁ site₂.positive rate value hratePos hDamp₂ d₀ hd₀One hBumps₂
      site₂.smallScale mass joint hMassOne (fun j => (fees₂ j).2) step₁ (2 * epsAt) epsAt
      (epsAt * site₂.amplitude ^ (9 / 8 : ℝ)) hLeftCap hRightCap hLawMass hSheetMass hGaussJet₂
      (fun i j hj => (hJets₂ j (hj.trans hp₂LeJ₂) i).2) hAdmits₂ hd₁LeD₀ hStepLeD₁ hFloor₂
      atoms₂ hAngObs
  exact ⟨hJets₂, hComponents⟩

/-- Abstract room-level construction of `mean₀_left : MaterialGridMeanData` on the swapped register. -/
private theorem stage2_band1_mean_data_left_on_room {n : ℕ} {M : Type u}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M]
    {«ι» : Type v} [Fintype «ι»] [DecidableEq «ι»]
    {codim₁ : ℕ} {BIdx F₁ : Type*} [Fintype BIdx] [DecidableEq BIdx]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (normal : Module.Basis BIdx ℝ F₁)
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {site₂ : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    {H₀ : «ι» → Type*}
    {own : M → «ι»} {chart : «ι» → M}
    (stage m order p₂ J₂ degree slots sheets ν : ℕ)
    (rates : Fin 3 → MixedInverseRates) (raw₂ : NativeGridSeedCosts)
    (radius rate value mass joint M₀ γ slow rowCost inverseCost epsAt : ℝ)
    (hratePos : 0 < rate) (hMassOne : 1 ≤ mass) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ)
    (hcharts : ∀ i, (site₂.atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ, E n) (chart i))
    (hcover : ∀ i, originalCutoffBody site₂.atlas chart i ⊆ interior (site₂.window i))
    (par : PhysicalFeedbackParameters n stage)
    (hActEq : pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site₂.atlas
      ⟨site₂.window, site₂.closed, site₂.inside⟩ stage m rates raw₂ = par)
    (hsiteExp : site₂.exponent = blockExponent stage + 2 * par.β)
    (hShape : quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + p₂ + 5 ≤ J₂)
    (R₂ : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) (Hh := H₀ (own xm)) site₂ (own xm) j₀ met
      (constRadialLaw H₀ (own xm)) (constRadialBody H₀ (own xm))
      (radius * site₂.amplitude ^ par.β) xm)
    (E₀₂ : ReachedGaussianPartition
      (H := H₀) (law := constRadialLaw H₀) (body := constRadialBody H₀) R₂)
    (d₀ : {t : ℝ // 0 < t}) (hd₀Eq : (d₀ : ℝ) = Real.sqrt (site₂.amplitude ^ blockExponent stage))
    (hd₀One : (d₀ : ℝ) ≤ 1)
    (hBumps₂ : E₀₂.PhysicalBumps R₂ d₀)
    (hCount : ∀ i : ↥E₀₂.labels, (R₂ i.val).packet.count ≤ sheets)
    (hCut₂ : ∀ i : ↥E₀₂.labels, (R₂ i.val).ground.cut = physicalGroundCutoff n)
    (hDamp₂ : ∀ i : ↥E₀₂.labels,
      (R₂ i.val).packet.PolynomialGaussianBounds (radius * site₂.amplitude ^ par.β) rate value)
    (hLawMass : ∀ i : ↥E₀₂.labels,
      (compactMaterialHaar (R₂ i.val).packet.commonBody (R₂ i.val).packet.commonHaar).real Set.univ ≤ mass)
    (hSheetMass : ∀ (i : ↥E₀₂.labels) a, ((R₂ i.val).packet.density a : ℝ) ≤ mass)
    (hGaussJet₂ : ∀ (i : ↥E₀₂.labels) K, K ⊆ (R₂ i.val).packet.window →
      (R₂ i.val).packet.JointCoefficientPrice J₂ d₀ K joint)
    (hRowJets₂ : ∀ i : ↥E₀₂.labels,
      let Jₘ := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + 2
      WeightedJetBound (Jₘ + 1) d₀ (R₂ i.val).packet.window (R₂ i.val).normal.row rowCost ∧
      WeightedJetBound (Jₘ + 1) d₀ (R₂ i.val).packet.window (R₂ i.val).normal.frame 2 ∧
      ∀ z ∈ (R₂ i.val).packet.window, FullMetricRowJetPrice met ν inverseCost ((R₂ i.val).normal.row z))
    (arity : ∀ i : ↥E₀₂.labels, Fin (R₂ i.val).packet.count → ℕ)
    (layout : ∀ i, (R₂ i.val).packet.arity = fun j => arity i j + 1)
    (step₁ : {t : ℝ // 0 < t}) (hstep₁ : (step₁ : ℝ) = Real.sqrt site₂.δ * site₂.amplitude ^ par.β)
    (packets₂ : ∀ i : ↥E₀₂.labels, Fin (Fintype.card (E₀₂.chargedGridIndex R₂ i step₁)) →
      RadialFixedMomentPacket (arity i) degree slots)
    (hRawMean0Loss : (raw₂.mean 0).loss = 0)
    (hRawMean0Bought :
      let depth := nativeGridFeedbackDepth n stage
      let grade := quarticFeedbackBase m depth (0 : Fin 2).castSucc
      let Jₘ := grade + 2
      let geometry : MixedPriceGeometry site₂.atlas := ⟨site₂.window, site₂.closed, site₂.inside⟩
      let scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ *
        (1 + ‖integerFeedbackStressRead j₀‖)
      let fees₂ := physicalSolvedSourcePrices site₂.atlas geometry j₀ J₂ sheets
        (‖integerFeedbackStressRead j₀‖ * 1) mass joint rate value M₀ γ slow scalar₂ hratePos hγ
      let invFee : ℝ := max 0 inverseCost
      let A_amp : ℝ := materialNativeAmplitudePrice site₂.atlas geometry (Jₘ + 2)
      let targetFee : Fin (p₂ + 1) → ℝ := fun j => (fees₂ j.val).1
      let densityFee : Fin (p₂ + 1) → ℝ := fun j => |(fees₂ j.val).2|
      let primaryFee : Fin (p₂ + 1) → ℝ := fun j =>
        (1 + mass * densityFee j) *
          band0MaterialCoeffPrice n sheets (Jₘ + 1) 0 A_amp mass joint rate value hratePos
      let meanFee : Fin (p₂ + 1) → ℝ := fun j =>
        max 0 (originalMeanGeometryFee (h := criticalDim n - n) j₀ Jₘ rowCost 2 invFee *
          ((2 : ℝ) ^ (Jₘ + 1) * (2 ^ (Jₘ + 1) * A_amp * A_amp) * targetFee j +
            ‖integerFeedbackStressRead j₀‖ * primaryFee j))
      (physicalMaterialOverlap (n := n) M «ι» : ℝ) * (normalMeanChartPrice site₂ Jₘ : ℝ) *
        (∑ j : Fin (p₂ + 1), meanFee j) ≤ ((raw₂.mean 0).coefficient : ℝ))
    (hRawMovement :
      ((quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + 3 : ℕ) : ℝ≥0) *
        (raw₂.mean 0).coefficient ≤ raw₂.meanMovement 0)
    (hMeanErrRaw : 2 * epsAt + epsAt ≤ (raw₂.meanError 0 : ℝ))
    (hJets₂ :
      let geometry : MixedPriceGeometry site₂.atlas := ⟨site₂.window, site₂.closed, site₂.inside⟩
      let scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ *
        (1 + ‖integerFeedbackStressRead j₀‖)
      let fees₂ := physicalSolvedSourcePrices site₂.atlas geometry j₀ J₂ sheets
        (‖integerFeedbackStressRead j₀‖ * 1) mass joint rate value M₀ γ slow scalar₂ hratePos hγ
      ∀ k ≤ J₂, ∀ i : ↥E₀₂.labels,
        WeightedJetBound (J₂ - k) d₀ (E₀₂.equation R₂ i).domain
          (fun z => (d₀ : ℝ) ^ k • (E₀₂.sharedTargets R₂ order scalar₂ k).chartRead i z) (fees₂ k).1 ∧
        ∀ a, WeightedJetBound (J₂ - k) d₀ (E₀₂.equation R₂ i).domain
          (fun z => (d₀ : ℝ) ^ k • (E₀₂.sharedTargets R₂ order scalar₂ k).densityRead R₂ E₀₂ order k scalar₂ i a z)
          (fees₂ k).2)
    (hComponents :
      let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
      let scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ *
        (1 + ‖integerFeedbackStressRead j₀‖)
      let d₁ : {t : ℝ // 0 < t} := ⟨Real.sqrt site₂.δ, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site₂.positive _)⟩
      let band₁ : site₂.exponent = blockExponent stage ∨ site₂.exponent = blockExponent stage + 2 * par.β :=
        Or.inr hsiteExp
      let atoms₂ := fun i l => E₀₂.radialSiteMomentAtoms R₂ order i (arity i) (layout i) (packets₂ i l)
      let prim₂ := fun i => E₀₂.chargedGridPrimary R₂ order p₂ scalar₂ par band₁ i d₁ step₁
      ∀ o : «ι», ∀ z ∈ site₂.obs o, z ∈ CenteredGaussianMenu.sourceInterior site₂ o →
        ∀ k ≤ grade, ∀ u v : E n,
          let e := site₂.chart o
          let physical := fun y => ∑ i : ↥E₀₂.labels, chartTensorField e
            (E₀₂.integratedRoomTensor R₂ order p₂ scalar₂ par band₁ i d₁).val y
          let sampled := fun y => ∑ i : ↥E₀₂.labels, ∑ l, (atoms₂ i l).diagonal (prim₂ i l) e y
          let leading := chartTensorField e site₂.demand.val - chartTensorField e
            (linearStrain (I := 𝓘(ℝ, E n)) site₂.σ site₂.reference
              (E₀₂.triangleMean R₂ order p₂ scalar₂ d₁).field)
          Nonempty (QuarticComponentJet (fun y => (physical y - sampled y) u v) z k
            (site₂.amplitude ^ site₂.exponent)
            (((2 * epsAt) * site₂.amplitude ^ (9 / 8 : ℝ)) * (‖u‖ * ‖v‖))) ∧
          Nonempty (QuarticComponentJet (fun y => (leading y - physical y) u v) z k
            (site₂.amplitude ^ site₂.exponent)
            ((epsAt * site₂.amplitude ^ (9 / 8 : ℝ)) * (‖u‖ * ‖v‖))))
    (phaseSwap : (ℕ ⊕ ℕ) → M → ℝ) (waveSwap : (ℕ ⊕ ℕ) → ℝ) :
    let depth := nativeGridFeedbackDepth n stage
    let grade := quarticFeedbackBase m depth (0 : Fin 2).castSucc
    let scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ *
      (1 + ‖integerFeedbackStressRead j₀‖)
    let d₁ : {t : ℝ // 0 < t} := ⟨Real.sqrt site₂.δ, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site₂.positive _)⟩
    let band₁ : site₂.exponent = blockExponent stage ∨ site₂.exponent = blockExponent stage + 2 * par.β :=
      Or.inr hsiteExp
    let atoms₂ := fun i l => ReachedGaussianPartition.radialSiteMomentAtoms (H := H₀) (owner := own)
      R₂ E₀₂ order i (arity i) (layout i) (packets₂ i l)
    let prim₂ := fun i => ReachedGaussianPartition.chargedGridPrimary (H := H₀) (owner := own)
      (law := constRadialLaw H₀) (body := constRadialBody H₀)
      R₂ E₀₂ order p₂ scalar₂ par band₁ i d₁ step₁
    let P₀_left : MixedPhysicalWeight (ℕ ⊕ ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms₂ prim₂ (fun _ => (d₁ : ℝ) ^ 2), sampledPrimaryLabel⟩
    ∃ mean₀_left : MaterialGridMeanData (q := codim₁) j₀ dual normal site₂ phaseSwap waveSwap
        stage m rates raw₂ P₀_left P₀_left P₀_left (0 : Fin 2).castSucc,
      ∀ a z, mean₀_left.value a z =
        ((((grade + 3 : ℕ) : ℝ≥0) * (raw₂.mean 0).coefficient : ℝ≥0) : ℝ) * site₂.δ ^ (-3 / 2 : ℝ) := by
  intro depth grade scalar₂ d₁ band₁ atoms₂ prim₂ P₀_left
  let geometry : MixedPriceGeometry site₂.atlas := ⟨site₂.window, site₂.closed, site₂.inside⟩
  let Jₘ := grade + 2
  have hp₂LeJ₂ : p₂ ≤ J₂ := by dsimp only [Jₘ, grade, depth] at *; omega
  have hJmLeJ₂ : Jₘ + 1 ≤ J₂ := by dsimp only [Jₘ, grade, depth] at *; omega
  have hJmSub : ∀ j ≤ p₂, Jₘ + 1 ≤ J₂ - j := fun j hj => by dsimp only [Jₘ, grade, depth] at *; omega
  obtain ⟨_, hd₁LeD₀, _, _, hδLeOne⟩ :=
    stage2_band1_ratios site₂ stage par hsiteExp d₀ hd₀Eq step₁ hstep₁
  let fees₂ := physicalSolvedSourcePrices site₂.atlas geometry j₀ J₂ sheets
    (‖integerFeedbackStressRead j₀‖ * 1) mass joint rate value M₀ γ slow scalar₂ hratePos hγ
  let invFee : ℝ := max 0 inverseCost
  have hInvNN : 0 ≤ invFee := le_max_left 0 inverseCost
  let A_amp : ℝ := materialNativeAmplitudePrice site₂.atlas geometry (Jₘ + 2)
  let targetFee : Fin (p₂ + 1) → ℝ := fun j => (fees₂ j.val).1
  let densityFee : Fin (p₂ + 1) → ℝ := fun j => |(fees₂ j.val).2|
  let primaryFee : Fin (p₂ + 1) → ℝ := fun j =>
    (1 + mass * densityFee j) *
      band0MaterialCoeffPrice n sheets (Jₘ + 1) 0 A_amp mass joint rate value hratePos
  let meanFee : Fin (p₂ + 1) → ℝ := fun j =>
    max 0 (originalMeanGeometryFee (h := criticalDim n - n) j₀ Jₘ rowCost 2 invFee *
      ((2 : ℝ) ^ (Jₘ + 1) * (2 ^ (Jₘ + 1) * A_amp * A_amp) * targetFee j +
        ‖integerFeedbackStressRead j₀‖ * primaryFee j))
  have hMeanFeeNN : ∀ j, 0 ≤ meanFee j := fun j => le_max_left _ _
  let I₁ := Fin (p₂ + 1) × ↥E₀₂.labels
  let enum : Fin (Fintype.card I₁) ≃ I₁ := (Fintype.equivFin I₁).symm
  let means₁ := fun a : Fin (Fintype.card I₁) =>
    materialScaledMean ((d₁ : ℝ) ^ (enum a).1.val) (E₀₂.triangleFields R₂ order p₂ scalar₂ (enum a).1 (enum a).2)
  let v₀ : {s : ℝ // 0 < s} := ⟨Real.sqrt (site₂.amplitude ^ blockExponent stage),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site₂.positive _)⟩
  have hv₀Eq : v₀ = d₀ := Subtype.ext hd₀Eq.symm
  have hDomSub (i : ↥E₀₂.labels) : (E₀₂.equation R₂ i).domain ⊆ (R₂ i.val).packet.window := (R₂ i.val).subset
  have hRows₂ (i : ↥E₀₂.labels) :
      WeightedJetBound (Jₘ + 1) v₀ (E₀₂.equation R₂ i).domain (E₀₂.equation R₂ i).row rowCost := by
    rw [hv₀Eq]
    exact ⟨(hRowJets₂ i).1.1, fun k hk z hz => (hRowJets₂ i).1.2 k hk z (hDomSub i hz)⟩
  have hFrames₂ (i : ↥E₀₂.labels) :
      WeightedJetBound (Jₘ + 1) v₀ (E₀₂.equation R₂ i).domain (E₀₂.equation R₂ i).frame 2 := by
    rw [hv₀Eq]
    exact ⟨(hRowJets₂ i).2.1.1, fun k hk z hz => (hRowJets₂ i).2.1.2 k hk z (hDomSub i hz)⟩
  have hInverses₂ (i : ↥E₀₂.labels) : ∀ z ∈ (E₀₂.equation R₂ i).domain,
      FullMetricRowJetPrice ((E₀₂.equation R₂ i).metric z) ν invFee ((E₀₂.equation R₂ i).row z) := by
    intro z hz
    change FullMetricRowJetPrice ((R₂ i.val).normal.metric z) ν invFee ((R₂ i.val).normal.row z)
    rw [(R₂ i.val).metric_eq]
    exact fullMetricRowJetPrice_mono (le_max_right 0 inverseCost)
      ((hRowJets₂ i).2.2 z (hDomSub i hz))
  have hTargets₂ (j : Fin (p₂ + 1)) (i : ↥E₀₂.labels) :
      WeightedJetBound (Jₘ + 1) v₀ (E₀₂.equation R₂ i).domain
        (fun z => (v₀ : ℝ) ^ j.val • (E₀₂.sharedTargets R₂ order scalar₂ j.val).chartRead i z)
        (targetFee j) := by
    rw [hv₀Eq]
    have hjLe : j.val ≤ p₂ := Nat.lt_succ_iff.mp j.isLt
    exact weightedJetBound_le_order (hJmSub j.val hjLe) (hJets₂ j.val (hjLe.trans hp₂LeJ₂) i).1
  have hDensities₂ (j : Fin (p₂ + 1)) (i : ↥E₀₂.labels) (a : Fin (R₂ i.val).packet.count) :
      WeightedJetBound (Jₘ + 1) v₀ (E₀₂.equation R₂ i).domain
        ((E₀₂.sharedTargets R₂ order scalar₂ j.val).densityRead R₂ E₀₂ order j.val scalar₂ i a)
        (densityFee j / (v₀ : ℝ) ^ j.val) := by
    rw [hv₀Eq]
    have hjLe : j.val ≤ p₂ := Nat.lt_succ_iff.mp j.isLt
    exact weightedJetBound_unscale_to_smaller (E₀₂.equation R₂ i).openDomain
      (((E₀₂.sharedTargets R₂ order scalar₂ j.val).densityRead_spec R₂ E₀₂ order j.val scalar₂ i a).1).contDiffOn
      le_rfl (weightedJetBound_le_order (hJmSub j.val hjLe) ((hJets₂ j.val (hjLe.trans hp₂LeJ₂) i).2 a))
  have hGaussV₂ (i : ↥E₀₂.labels) (K : Set (E n)) (hK : K ⊆ (R₂ i.val).packet.window) :
      (R₂ i.val).packet.JointCoefficientPrice (Jₘ + 1) v₀ K joint := by
    rw [hv₀Eq]
    exact jointCoefficientPrice_mono_order_scale (R₂ i.val).packet hJmLeJ₂ le_rfl (hGaussJet₂ i K hK)
  have hCharge₂ (j : Fin (p₂ + 1)) (i : ↥E₀₂.labels) :
      originalMeanGeometryFee (h := criticalDim n - n) (E₀₂.equation R₂ i).stress Jₘ rowCost 2 invFee *
        ((2 : ℝ) ^ (Jₘ + 1) * (2 ^ (Jₘ + 1) * A_amp * A_amp) * targetFee j +
          ‖integerFeedbackStressRead (E₀₂.equation R₂ i).stress‖ * primaryFee j) ≤ meanFee j := by
    have hstr : (E₀₂.equation R₂ i).stress = j₀ := (R₂ i.val).tensor_eq
    rw [hstr]
    exact le_max_right 0 _
  obtain ⟨hSources₂⟩ :=
    triangle_normal_sources_of_material_prices_at_scale (q := codim₁) E₀₂ dual normal phaseSwap waveSwap
      stage m order p₂ ν sheets scalar₂ rates raw₂ d₀ hBumps₂ site₂.smallScale
      hCount hCut₂ rate value mass joint hratePos hMassOne hDamp₂ hLawMass hSheetMass
      rowCost 2 invFee hInvNN targetFee densityFee meanFee (fun j => abs_nonneg _) hMeanFeeNN
      (d₁ : ℝ) d₁.property.le hd₀Eq.symm.le
      (by change Real.sqrt (site₂.amplitude ^ blockExponent stage) ≤ 1; rw [← hd₀Eq]; exact hd₀One)
      (by change (d₁ : ℝ) ≤ Real.sqrt (site₂.amplitude ^ blockExponent stage); rw [← hd₀Eq]; exact hd₁LeD₀) hδLeOne
      hRawMean0Loss hRows₂ hFrames₂ hInverses₂ hTargets₂ hDensities₂ hGaussV₂ hCharge₂ hRawMean0Bought
  have hAssembled : (finiteNormalMean Finset.univ means₁).field =
      (E₀₂.triangleMean R₂ order p₂ scalar₂ d₁).field := by
    funext x
    let f := fun a : I₁ => (d₁ : ℝ) ^ a.1.val • (E₀₂.triangleFields R₂ order p₂ scalar₂ a.1 a.2).field x
    have h1 : (finiteNormalMean Finset.univ means₁).field x = ∑ a, f (enum a) := by
      simp only [finiteNormalMean, means₁, materialScaledMean, Finset.sum_apply, Pi.smul_apply, f]
    rw [h1, enum.sum_comp]
    change (∑ a : Fin (p₂ + 1) × ↥E₀₂.labels, f a) = _
    rw [Fintype.sum_prod_type]
    simp only [f, ReachedGaussianPartition.triangleMean, finiteNormalMean, materialScaledMean,
      Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
  let continuum : «ι» → E n → ChartForm (E n) := fun o z =>
    ∑ i : ↥E₀₂.labels, chartTensorField (site₂.chart o)
      (E₀₂.integratedRoomTensor R₂ order p₂ scalar₂ par band₁ i d₁).val z
  have hRealFine : site₂.exponent = blockExponent stage +
      2 * (pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site₂.atlas geometry
        stage m rates raw₂).β := by
    rw [hActEq]; exact hsiteExp
  have hObs₂ : ∀ o : «ι», site₂.obs o ⊆ CenteredGaussianMenu.sourceInterior site₂ o :=
    observed_inside_physical_source site₂ chart hcharts hcover
  refine ⟨originalSiteLatticeWeight_grid_mean (q := codim₁) j₀ dual normal site₂ phaseSwap waveSwap
      stage m rates raw₂ means₁ hSources₂ atoms₂ prim₂ (fun _ => (d₁ : ℝ) ^ 2) continuum
      hRealFine hRawMean0Loss hRawMovement (by
        intro o z hz k hk u vVec
        obtain ⟨hfirst, ⟨hsecond⟩⟩ := hComponents o z hz (hObs₂ o hz) k hk u vVec
        let e := site₂.chart o
        let size := ‖u‖ * ‖vVec‖
        let hpow := site₂.amplitude ^ (9 / 8 : ℝ)
        refine ⟨(2 * epsAt) * hpow * size, epsAt * hpow * size, ?_, ?_, ?_⟩
        · change (2 * epsAt) * hpow * size + epsAt * hpow * size ≤
            ((raw₂.meanError 0 : ℝ) * site₂.amplitude ^ (1 + 1 / 8 : ℝ)) * size
          rw [show (1 + 1 / 8 : ℝ) = 9 / 8 by norm_num, ← add_mul, ← add_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hMeanErrRaw (Real.rpow_nonneg site₂.positive.le _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        · have hfun : (fun y => continuum o y u vVec -
              ∑ i, ∑ l, (atoms₂ i l).diagonal (prim₂ i l) ((site₂.withMaterialPhases phaseSwap waveSwap).chart o) y u vVec) =
              (fun y => (∑ i : ↥E₀₂.labels, chartTensorField e
                (E₀₂.integratedRoomTensor R₂ order p₂ scalar₂ par band₁ i d₁).val y -
                ∑ i : ↥E₀₂.labels, ∑ l, (atoms₂ i l).diagonal (prim₂ i l) e y) u vVec) := by
            funext y
            simp only [continuum, e, FunLike.coe_sub, FunLike.coe_sum,
              Pi.sub_apply, Finset.sum_apply]
            rfl
          rw [hfun]
          exact hfirst
        · let supplied := fun y => quarticPacketComponent e u vVec site₂.demand.val y -
            quarticPacketComponent e u vVec (linearStrain (I := 𝓘(ℝ, E n)) site₂.slope site₂.G
              (finiteNormalMean Finset.univ means₁).field) y - continuum o y u vVec
          let expected := fun y => (chartTensorField e site₂.demand.val y - chartTensorField e
            (linearStrain (I := 𝓘(ℝ, E n)) site₂.σ site₂.reference
              (E₀₂.triangleMean R₂ order p₂ scalar₂ d₁).field) y - continuum o y) u vVec
          have htarget : z ∈ e.target := (interior_subset (hObs₂ o hz)).1
          let V := hsecond.window ∩ e.target
          have hvo : IsOpen V := hsecond.isOpen.inter e.open_target
          have hhere : z ∈ V := ⟨hsecond.mem, htarget⟩
          have hsame : EqOn supplied expected V := by
            intro y hy
            have hmax : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M :=
              nativeChart_mem_maximalAtlas (site₂.atlas.smoothChart o) (site₂.center o) site₂.scale
            have hstrain := mixed_divided_strain_observer site₂ (E₀₂.triangleMean R₂ order p₂ scalar₂ d₁) e hmax hy.2
            have hval : quarticPacketComponent e u vVec (linearStrain (I := 𝓘(ℝ, E n)) site₂.slope site₂.G
                (finiteNormalMean Finset.univ means₁).field) y =
                (chartTensorField e (linearStrain (I := 𝓘(ℝ, E n)) site₂.σ site₂.reference
                  (E₀₂.triangleMean R₂ order p₂ scalar₂ d₁).field) y) u vVec := by
              rw [hAssembled]
              exact congrArg (fun A : ChartForm (E n) => A u vVec) hstrain
            dsimp only [expected, supplied]
            simp only [FunLike.coe_sub, Pi.sub_apply]
            exact congrArg (fun b : ℝ => quarticPacketComponent e u vVec site₂.demand.val y - b - continuum o y u vVec) hval
          refine ⟨⟨V, hvo, hhere, ?_, ?_⟩⟩
          · exact (hsecond.reg.mono inter_subset_left).congr_of_mem (fun _ hy => hsame hy) hhere
          · change site₂.δ ^ k * ‖iteratedFDerivWithin ℝ k supplied V z‖ ≤ epsAt * hpow * size
            rw [hsame.iteratedFDerivWithin (𝕜 := ℝ) k hhere]
            exact hsecond.restrict_bound hvo hhere),
    fun _ _ => rfl⟩

/-- **Abstract Room-Parameterized Band-1 Stage-2 Closure (`stage2_band1_primary_and_mean_on_room`)**:
Operates over an opaque room family `(R₂, E₀₂)` on `{ site with demand := T_unit }`, completely
decoupled from `originalSpatialSiteRoom_withDemand`. -/
theorem stage2_band1_primary_and_mean_on_room {n : ℕ} {M : Type u}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M]
    {«ι» : Type v} [Fintype «ι»] [DecidableEq «ι»]
    {Test : Type*} [Fintype Test]
    {codim₁ : ℕ} {BIdx F₁ : Type*} [Fintype BIdx] [DecidableEq BIdx]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (normal : Module.Basis BIdx ℝ F₁)
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    {H₀ : «ι» → Type*}
    {own : M → «ι»} {chart : «ι» → M}
    (stage m order p₂ J₂ degree slots sheets ν : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0 < s})
    (meanPosition meanVelocity : ℝ≥0)
    (radius rate value mass joint M₀ γ slow rowCost inverseCost angleCost coord epsAt : ℝ)
    (hradiusNN : 0 ≤ radius) (hratePos : 0 < rate) (hMassOne : 1 ≤ mass)
    (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) (hOneSlow : 1 ≤ slow) (hOneCoord : 1 ≤ coord)
    (hmean0Loss : (costs.mean 0).loss = 0) (hmeanErr : 3 * epsAt ≤ (costs.meanError 0 : ℝ))
    (hcharts : ∀ i, (site.atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ, E n) (chart i))
    (hcover : ∀ i, originalCutoffBody site.atlas chart i ⊆ interior (site.window i))
    (par : PhysicalFeedbackParameters n stage)
    (hparEq : par = pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site.atlas
      ⟨site.window, site.closed, site.inside⟩ stage m rates
      (calibratedSpatialMomentGaussianSeedCosts costs site.atlas
        ⟨site.window, site.closed, site.inside⟩ stage m 1 1 dimension exponent 1 1 1 1))
    (hsiteExp : site.exponent = blockExponent stage + 2 * par.β)
    (hShape : quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + p₂ + 5 ≤ J₂)
    (R₂ : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) (Hh := H₀ (own xm)) { site with demand := T_unit } (own xm) j₀ met
      (constRadialLaw H₀ (own xm)) (constRadialBody H₀ (own xm))
      (radius * site.amplitude ^ par.β) xm)
    (E₀₂ : ReachedGaussianPartition
      (H := H₀) (law := constRadialLaw H₀) (body := constRadialBody H₀) R₂)
    (d₀ : {t : ℝ // 0 < t}) (hd₀Eq : (d₀ : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage))
    (hd₀One : (d₀ : ℝ) ≤ 1)
    (hBumps₂ : E₀₂.PhysicalBumps R₂ d₀)
    (hDemandJet : ∀ o : «ι», ForcingJet J₂ d₀ (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) T_unit.val) 1)
    (m₀ : ↥E₀₂.labels → ℕ) (slotsEq : ∀ i, Fin (m₀ i) ≃ Fin (R₂ i.val).packet.count)
    (hSize : ∀ i, m₀ i ≤ sheets)
    (hCount : ∀ i : ↥E₀₂.labels, (R₂ i.val).packet.count ≤ sheets)
    (hCut₂ : ∀ i : ↥E₀₂.labels, (R₂ i.val).ground.cut = physicalGroundCutoff n)
    (hObsDom₂ : ∀ i : ↥E₀₂.labels, (E₀₂.equation R₂ i).domain ⊆ site.obs (own i.val))
    (hDamp₂ : ∀ i : ↥E₀₂.labels,
      (R₂ i.val).packet.PolynomialGaussianBounds (radius * site.amplitude ^ par.β) rate value)
    (hLawMass : ∀ i : ↥E₀₂.labels,
      (compactMaterialHaar (R₂ i.val).packet.commonBody (R₂ i.val).packet.commonHaar).real Set.univ ≤ mass)
    (hSheetMass : ∀ (i : ↥E₀₂.labels) a, ((R₂ i.val).packet.density a : ℝ) ≤ mass)
    (hNorm₂ : ∀ i : ↥E₀₂.labels, ∀ z ∈ (E₀₂.equation R₂ i).domain,
      ‖(R₂ i.val).packet.templateRaw (slotsEq i) z‖ ≤ M₀)
    (hMargin₂ : ∀ i : ↥E₀₂.labels, ∀ z ∈ (E₀₂.equation R₂ i).domain, ∀ a : Fin (m₀ i),
      ∀ u : E n, ‖u‖ = 1 →
        let p := (R₂ i.val).packet.templateRaw (slotsEq i) z a
        ∃ q, γ ≤ inner ℝ (p.2.1 (p.1 q)) u)
    (hRawJet₂ : ∀ i : ↥E₀₂.labels,
      WeightedJetBound J₂ d₀ (E₀₂.equation R₂ i).domain ((R₂ i.val).packet.templateRaw (slotsEq i)) slow)
    (hGaussJet₂ : ∀ (i : ↥E₀₂.labels) K, K ⊆ (R₂ i.val).packet.window →
      (R₂ i.val).packet.JointCoefficientPrice J₂ d₀ K joint)
    (hRowJets₂ : ∀ i : ↥E₀₂.labels,
      let Jₘ := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + 2
      WeightedJetBound (Jₘ + 1) d₀ (R₂ i.val).packet.window (R₂ i.val).normal.row rowCost ∧
      WeightedJetBound (Jₘ + 1) d₀ (R₂ i.val).packet.window (R₂ i.val).normal.frame 2 ∧
      ∀ z ∈ (R₂ i.val).packet.window, FullMetricRowJetPrice met ν inverseCost ((R₂ i.val).normal.row z))
    (hFrozen₂ : ∀ i : ↥E₀₂.labels, ∀ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc,
      (R₂ i.val).packet.FrozenAngularJets (degree + 1 + k) angleCost)
    (arity : ∀ i : ↥E₀₂.labels, Fin (R₂ i.val).packet.count → ℕ)
    (layout : ∀ i, (R₂ i.val).packet.arity = fun j => arity i j + 1)
    (hForward : ∀ i, ‖(nativeMomentEuclidean (fun j => arity i j + 1)).toContinuousLinearMap‖ ≤ coord)
    (hBackward : ∀ i, ‖(nativeMomentEuclidean (fun j => arity i j + 1)).symm.toContinuousLinearMap‖ ≤ coord)
    (hAdmits₂ : ∀ i a, E₀₂.admitsBand R₂ order par site.exponent site.amplitude i a)
    (step₁ : {t : ℝ // 0 < t}) (hstep₁ : (step₁ : ℝ) = Real.sqrt site.δ * site.amplitude ^ par.β)
    (packets₂ : ∀ i : ↥E₀₂.labels, Fin (Fintype.card (E₀₂.chargedGridIndex R₂ i step₁)) →
      RadialFixedMomentPacket (arity i) degree slots)
    (hBudget₂ :
      let depth := nativeGridFeedbackDepth n stage
      let grade := quarticFeedbackBase m depth (0 : Fin 2).castSucc
      let geometry : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ *
        (1 + ‖integerFeedbackStressRead j₀‖)
      let fees₂ := physicalSolvedSourcePrices site.atlas geometry j₀ J₂ sheets
        (‖integerFeedbackStressRead j₀‖ * 1) mass joint rate value M₀ γ slow scalar₂ hratePos hγ
      let tail₂ : ℝ := 1 + ∑ s : Fin p₂, |(fees₂ (s.val + 1)).2|
      let Ngrid := fixedPrimaryMeshOrder par p₂
      let gridFee := physicalFrozenGridPairFee site.atlas geometry p₂ grade Ngrid sheets par mass
        joint rate value hratePos (fun j => (fees₂ j).2)
      let contFee := physicalPositivePrimaryPairFee site.atlas geometry p₂ grade sheets par mass
        joint rate value hratePos (fun j => (fees₂ j).2)
      let angFee := physicalMomentPairFee site.atlas geometry p₂ grade degree sheets par rate value
        mass angleCost coord hratePos fees₂
      site.amplitude ^ par.β * tail₂ ≤ 1 / 2 ∧
      (radius * site.amplitude ^ par.β) ^ (degree + 1) * angFee ≤ epsAt * site.amplitude ^ (9 / 8 : ℝ) ∧
      ((site.amplitude ^ par.β) ^ (p₂ + 1) + (site.amplitude ^ par.β) ^ Ngrid) * gridFee +
        epsAt * site.amplitude ^ (9 / 8 : ℝ) ≤ 2 * epsAt * site.amplitude ^ (9 / 8 : ℝ) ∧
      contFee * (site.amplitude ^ par.β) ^ (p₂ + 1) ≤ epsAt * site.amplitude ^ (9 / 8 : ℝ))
    (phaseL : (ℕ ⊕ ℕ) → M → ℝ) (waveL : (ℕ ⊕ ℕ) → ℝ) :
    let depth := nativeGridFeedbackDepth n stage
    let grade := quarticFeedbackBase m depth (0 : Fin 2).castSucc
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let site₂ : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M := { site with demand := T_unit }
    let scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ *
      (1 + ‖integerFeedbackStressRead j₀‖)
    let d₁ : {t : ℝ // 0 < t} := ⟨Real.sqrt site.δ, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let band₁ : site.exponent = blockExponent stage ∨ site.exponent = blockExponent stage + 2 * par.β :=
      Or.inr hsiteExp
    let atoms₂ := fun i l => ReachedGaussianPartition.radialSiteMomentAtoms (H := H₀) (owner := own)
      R₂ E₀₂ order i (arity i) (layout i) (packets₂ i l)
    let prim₂ := fun i => ReachedGaussianPartition.chargedGridPrimary (H := H₀) (owner := own)
      (law := constRadialLaw H₀) (body := constRadialBody H₀)
      R₂ E₀₂ order p₂ scalar₂ par band₁ i d₁ step₁
    let P₀_left : MixedPhysicalWeight (ℕ ⊕ ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms₂ prim₂ (fun _ => (d₁ : ℝ) ^ 2), sampledPrimaryLabel⟩
    let P₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := relabelPrimaryToRight P₀_left
    ∃ (raw₂ : NativeGridSeedCosts),
      pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site.atlas geometry stage m rates raw₂ = par ∧
      raw₂.primaryCount.loss = (n : ℝ≥0) * 2 + finiteSpectralCalibration n dimension exponent ∧
      raw₂.primary.loss = ((n : ℝ≥0) * 2 + finiteSpectralCalibration n dimension exponent) +
        quarticFeedbackOrder m depth ∧
      (∀ i, (raw₂.mean i).loss = (costs.mean i).loss) ∧
      raw₂.meanError = costs.meanError ∧
      (raw₂.mean 0).coefficient = max (costs.mean 0).coefficient
        (max (stage2MeanSourceCoeff j₀ site stage m p₂ J₂ sheets rate value mass joint M₀ γ slow
          rowCost inverseCost hratePos hM₀ hγ) (max meanPosition meanVelocity)) ∧
      let bookOut₂ := prepaidGridBook (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := codim₁) (M := M) j₀ dual normal m depth
        (fun j => (rates j).buffered) (raw₂.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
        (nativeGridCountRate «ι» n)
      ∃ (src₂ : Fin P₀.weight.count → FixedGaussianMaterial site),
        let phase : (ℕ ⊕ ℕ) → M → ℝ := fun k => match k with
          | Sum.inl a => phaseL (Sum.inl a)
          | Sum.inr b => if hb : b < P₀.weight.count then (src₂ ⟨b, hb⟩).extension.phase else phaseL (Sum.inr b)
        let wave : (ℕ ⊕ ℕ) → ℝ := fun k => match k with
          | Sum.inl a => waveL (Sum.inl a)
          | Sum.inr b => if b < P₀.weight.count then (d₁ : ℝ) ^ 2 else waveL (Sum.inr b)
        let installed := site.withMaterialPhases phase wave
        ∃ (cover₂ : MixedPrimaryCover installed P₀),
          cover₂.countRate = raw₂.primaryCount.coefficient ∧
          cover₂.loss = ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩ ∧
          (cover₂.loss : ℝ) ≤ (raw₂.primaryCount.loss : ℝ) * (par.β + par.η) ∧
          P₀.weight.mean = 0 ∧
          (∀ a : Fin P₀.weight.count, P₀.label a = Finsupp.single (.inr a.val) 1) ∧
          (∀ l : Fin P₀.weight.count, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (P₀.weight.imagField l)) ∧
          (∃ mean₀_R : MaterialGridMeanData (q := codim₁) j₀ dual normal site₂ phase wave
              stage m rates raw₂ P₀ P₀ P₀ (0 : Fin 2).castSucc,
            ∀ a z, mean₀_R.value a z =
              ((((grade + 3 : ℕ) : ℝ≥0) * (raw₂.mean 0).coefficient : ℝ≥0) : ℝ) *
                site.δ ^ (-3 / 2 : ℝ)) ∧
          (∀ j : Fin 3, ∀ y : ℝ, (y = blockExponent stage ∨ y = blockExponent stage + 2 * par.β) →
            ∀ o : «ι», ∀ z ∈ site.obs o,
              let v : {t : ℝ // 0 < t} :=
                ⟨Real.sqrt (site.amplitude ^ y), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              installed.observedVelocityWindow P₀ o (quarticFeedbackSourceOrder m depth j) v
                (bookOut₂.2 0) (par.β + par.η) 0 z) ∧
          (∀ a, cover₂.primary a = .inr a.val) ∧
          ChargedPhaseLayout cover₂ src₂ (E₀₂.chargedGridPhaseData R₂ order step₁ (d₁ : ℝ) atoms₂) ∧
          (∀ a, (src₂ a).source = own (E₀₂.chargedGridRoom R₂ order step₁ atoms₂ a).val ∧
            (src₂ a).body = Metric.closedBall (R₂ (E₀₂.chargedGridRoom R₂ order step₁ atoms₂ a).val).center
              (E₀₂.width (E₀₂.chargedGridRoom R₂ order step₁ atoms₂ a).val) ∧
            (src₂ a).chart.symm '' cover₂.body a ⊆
              tsupport (E₀₂.amplitude R₂ (E₀₂.chargedGridRoom R₂ order step₁ atoms₂ a))) := by
  subst par
  intro depth grade geometry site₂ scalar₂ d₁ band₁ atoms₂ prim₂ P₀_left P₀
  let fixed := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site.atlas geometry stage m rates
    (calibratedSpatialMomentGaussianSeedCosts costs site.atlas geometry stage m 1 1 dimension exponent 1 1 1 1)
  let Jₘ := grade + 2
  have hp₂LeJ₂ : p₂ ≤ J₂ := by omega
  obtain ⟨_, hd₁LeD₀, _, _, _⟩ :=
    stage2_band1_ratios site stage fixed hsiteExp d₀ hd₀Eq step₁ hstep₁
  obtain ⟨hJets₂, hComponents⟩ :=
    stage2_band1_component_jets_on_room (site₂ := site₂) stage order p₂ grade J₂ degree slots sheets
      radius rate value mass joint M₀ γ slow angleCost coord epsAt hradiusNN hratePos hMassOne
      hM₀ hγ hOneSlow hOneCoord hcharts hcover fixed hsiteExp hShape R₂ E₀₂ d₀ hd₀Eq hd₀One
      hBumps₂ hDemandJet m₀ slotsEq hSize hCount hCut₂ hObsDom₂ hDamp₂ hLawMass hSheetMass
      hNorm₂ hMargin₂ hRawJet₂ hGaussJet₂ hFrozen₂ arity layout hForward hBackward hAdmits₂
      step₁ hstep₁ packets₂ hBudget₂
  let fees₂ := physicalSolvedSourcePrices site.atlas geometry j₀ J₂ sheets
    (‖integerFeedbackStressRead j₀‖ * 1) mass joint rate value M₀ γ slow scalar₂ hratePos hγ
  have hMassNN : 0 ≤ mass := zero_le_one.trans hMassOne
  let massNN : ℝ≥0 := ⟨mass, hMassNN⟩
  let invFee : ℝ := max 0 inverseCost
  let A_amp : ℝ := materialNativeAmplitudePrice site.atlas geometry (Jₘ + 2)
  let targetFee : Fin (p₂ + 1) → ℝ := fun j => (fees₂ j.val).1
  let densityFee : Fin (p₂ + 1) → ℝ := fun j => |(fees₂ j.val).2|
  let primaryFee : Fin (p₂ + 1) → ℝ := fun j =>
    (1 + mass * densityFee j) *
      band0MaterialCoeffPrice n sheets (Jₘ + 1) 0 A_amp mass joint rate value hratePos
  let meanFee : Fin (p₂ + 1) → ℝ := fun j =>
    max 0 (originalMeanGeometryFee (h := criticalDim n - n) j₀ Jₘ rowCost 2 invFee *
      ((2 : ℝ) ^ (Jₘ + 1) * (2 ^ (Jₘ + 1) * A_amp * A_amp) * targetFee j +
        ‖integerFeedbackStressRead j₀‖ * primaryFee j))
  let meanSourceR : ℝ≥0 := ((physicalMaterialOverlap (n := n) M «ι» : ℝ) *
    (normalMeanChartPrice site₂ Jₘ : ℝ) * (∑ j : Fin (p₂ + 1), meanFee j)).toNNReal
  obtain ⟨hActEq, hReceivers⟩ :=
    E₀₂.charged_grid_priced_primary_receivers_calibrated (codim₁ := codim₁) R₂ dual normal
      stage m order p₂ J₂ sheets slots scalar₂ rates costs dimension exponent
      meanSourceR meanPosition meanVelocity rate value hratePos massNN massNN fees₂
      d₀ hBumps₂ site.smallScale hCount hCut₂ hDamp₂ hLawMass hSheetMass
      (fun i a j hj => (hJets₂ j (hj.trans hp₂LeJ₂) i).2 a)
  have hAtomCount : ∀ i l, (atoms₂ i l).count ≤ slots := fun _ _ => le_rfl
  let otherSwap : (ℕ ⊕ ℕ) → M → ℝ := fun k => phaseL (Sum.swap k)
  let laterSwap : (ℕ ⊕ ℕ) → ℝ := fun k => waveL (Sum.swap k)
  obtain ⟨src₂_raw, cover₂_raw, hCntEq, hLossEq, hLossLe, hLayout₂_raw, hVel_raw⟩ :=
    hReceivers site.exponent band₁ hd₁LeD₀ hAdmits₂ step₁ hstep₁ atoms₂ hAtomCount otherSwap laterSwap
  let src₂ : Fin P₀.weight.count → FixedGaussianMaterial site := fun a =>
    { source := (src₂_raw a).source, center := (src₂_raw a).center, width := (src₂_raw a).width,
      frequency := (src₂_raw a).frequency, cutoff := (src₂_raw a).cutoff,
      regular := (src₂_raw a).regular, compact := (src₂_raw a).compact,
      cosine := (src₂_raw a).cosine, sine := (src₂_raw a).sine,
      cosine_regular := (src₂_raw a).cosine_regular, sine_regular := (src₂_raw a).sine_regular,
      target := (src₂_raw a).target, window := (src₂_raw a).window }
  let phase : (ℕ ⊕ ℕ) → M → ℝ := fun k => match k with
    | Sum.inl a => phaseL (Sum.inl a)
    | Sum.inr b => if hb : b < P₀.weight.count then (src₂ ⟨b, hb⟩).extension.phase else phaseL (Sum.inr b)
  let wave : (ℕ ⊕ ℕ) → ℝ := fun k => match k with
    | Sum.inl a => waveL (Sum.inl a)
    | Sum.inr b => if b < P₀.weight.count then (d₁ : ℝ) ^ 2 else waveL (Sum.inr b)
  have hPhaseSwap : (fun k => phase (Sum.swap k)) = chargedPhaseRegister src₂_raw otherSwap := by
    funext k
    cases k with
    | inl b =>
      change (if hb : b < P₀_left.weight.count then (src₂ ⟨b, hb⟩).extension.phase else phaseL (Sum.inr b)) =
        (if hb : b < P₀_left.weight.count then (src₂_raw ⟨b, hb⟩).extension.phase else phaseL (Sum.inr b))
      by_cases hb : b < P₀_left.weight.count
      · simp only [hb, ↓reduceDIte]; rfl
      · simp only [hb, ↓reduceDIte]
    | inr a => rfl
  have hWaveSwap : (fun k => wave (Sum.swap k)) = chargedWaveRegister P₀_left.weight.count d₁ laterSwap := by
    funext k
    cases k with
    | inl b =>
      change (if b < P₀_left.weight.count then (d₁ : ℝ) ^ 2 else waveL (Sum.inr b)) =
        (if b < P₀_left.weight.count then (d₁ : ℝ) ^ 2 else waveL (Sum.inr b))
      rfl
    | inr a => rfl
  let Horder := quarticFeedbackOrder m depth
  let massR : ℝ≥0 := ⟨Real.sqrt massNN, Real.sqrt_nonneg _⟩
  let intensityR : ℝ≥0 :=
    ⟨Real.sqrt ((massNN : ℝ) * physicalDensityPolynomialFee p₂ 0 fees₂), Real.sqrt_nonneg _⟩
  let tariffR : ℝ := (2 : ℝ) ^ (Horder + 1) * materialNativeAmplitudePrice site.atlas geometry (Horder + 1) *
    ((groundParameterMenu n rate value hratePos).positionPrice (Horder + 1) : ℝ)
  let purchased := originalFirstMeanSeedCosts costs grade meanSourceR meanPosition meanVelocity
  let raw₂ := calibratedSpatialMomentGaussianSeedCosts purchased site.atlas geometry stage m
    (physicalMaterialOverlap (n := n) M «ι» * sheets) slots dimension exponent
    massR intensityR tariffR.toNNReal value.toNNReal
  have hLosses := calibrated_twoTier_seedCosts_losses site.atlas geometry stage m
    (physicalMaterialOverlap (n := n) M «ι» * sheets) slots grade dimension exponent
    meanSourceR meanPosition meanVelocity massR intensityR tariffR.toNNReal value.toNNReal costs
  have hMeanReceipt := originalFirstMeanSeedCosts_paid costs grade meanSourceR meanPosition meanVelocity
  have hRawMean0Loss : (raw₂.mean 0).loss = 0 := (hLosses.2.2.1 0).trans hmean0Loss
  have hRawMean0Bought :
      (physicalMaterialOverlap (n := n) M «ι» : ℝ) * (normalMeanChartPrice site₂ Jₘ : ℝ) *
        (∑ j : Fin (p₂ + 1), meanFee j) ≤ ((raw₂.mean 0).coefficient : ℝ) :=
    (Real.le_coe_toNNReal _).trans (show (meanSourceR : ℝ) ≤ ((raw₂.mean 0).coefficient : ℝ) from hMeanReceipt.1)
  have hRawMovement : ((grade + 3 : ℕ) : ℝ≥0) * (raw₂.mean 0).coefficient ≤ raw₂.meanMovement 0 :=
    hMeanReceipt.2.2.2.1
  have hMeanErrRaw : 2 * epsAt + epsAt ≤ (raw₂.meanError 0 : ℝ) := by
    rw [hLosses.2.2.2]; linarith only [hmeanErr]
  let phaseSwap := chargedPhaseRegister src₂_raw otherSwap
  let waveSwap := chargedWaveRegister P₀_left.weight.count d₁ laterSwap
  obtain ⟨mean₀_left, hMeanLeftVal⟩ :=
    stage2_band1_mean_data_left_on_room (codim₁ := codim₁) (site₂ := site₂) dual normal
      stage m order p₂ J₂ degree slots sheets ν rates raw₂
      radius rate value mass joint M₀ γ slow rowCost inverseCost epsAt
      hratePos hMassOne hM₀ hγ hcharts hcover fixed hActEq hsiteExp hShape R₂ E₀₂
      d₀ hd₀Eq hd₀One hBumps₂ hCount hCut₂ hDamp₂ hLawMass hSheetMass hGaussJet₂ hRowJets₂
      arity layout step₁ hstep₁ packets₂ hRawMean0Loss hRawMean0Bought hRawMovement hMeanErrRaw
      hJets₂ hComponents (fun k => phase (Sum.swap k)) (fun k => wave (Sum.swap k))
  let mean₀_R := materialGridMeanData_relabel_to_right (q := codim₁) j₀ dual normal site₂ phase wave
    stage m rates raw₂ P₀_left rfl mean₀_left
  let cover₂ := mixedPrimaryCover_relabel_to_right site T_unit phase phaseSwap wave waveSwap
    P₀_left cover₂_raw
  have hVel₂ : ∀ j : Fin 3, ∀ y : ℝ, (y = blockExponent stage ∨ y = blockExponent stage + 2 * fixed.β) →
      ∀ o : «ι», ∀ z ∈ site.obs o,
        let v : {t : ℝ // 0 < t} :=
          ⟨Real.sqrt (site.amplitude ^ y), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        (site.withMaterialPhases phase wave).observedVelocityWindow P₀ o
          (quarticFeedbackSourceOrder m depth j) v
          ((prepaidGridBook (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := codim₁) (M := M) j₀ dual normal m depth
            (fun j => (rates j).buffered)
            (raw₂.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
            (nativeGridCountRate «ι» n)).2 0) (fixed.β + fixed.η) 0 z := by
    intro j y hy o z hz v
    have hraw := hVel_raw j y hy o z hz
    have hAux : ∀ (ph₁ ph₂ : (ℕ ⊕ ℕ) → M → ℝ) (wv₁ wv₂ : (ℕ ⊕ ℕ) → ℝ)
        (rateArg : ForcingSeedRate),
        ph₁ = ph₂ → wv₁ = wv₂ →
        (site₂.withMaterialPhases ph₂ wv₂).observedVelocityWindow P₀_left o
          (quarticFeedbackSourceOrder m depth j) v rateArg (fixed.β + fixed.η) 0 z →
        (site₂.withMaterialPhases ph₁ wv₁).observedVelocityWindow P₀_left o
          (quarticFeedbackSourceOrder m depth j) v rateArg (fixed.β + fixed.η) 0 z := by
      rintro _ _ _ _ _ rfl rfl h; exact h
    exact observedVelocityWindow_relabel_to_right site T_unit phase wave P₀_left rfl o
      (quarticFeedbackSourceOrder m depth j) v _ (fixed.β + fixed.η) 0 z
      (hAux _ _ _ _ _ hPhaseSwap hWaveSwap hraw)
  have hMeanVal : ∀ a z, mean₀_R.value a z =
      ((((grade + 3 : ℕ) : ℝ≥0) * (raw₂.mean 0).coefficient : ℝ≥0) : ℝ) * site.δ ^ (-3 / 2 : ℝ) :=
    fun a z => hMeanLeftVal a z
  exact ⟨raw₂, hActEq, hLosses.1, hLosses.2.1, hLosses.2.2.1, hLosses.2.2.2, rfl,
    src₂, cover₂, hCntEq, hLossEq, hLossLe, rfl, fun _ => rfl,
    originalSiteLatticeWeight_imagSmooth atoms₂ prim₂ (fun _ => (d₁ : ℝ) ^ 2),
    ⟨mean₀_R, hMeanVal⟩, hVel₂, fun _ => rfl, hLayout₂_raw.1, hLayout₂_raw.2⟩

end Stage2Band1Core

end CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge
