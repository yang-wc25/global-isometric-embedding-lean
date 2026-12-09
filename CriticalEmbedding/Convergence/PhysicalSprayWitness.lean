import CriticalEmbedding.Convergence.PhysicalReferenceJetBudget
import CriticalEmbedding.Stress.ReferenceNormalSprayH2Graph

/-!
# The elected TB01 spray graph enters the physical block

The smooth spray comparison fRef is supplied by the original two-map H2
construction. Its later horizontal witness u is obtained at the tolerance
(h₀/2)μ²/B². The original graph Gram, the true normal projection gap and
the native coefficient tables all use these same maps. The actual raw graph
is literally initialCriticalGraph(hn,δ,u,b).

Only the common material radius is selected after u. The installation
may depend on that radius. Its metric errors and physical displacement
jets then pay the metric entrance and the half-budget for the terminal
reference array at the same scale.
-/

noncomputable section
open Filter Manifold Bundle Set Topology GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence
open Installation Smoothing

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "U" => E (2*n-1)
local notation "V" => E (2*n+1)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "IU" => 𝓘(ℝ, U)
local notation "IV" => 𝓘(ℝ, V)
local notation "MetricData" => Reference.Draft.Metric n M
local notation "Debit" => CriticalEmbedding.Phase1.CovariantTwoTensorField n M

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2100) sprayWitnessChartFormNorm
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

/-- The smooth immersion used to compare the later normal spaces.
Its two bounds are relative to the original C¹ isometry f of g'. -/
structure SmoothSprayComparison (g' : MetricData) (f fRef : M → U) : Prop where
  smooth : ContMDiff IM IU ∞ fRef
  immersion : ∀ x, Function.Injective (mfderiv IM IU fRef x)
  value : ∀ x, ‖fRef x - f x‖ ≤ (1/12 : ℝ)
  differential : ∀ x (v : TangentSpace IM x), ‖mvfderiv IM fRef x v - mvfderiv IM f x v‖^2 ≤
    (1/12 : ℝ)^2 * g'.inner x v v

/-- One physical realization of the TB01 source at its preselected accuracy.
The C¹ comparison for the graph's horizontal map is measured relative to f;
the true normal gap compares u with the independently fixed smooth fRef. -/
structure PhysicalSpraySource (hn : 7 ≤ n) (g g' : MetricData) (b : M → V) (δ : ℝ)
    (f fRef u : M → U) (H : Debit) (C a η : ℝ) : Prop where
  raw : RawHorizontalReference hn g g' b δ f u H C a η
  normalGap : ∀ x, ‖(normalSpace (I := IM) u x).starProjection -
    (normalSpace (I := IM) fRef x).starProjection‖ ≤ (1/2 : ℝ)

theorem PhysicalSpraySource.normal_gap_lt_one {hn : 7 ≤ n} {g g' : MetricData} {b : M → V} {δ : ℝ}
    {f fRef u : M → U} {H : Debit} {C a η : ℝ}
    (source : PhysicalSpraySource hn g g' b δ f fRef u H C a η) (x : M) :
    ‖(normalSpace (I := IM) u x).starProjection -
      (normalSpace (I := IM) fRef x).starProjection‖ < 1 :=
  (source.normalGap x).trans_lt (by norm_num)

/-- The selected source supplies both the actual first-block entrance and
the first-array reserve on its very own completed installation. The finite
operations remain explicit in both estimates. -/
theorem PhysicalSpraySource.install_at_scale (hn : 7 ≤ n) (A : BufferedScalarAtlas «ι» n M)
    (blocks : ℕ → TransferBlock) (g g' : MetricData) (analytic : ℕ → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (ha : ∀ r, 0 < analytic r) (b : M → V) (δ : ℝ)
    (f fRef u : M → U) (H : Debit) (C a η : ℝ)
    (source : PhysicalSpraySource hn g g' b δ f fRef u H C a η)
    (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (grade : (blocks 0).grade ≤ (blocks 1).grade+1)
    (c : «ι» → X) (s : {t : ℝ // 0 < t}) (hs : (s : ℝ) ≤ 1)
    (native : RealizedSprayNativeClass A g' H fRef u (initialCriticalGraph hn δ u b)
      μ (physicalInitialAmplitude A blocks analytic ρ hρ) ((blocks 1).grade+1) s)
    (F P : ℕ → M → Y) («D» : ℕ → Debit) (slope : ℕ → ℝ) (m : ℕ)
    (start : F 0 = initialCriticalGraph hn δ u b)
    (step : ∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i)
    (split : ∀ x v w, (∑ i ∈ Finset.range m, «D» i x v w) = H x v w)
    (hslope : ∀ i < m, 0 < slope i) (hP : ∀ i < m, ContMDiff IM IY ∞ (P i))
    (hD : ∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor («D» i))
    (metricRows : ∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k ≤ (blocks 0).grade,
      ‖iteratedFDeriv ℝ k (nativeInstallationStage F «D» slope i (A.chart j) (c j) s) z‖ ≤
        initialStageTolerance μ slope m (physicalInitialAmplitude A blocks analytic ρ hρ/2) i)
    (positionRows : ∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k, 2 ≤ k → k ≤ (blocks 1).grade →
      ((physicalInitialAmplitude A blocks analytic ρ hρ)^(blocks 0).ε)^(k-1) *
        ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s j).symm : X → M)) z‖ ≤
        referenceJetStageQuarter m (slope i)) :
    let h₀ := physicalInitialAmplitude A blocks analytic ρ hρ
    let hp := (physicalInitialAmplitude_spec A blocks analytic ρ hρ ha).1
    let hsmall : h₀ < 1 := (physicalInitialAmplitude_spec A blocks analytic ρ hρ ha).2.1.trans_lt (by norm_num)
    BlockEntrance (PhysicalIterationStandard A c s hs blocks g (F m) ((s : ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0
      (physicalUniformThreshold A blocks analytic ρ hρ) ρ 0 (PhysicalIterationState.first h₀ hp hsmall) ∧
    ∀ h width : ℝ, 0 < h → h ≤ h₀ → 0 < width → width ≤ 1 →
      ∀ j k, 2 ≤ k → k ≤ (blocks 1).grade → ∀ z ∈ A.observationSet c s j,
        (width*h^(blocks 0).ε)^(k-1) *
          ‖iteratedFDeriv ℝ k (fderiv ℝ (nativeReferenceMap A c s (F m) j)) z‖ ≤ 1/2 :=
  RealizedSprayNativeClass.blockEntrance_and_referenceJets_half A c s hn blocks g g' analytic ρ hρ ha
    b δ f fRef u H C a η source.raw μ hμ hμ1 hs grade native F P «D» slope m start step split
    hslope hP hD metricRows positionRows

/-- Select B from the prescribed reduced metric and h₀ from the analytic
block family first. TB01 then gives fRef followed by one u at the requested
accuracy. All source tables and the true normal gap hold for that very u,
at one native radius small enough for the elected output grade. -/
theorem exists_physicalSprayWitness [CompactSpace M] (hn : 7 ≤ n) (A : BufferedScalarAtlas «ι» n M)
    (blocks : ℕ → TransferBlock) (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ∀ r, 0 < analytic r)
    (g g' : MetricData) (b : M → V) {δ : ℝ} (hδ : 0 < δ) (hb : ContMDiff IM IV ∞ b)
    (bInjective : Function.Injective b)
    (reserved : ∀ x v w, g'.inner x v w = g.inner x v w - δ^2 * inducedMetric (I := IM) b x v w)
    (f : M → U) (hf : Reference.Draft.c1Realizes g' f)
    (H2 : Reference.Draft.approximationContract g' f) :
    let h₀ := physicalInitialAmplitude A blocks analytic ρ hρ
    ∃ B : ℝ, 0 < B ∧ ∃ fRef : M → U, SmoothSprayComparison g' f fRef ∧
      ∀ K : ℝ, 0 ≤ K → ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 < C ∧
        ∀ (family : ℝ → Debit) (a : ℝ), 0 < a → a < a₀ → K*a^2 < 1 →
          CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (family a) →
          (∀ x v, |family a x v v| ≤ K*a^2*g'.inner x v v) → ∀ μ : ℝ, 0 < μ →
          ∃ u : M → U, PhysicalSpraySource hn g g' b δ f fRef u (family a) C a ((h₀/2)*μ^2/B^2) ∧
            ∀ J : ℕ, ∀ cap : ℝ, 0 < cap → ∃ s : {t : ℝ // 0 < t}, (s : ℝ) ≤ cap ∧ (s : ℝ) ≤ 1 ∧
              RealizedSprayNativeClass A g' (family a) fRef u (initialCriticalGraph hn δ u b) μ h₀ J s := by
  intro h₀
  have hp : 0 < h₀ := (physicalInitialAmplitude_spec A blocks analytic ρ hρ ha).1
  obtain ⟨B,hB,native⟩ := exists_native_class_for_elected_spray A g'
  obtain ⟨fRef,href,hiref,vref,dref,solve⟩ :=
    CriticalEmbedding.Stress.exists_referenceHorizontal_and_initialCriticalGraph_with_normal_gap hn hδ b hb
      bInjective g g' reserved f hf H2
  refine ⟨B,hB,fRef,⟨href,hiref,vref,dref⟩,?_⟩
  intro K hK
  obtain ⟨a₀,C,ha₀,hC,realize⟩ := solve K hK
  refine ⟨a₀,C,ha₀,hC,?_⟩
  intro family a apos asmall debitSmall hH debit μ hμ
  let η := (h₀/2)*μ^2/B^2
  have ηpos : 0 < η := by dsimp [η]; positivity
  obtain ⟨u,hu,iu,vu,du,gap,graphSmooth,graphEmbedding,graphImmersion,gram,accuracy⟩ :=
    realize family a apos asmall debitSmall hH debit η ηpos
  have raw : RawHorizontalReference hn g g' b δ f u (family a) C a η :=
    ⟨hu,iu,vu,du,graphSmooth,graphEmbedding,graphImmersion,gram,accuracy⟩
  exact ⟨u,⟨raw,gap⟩,native g hn f fRef u b δ (family a) C a μ h₀ hμ hp href hH raw⟩

#print axioms PhysicalSpraySource.install_at_scale
#print axioms exists_physicalSprayWitness

end CriticalEmbedding.Convergence
end
