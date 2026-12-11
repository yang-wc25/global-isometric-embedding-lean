import CriticalEmbedding.Endpoint.AbsoluteEndpointThreshold
import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly
import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly
import CriticalEmbedding.Convergence.PhysicalFixedMomentPrimary
import CriticalEmbedding.Coefficients.NativeSmoothedShapeElection
import CriticalEmbedding.SignedPencils.P04.RegisteredStressCoordinates

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Endpoint Reference Convergence Convergence.Smoothing Installation
open SignedPencils SignedPencils.P03 SignedPencils.P04
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open Correction.Phase1

universe u
variable {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)

/-- Price the three returned weights on the installed atlas's actual observation
windows. The two primary rates and the physical seed and inverse rates are
received before the blocks and before a reached state selects a history. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_component_prices
    {S F J : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (g : Reference.Draft.Metric n M)
    (sampling : (r : ℕ) → PhysicalFeedbackParameters n r) (requestedJ : ℕ) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ (h7 : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (scale : ℝ), 0 < scale ∧
    ∃ (chord gap : ℝ) (bounds : Reference.Draft.heightMargins (fun x ↦ scale • height x) distance chord gap),
    ∃ (idx : Type u) (finite : Fintype idx) (decideIdx : DecidableEq idx),
      letI := finite
      letI := decideIdx
      ∃ (ag : BufferedScalarAtlas idx n M) (cut : ∀ i y, |ag.cutoff i y| ≤ 1),
      ∃ (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧
        guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
          (criticalHeightReadout n h7) (half_pos bounds.1) (half_pos bounds.2.1)).choose ∧
      ∀ (primaryK primaryFee : ℕ → ℝ≥0) (inverse : ℕ → Fin 3 → MixedInverseRates) (seed : ℕ → NativeGridSeedCosts),
        let book := fun r ↦ spatialFeedbackPrices (q:=q) j dual basis ag (spatialObservedPriceGeometry ag) r
          (Convergence.Checks.outputGrade (blockExponent (r+1))) (inverse r) (seed r)
        let K := fun r ↦ Fin.cases (primaryK r) (fun i ↦ (book r i).1.toNNReal)
        let fee := fun r ↦ Fin.cases (primaryFee r) (fun i ↦ (book r i).2.toNNReal)
        Endpoint.NativePricedComponentRun ag g h7 (fun x ↦ scale • height x) chord gap L α guard hg Key K fee sampling := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,hpos,inventory,Tg,ag,cut,L,α,guard,hg,hL,hα,within,buy⟩ :=
    Endpoint.absoluteEndpoint_original_metric_atlas_prices (κ:=Key) (g:=g) (sampling:=sampling)
      (requestedJ:=requestedJ) dimension
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,Tg.ids,inferInstance,inferInstance,
    ag,cut,L,α,guard,hg,hL,hα,within,?_⟩
  intro primaryK primaryFee inverse seed book K fee
  exact buy K fee

/-- Read the prescribed metric of the sum represented by an executed
four-weight series on its original terminal map. -/
theorem _root_.CriticalEmbedding.Endpoint.UniformFeedbackPhysicalSeries.exists_prescribed_metric
    {idx : Type*} [Fintype idx] {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {orders : ℕ → ℕ} {g : Reference.Draft.Metric n M} {Fstar : M → Y} {μ : ℝ} {c : idx → X}
    {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1} {K fee : ℕ → Fin 4 → ℝ≥0}
    {analytic β : ℕ → ℝ} {guard : ℝ} {hg : 0 < guard} {h : ℝ} {hp : 0 < h} {h₁ : h < 1}
    {L α rowPrice : ℝ}
    (series : UniformFeedbackPhysicalSeries ag blocks orders g Fstar μ c s hs K fee analytic β guard hg h hp h₁ L α rowPrice) :
    ∃ F : M → Y, PrescribedMetricWitness g F := by
  obtain ⟨H,fields,_,_,witness⟩ := series
  exact ⟨_,witness⟩

/-- The receiving geometry and both extra derivatives of the first Taylor
mark fit the order requested of this same grouped terminal history. -/
theorem _root_.CriticalEmbedding.Endpoint.spatialGrid_first_nativeTaylor_orders
    {idx : Type*} [Fintype idx] {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {comparison velocity : ℕ → ℝ≥0} (book : ObservedQuarticBlockPrices blocks comparison velocity)
    (requestedJ : ℕ) :
    let d := nativeGridFeedbackDepth n 0
    let m := (blocks.block 1).grade
    let Q := spatialCollaredNativeTaylorOrder n 0 m
    let N := quarticFeedbackOrder m d
    Q+2 ≤ N ∧ N+1 ≤ max 1 (max requestedJ (physicalQuarticFeedbackOrder 0 d+1)) := by
  intro d m Q N
  constructor
  · change m+2*d+2+2 ≤ m+5+3*d
    omega
  · change quarticFeedbackOrder (blocks.block 1).grade d+1 ≤ _
    rw [(book.prices 1).1]
    exact (le_max_right requestedJ (physicalQuarticFeedbackOrder 0 d+1)).trans (le_max_right 1 _)

#print axioms CriticalEmbedding.Endpoint.spatialGrid_first_nativeTaylor_orders

section RefinedGrid

open Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- The radial purchase can reduce the positive-stage caps after the
position estimates have been bought. It preserves the zero-stage cap.
Use its smaller budget for the actual run, pulling the correction rows
from the earlier budget without changing the state or the installation. -/
theorem _root_.CriticalEmbedding.Endpoint.recorded_spatial_weights_on_radial_caps
    {idx : Type*} [Fintype idx] {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {g : Reference.Draft.Metric n M} {Fstar : M → Y} (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    {c : idx → X} {s : {v : ℝ // 0 < v}} (hs : (s:ℝ) ≤ 1)
    {μ : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) {guard : ℝ} (hg : 0 < guard)
    (h₇ : 7 ≤ n) {height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)} {cb db reserve : ℝ}
    {K fee : ℕ → Fin 4 → ℝ≥0}
    (evaluator : WaveformPricedEvaluator ag blocks g g (criticalHeightReadout n h₇) (cb/2) (db/2) reserve K fee)
    (within : guard ≤ reserve)
    (prices : QuarticBlockPrices blocks (fun r ↦ quarticBlockComparisonPrice
      (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)))
    {initial old caps : ℕ → ℝ} (initialPos : ∀ r, 0 < initial r) (positive : ∀ r, 0 < caps r)
    (oldZero : old 0 = initial 0) (same : caps 0 = initial 0) (tail : ∀ r, r ≠ 0 → caps r ≤ old r)
    (installed : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=initial)
      (hα:=initialPos) (guard:=guard) (hg:=hg) height cb db Fstar s μ)
    (geometry : MixedPriceGeometry ag) (sampling : (r : ℕ) → PhysicalFeedbackParameters n r)
    {L α rowPrice : ℝ} :
    let h := installedQuarticAmplitude ag blocks initial guard hg
    let spec := installedQuarticAmplitude_spec ag blocks initial initialPos guard hg
    let depth := nativeGridFeedbackDepth n
    let orders := allQuarticOrders blocks depth
    let grade := fun r : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (r+1))
    let entry := finiteExitCap ag blocks caps guard hg
    EndpointCorrectionOrderReader ag blocks orders c s hs g Fstar μ L α h old guard hg →
    EndpointReferenceTable ag blocks c s Fstar caps guard hg →
    InstalledReferenceRows ag blocks.block c s Fstar h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) →
    FeedbackReferenceTables ag c s Fstar h (blocks.block 0).ε (orders 0) →
    (∀ r (p : PhysicalIterationState (n:=n) (M:=M)),
      PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p →
      p.amplitude ≤ h → p.amplitude ≤ entry r → ‖p.low ag c s‖ ≤ guard →
      (blocks.block r).ε = blockExponent r/2048 →
      (quarticBlockVelocityPrice (K r) : ℝ) ≤ (blocks.block r).velocityPrice →
      (quarticBlockComparisonPrice (grade r) (K r) (fee r) : ℝ) ≤ (blocks.block r).comparisonPrice →
      PhysicalCorrectionOrderAt ag c s blocks.block g Fstar μ L α guard r
        (quarticFeedbackOrder (grade r) (depth r)) p →
      QuarticFeedbackPassRows ag blocks depth c s hs g Fstar μ guard r p →
      IncomingReferenceRows ag blocks.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r p →
      FirstBlockFeedbackHessianAt ag blocks orders c s Fstar r p →
      let windows : FeedbackMaterialWindows ag Key := ⟨geometry,0,0⟩
      let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows
      ∃ (phase : Key → M → ℝ) (wave : Key → ℝ),
        Nonempty (FeedbackComponentWeights (site.withMaterialPhases phase wave) (grade r) (K r) (fee r))) →
    RecordedWeightResult ag c s hs blocks.block g Fstar K fee (fun r ↦ (sampling r).β)
      entry guard μ h spec.1 spec.2.1 := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro h spec depth orders grade entry reader reference rows first make
  have below (r : ℕ) : caps r ≤ old r := by
    by_cases zero : r = 0
    · subst r
      exact (same.trans oldZero.symm).le
    exact tail r zero
  obtain ⟨_,_,margin,_,entrances⟩ := installed
  obtain ⟨_,_,entered,_⟩ := entrances c
  have start : BlockEntrance (PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low ag c s) 0 entry guard 0
      (PhysicalIterationState.first h spec.1 spec.2.1) := by
    refine ⟨entered.1,entered.2.1,entered.2.2.1,?_,entered.2.2.2.2⟩
    change h ≤ finiteExitCap ag blocks caps guard hg 0
    rw [finiteExitCap_congr_at ag blocks caps initial guard hg 0 same]
    exact entered.2.2.2.1
  let β := fun r ↦ (sampling r).β
  refine evaluator guard hg within caps β positive (fun r ↦ (sampling r).beta_pos.le)
    (fun r ↦ (sampling r).fine_width) Fstar smooth c s hs μ hμ hμ₁ h spec.1 spec.2.1 start margin ?_
  intro r p reached std small low
  have amplitude : p.amplitude ≤ h := reached_weight_amplitude_le_initial (A:=ag) (B:=blocks)
    (c:=c) (s:=s) (hs:=hs) (g:=g) (Fstar:=Fstar) (μ:=μ) (ρ:=guard) (hρ:=hg)
    (h:=h) (hp:=spec.1) (hsmall:=spec.2.1) (analytic:=caps) (β:=β)
    (record:=ExecutedQuarticWeights ag c s hs blocks.block g Fstar ((s:ℝ)*μ) K fee β) (r:=r) (p:=p) reached
  have prior := small.trans (finiteExitCap_mono ag blocks caps old guard hg below r)
  have source := reader r p std amplitude prior low.le
  have ordinal : orders r = quarticFeedbackOrder (grade r) (depth r) :=
    congrArg (fun k ↦ quarticFeedbackOrder k (depth r)) (prices (r+1)).1
  have pass := quarticFeedbackPassRows_of_source (B:=blocks) (depth:=depth) hs source
  rw [ordinal] at source
  obtain ⟨_,exp,comp,vel⟩ := prices r
  have velocity : (quarticBlockVelocityPrice (K r) : ℝ) ≤ (blocks.block r).velocityPrice :=
    (congrArg (fun v : ℝ≥0 ↦ (v:ℝ)) vel.symm).le
  have comparison : (quarticBlockComparisonPrice (grade r) (K r) (fee r) : ℝ) ≤ (blocks.block r).comparisonPrice :=
    (congrArg (fun v : ℝ≥0 ↦ (v:ℝ)) comp.symm).le
  obtain ⟨phase,wave,⟨parts⟩⟩ := make r p std amplitude small low.le exp velocity comparison source pass
    (reference.at_amplitude (r:=r) (p:=p) rows amplitude small)
    (firstBlockFeedbackHessianAt_of_table (B:=blocks) (orders:=orders) first r p amplitude)
  let windows : FeedbackMaterialWindows ag Key := ⟨geometry,0,0⟩
  let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows
  let material := site.withMaterialPhases phase wave
  let actual : FeedbackMaterialWindows ag Key := ⟨geometry,material.phase,material.wavelength⟩
  have ready : Nonempty (FeedbackComponentWeights
      (reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p actual)
      (blocks.block (r+1)).grade (K r) (fee r)) := by
    rw [(prices (r+1)).1]
    exact ⟨parts⟩
  obtain ⟨selected⟩ := ready
  exact ⟨selected.weights,reached_priced_quartic_weights_of_components ag blocks c s hs g Fstar smooth
    μ hμ hμ₁ r (sampling r) p (K r) (fee r) actual selected⟩

#print axioms CriticalEmbedding.Endpoint.recorded_spatial_weights_on_radial_caps

open CriticalEmbedding.Phase1 GlobalEmbedding.Upgrade

/-- Use the actual correction ceiling from the measured feedback refinement.
The radial selection may lower its positive entries. The original partition
supplies the initial Hessian table and the measured price of the reference
rows, so neither need be supplied by the selection of the words. -/
theorem _root_.CriticalEmbedding.Endpoint.prescribed_metric_of_measured_radial_weights
    {idx : Type*} [Fintype idx] {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {g : Reference.Draft.Metric n M} {Fstar : M → Y} (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    {c : idx → X} {s : {v : ℝ // 0 < v}} (hs : (s:ℝ) ≤ 1)
    {μ : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) {guard : ℝ} (hg : 0 < guard)
    (h₇ : 7 ≤ n) {height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)} {cb db : ℝ}
    {K fee : ℕ → Fin 4 → ℝ≥0}
    (cut : ∀ i y, |ag.cutoff i y| ≤ 1) (hcb : 0 < cb) (hdb : 0 < db)
    (within : guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
      (criticalHeightReadout n h₇) (half_pos hcb) (half_pos hdb)).choose)
    (ticket : ObservedQuarticBlockPrices blocks (fun r ↦ quarticBlockComparisonPrice
      (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
      ∀ r, CorrectionSourceObservation ag (blocks.block r)
        (quarticFeedbackOrder (blocks.block (r+1)).grade (nativeGridFeedbackDepth n r)))
    {initial : ℕ → ℝ} (initialPos : ∀ r, 0 < initial r)
    (installed : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=initial)
      (hα:=initialPos) (guard:=guard) (hg:=hg) height cb db Fstar s μ)
    (geometry : MixedPriceGeometry ag) (sampling : (r : ℕ) → PhysicalFeedbackParameters n r)
    {L α : ℝ} {G : ℕ}
    (enough : quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0)+1 ≤ G)
    (low : NativeReferenceSecondThird ag c s (1/2) Fstar)
    (jets : ∀ i, ∀ y ∈ ag.observationSet c s i, ∀ j : ℕ, 1 ≤ j → j ≤ G →
      ‖iteratedFDeriv ℝ (j+1) (nativePosition (Fstar ∘ ((ag.chart i).symm : X → M)) (c i) s) y‖ ≤ 1/2)
    (refinement : OriginalFeedbackRefinement ag blocks g Fstar c s hs μ L α guard hg initial G) :
    let h := installedQuarticAmplitude ag blocks initial guard hg
    let depth := nativeGridFeedbackDepth n
    let grade := fun r : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (r+1))
    (∀ ceiling : ℕ → ℝ, (∀ r, 0 < ceiling r) →
      ∃ caps : ℕ → ℝ, (∀ r, 0 < caps r) ∧ caps 0 = initial 0 ∧
      (∀ r, r ≠ 0 → caps r ≤ ceiling r) ∧ EndpointReferenceTable ag blocks c s Fstar caps guard hg ∧
      ∀ rowPrice : ℝ, 0 ≤ rowPrice →
      InstalledReferenceRows ag blocks.block c s Fstar h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) →
      let entry := finiteExitCap ag blocks caps guard hg
      ∀ r (p : PhysicalIterationState (n:=n) (M:=M)),
        PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p →
        p.amplitude ≤ h → p.amplitude ≤ entry r → ‖p.low ag c s‖ ≤ guard →
        (blocks.block r).ε = blockExponent r/2048 →
        (quarticBlockVelocityPrice (K r) : ℝ) ≤ (blocks.block r).velocityPrice →
        (quarticBlockComparisonPrice (grade r) (K r) (fee r) : ℝ) ≤ (blocks.block r).comparisonPrice →
        PhysicalCorrectionOrderAt ag c s blocks.block g Fstar μ L α guard r
          (quarticFeedbackOrder (grade r) (depth r)) p →
        QuarticFeedbackPassRows ag blocks depth c s hs g Fstar μ guard r p →
        IncomingReferenceRows ag blocks.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r p →
        FirstBlockFeedbackHessianAt ag blocks (allQuarticOrders blocks depth) c s Fstar r p →
        let windows : FeedbackMaterialWindows ag Key := ⟨geometry,0,0⟩
        let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows
        ∃ (phase : Key → M → ℝ) (wave : Key → ℝ),
          Nonempty (FeedbackComponentWeights (site.withMaterialPhases phase wave) (grade r) (K r) (fee r))) →
    ∃ F : M → Y, PrescribedMetricWitness g F := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro h depth grade select
  let spec := installedQuarticAmplitude_spec ag blocks initial initialPos guard hg
  have first : FeedbackReferenceTables ag c s Fstar h (blocks.block 0).ε (allQuarticOrders blocks depth 0) :=
    Endpoint.native_feedback_hessian_of_position ag c s Fstar smooth spec.2.1.le
      (blocks.block 0).ε_pos.le enough low jets
  obtain ⟨old,paid,zero,_,_,reader⟩ := refinement.at_quartic_order ((Nat.le_succ _).trans enough)
  obtain ⟨price,nonneg,rows⟩ := exists_measured_installed_reference_rows ag blocks.block
    c s Fstar smooth spec.1.le spec.2.1.le
  obtain ⟨caps,positive,same,tail,reference,make⟩ := select old (fun r ↦ (paid r).1)
  have evaluator := ((exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
    (criticalHeightReadout n h₇) (half_pos hcb) (half_pos hdb)).choose_spec.2.2.2
    K fee blocks ticket.1.prices (fun r c' e he i y hy ↦
      (ticket.2 r c' e he i y hy).lower_grade (by unfold quarticFeedbackOrder; omega))
  have recorded := Endpoint.recorded_spatial_weights_on_radial_caps (L:=L) (α:=α) (rowPrice:=price)
    smooth hs hμ hμ₁ hg h₇ evaluator within ticket.1.prices initialPos positive zero same tail
    installed geometry sampling reader reference rows first (make price nonneg rows)
  obtain ⟨_,_,_,_,witness⟩ := RecordedWeightResult.packetSeries ag c s hs blocks.block g Fstar recorded
  exact ⟨_,witness⟩

#print axioms CriticalEmbedding.Endpoint.prescribed_metric_of_measured_radial_weights

end RefinedGrid

/-- The component continuation of a grid installed with the width and caps
computed from its own atlas, material collar and three inverse prices.
The sampling and fourth-source bounds hold for the same amplitude. The
observations and reference rows belong to this installation at each center. -/
def _root_.CriticalEmbedding.Endpoint.NativeSpatialGridInstallationWith
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (chord gap L α guard : ℝ) (hg : 0 < guard) (primaryK primaryFee : ℕ → ℝ≥0)
    (inverse : ℕ → Fin 3 → MixedInverseRates) (kernel : ℕ → Fin 3 → MaterialGridKernelCosts)
    (seed : ℕ → NativeGridSeedCosts)
    (retain : (M → Y) → {v : ℝ // 0 < v} → ℝ → Prop → Prop) : Prop :=
  let grade := fun r : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (r+1))
  let rates := fun r (i : Fin 3) ↦ MaterialGridKernelCosts.rates basis (inverse r i)
  let sampling := fun r ↦ pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry r (grade r) (rates r) (seed r)
  let book := fun r ↦ spatialFeedbackPrices (q:=q) j dual basis ag geometry r (grade r) (inverse r) (seed r)
  let K := fun r ↦ Fin.cases (primaryK r) (fun i ↦ (book r i).1.toNNReal)
  let fee := fun r ↦ Fin.cases (primaryFee r) (fun i ↦ (book r i).2.toNNReal)
  let fraction := fun r : ℕ ↦
    let common := commonMaterialSpectralFraction (fun i ↦ (kernel r i).spectralFraction j dual basis (inverse r i))
    let spectral := (⟨min 1 (common:ℝ),lt_min zero_lt_one common.2⟩ : {v : ℝ // 0 < v})
    let collared := (⟨min (spectral:ℝ) ((collar.radius:ℝ)/2),lt_min spectral.2 (half_pos collar.radius.2)⟩ : {v : ℝ // 0 < v})
    materialGridFraction n ⟨ag.radius,ag.radius_pos⟩ collared (commonMaterialDeterminantPrice (seed r).determinant)
  let cap := fun r ↦ pricedGridAmplitudeCap (κ:=Key) (q:=q) j dual basis ag geometry r (grade r)
    (rates r) (seed r) (fraction r)
  let commonCap := fun r ↦ commonMaterialGridCap (κ:=Key) (q:=q) j dual basis
    (inverse r) (kernel r) (seed r) ag geometry r (grade r)
  ∃ blocks : PhysicalTransferBlocks ag,
    ObservedQuarticBlockPrices blocks (fun r ↦ quarticBlockComparisonPrice (grade r) (K r) (fee r))
      (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
    (∀ r, CorrectionSourceObservation ag (blocks.block r)
      (quarticFeedbackOrder (blocks.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
    ∀ extra : ℕ → {v : ℝ // 0 < v},
    ∃ (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
      (s : {v : ℝ // 0 < v}) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (I : FiniteInstallationTo g heightMap (criticalHeightReadout n h7) Fstar (chord/2) (gap/4)),
      2 ≤ I.K ∧ retain Fstar s μ (∀ c : idx → X, ∃ (hs : (s:ℝ) ≤ 1) (budget : ℕ → ℝ) (rowPrice : ℝ),
        (∀ r, 0 < budget r ∧ finiteExitCap ag blocks budget guard hg r ≤ cap r) ∧
        (∀ r, finiteExitCap ag blocks budget guard hg r ≤ commonCap r) ∧
        (∀ r, finiteExitCap ag blocks budget guard hg r ≤ (extra r:ℝ)) ∧
        installedQuarticAmplitude ag blocks budget guard hg = h ∧ 0 ≤ rowPrice ∧
        EndpointReferenceTable ag blocks c s Fstar budget guard hg ∧
        InstalledReferenceRows ag blocks.block c s Fstar h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) ∧
        FeedbackReferenceTables ag c s Fstar h (blocks.block 0).ε
          (allQuarticOrders blocks (nativeGridFeedbackDepth n) 0) ∧
        EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks (nativeGridFeedbackDepth n)) c s hs
          g Fstar μ L α h budget guard hg ∧
        (ReachedFeedbackComponents (κ:=Key) ag blocks (nativeGridFeedbackDepth n) g Fstar smooth μ hμ hμ₁ c s hs
          K fee budget sampling guard hg h hp hsmall L α rowPrice → ∃ F : M → Y, PrescribedMetricWitness g F))

/-- The installation projection with no additional terminal data. -/
def _root_.CriticalEmbedding.Endpoint.NativeSpatialGridInstallation
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (chord gap L α guard : ℝ) (hg : 0 < guard) (primaryK primaryFee : ℕ → ℝ≥0)
    (inverse : ℕ → Fin 3 → MixedInverseRates) (kernel : ℕ → Fin 3 → MaterialGridKernelCosts)
    (seed : ℕ → NativeGridSeedCosts) : Prop :=
  Endpoint.NativeSpatialGridInstallationWith (q:=q) j dual basis ag geometry collar g h7
    heightMap chord gap L α guard hg primaryK primaryFee inverse kernel seed (fun _ _ _ run ↦ run)

/-- Request the three caps at once and transport data along the component
continuation for the very same map, scale and frequency. -/
theorem _root_.CriticalEmbedding.Endpoint.NativeSpatialGridInstallationWith.of_schedules
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (chord gap L α guard : ℝ) (hg : 0 < guard) (primaryK primaryFee : ℕ → ℝ≥0)
    (inverse : ℕ → Fin 3 → MixedInverseRates) (kernel : ℕ → Fin 3 → MaterialGridKernelCosts)
    (seed : ℕ → NativeGridSeedCosts)
    (retain : (M → Y) → {v : ℝ // 0 < v} → ℝ → Prop → Prop)
    (lift : ∀ f e μ, ∀ {r t : Prop}, (r → t) → retain f e μ r → retain f e μ t)
    (buy : ∀ K fee schedule, Endpoint.NativePricedComponentRunWith ag g h7 heightMap chord gap L α guard hg
      Key K fee schedule retain) :
    Endpoint.NativeSpatialGridInstallationWith (q:=q) j dual basis ag geometry collar g h7
      heightMap chord gap L α guard hg primaryK primaryFee inverse kernel seed retain := by
  classical
  delta Endpoint.NativeSpatialGridInstallationWith
  intro grade rates sampling book K fee fraction cap commonCap
  obtain ⟨blocks,ticket,mc,mcPos,_,install⟩ := buy K fee sampling
  refine ⟨blocks,ticket.1,ticket.2,?_⟩
  intro extra
  let request := fun r ↦ min (cap r) (min (commonCap r) (extra r:ℝ))
  have positive (r : ℕ) : 0 < request r :=
    lt_min
      (pricedGridAmplitudeCap_spec (κ:=Key) (q:=q) j dual basis ag geometry r (grade r) (rates r) (seed r) (fraction r)).1
      (lt_min (commonMaterialGridCap_spec (κ:=Key) (q:=q) j dual basis
        (inverse r) (kernel r) (seed r) ag geometry r (grade r)).1 (extra r).property)
  obtain ⟨Fstar,smooth,s,μ,hμ,hμ₁,I,length,atCenter⟩ := install request positive
  let initial := weightInitialAllowance request mc
  let h := installedQuarticAmplitude ag blocks initial guard hg
  have spec := installedQuarticAmplitude_spec ag blocks initial (weightInitialAllowance_pos positive mcPos) guard hg
  refine ⟨h,spec.1,spec.2.1,Fstar,smooth,s,μ,hμ,hμ₁,I,length,?_⟩
  refine lift Fstar s μ ?_ atCenter
  intro supply c
  obtain ⟨hs,budget,rowPrice,bounded,_,sameAmplitude,nonnegative,table,rows,reader,first,run⟩ := supply c
  have fits (r : ℕ) : finiteExitCap ag blocks budget guard hg r ≤ request r :=
    (finiteExitCap_le_weight_allowance ag blocks budget guard hg r).trans ((bounded r).2.trans (min_le_left _ _))
  exact ⟨hs,budget,rowPrice,fun r ↦ ⟨(bounded r).1,(fits r).trans (min_le_left _ _)⟩,
    fun r ↦ ((fits r).trans (min_le_right _ _)).trans (min_le_left _ _),
    fun r ↦ ((fits r).trans (min_le_right _ _)).trans (min_le_right _ _),
    sameAmplitude,nonnegative,table,rows,first,reader,
    fun parts ↦ (run parts).exists_prescribed_metric⟩

/-- Install the grouped chain with its own priced-grid sampling parameters and the
amplitude cap of the elected material collar. The finite exit bounds apply after
tightening the analytic budget at every reached prefix of this installation. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_grid_installation
    {S F J : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (g : Reference.Draft.Metric n M)
    (requestedJ : ℕ) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ (h7 : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (scale : ℝ), 0 < scale ∧
    ∃ (chord gap : ℝ) (bounds : Reference.Draft.heightMargins (fun x ↦ scale • height x) distance chord gap),
    ∃ (idx : Type u) (finite : Fintype idx) (decideIdx : DecidableEq idx),
      letI := finite
      letI := decideIdx
      ∃ (ag : BufferedScalarAtlas idx n M) (cut : ∀ i y, |ag.cutoff i y| ≤ 1),
      ∃ (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧
        guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
          (criticalHeightReadout n h7) (half_pos bounds.1) (half_pos bounds.2.1)).choose ∧
      let geometry := spatialObservedPriceGeometry ag
      ∃ collar : MaterialPhaseCollar ag geometry.window,
      ∀ (primaryK primaryFee : ℕ → ℝ≥0) (inverse : ℕ → Fin 3 → MixedInverseRates)
        (kernel : ℕ → Fin 3 → MaterialGridKernelCosts) (seed : ℕ → NativeGridSeedCosts),
        Endpoint.NativeSpatialGridInstallation (q:=q) j dual basis ag geometry collar g h7
          (fun x ↦ scale • height x) chord gap L α guard hg primaryK primaryFee inverse kernel seed := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,hpos,inventory,Tg,ag,cut,L,α,guard,hg,hL,hα,within,buy⟩ :=
    Endpoint.absoluteEndpoint_original_metric_atlas_schedules (κ:=Key) (g:=g) (requestedJ:=requestedJ) dimension
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,Tg.ids,inferInstance,inferInstance,ag,cut,L,α,guard,hg,hL,hα,within,?_⟩
  intro geometry
  obtain ⟨collar⟩ := exists_materialPhaseCollar ag geometry.window geometry.closed geometry.inside
  refine ⟨collar,?_⟩
  intro primaryK primaryFee inverse kernel seed
  exact Endpoint.NativeSpatialGridInstallationWith.of_schedules (q:=q) j dual basis ag geometry collar g h7
    (fun x ↦ scale • height x) chord gap L α guard hg primaryK primaryFee inverse kernel seed
    (fun _ _ _ run ↦ run) (fun _ _ _ {r t} f ↦ f) buy

open GlobalEmbedding.Paper.SymmetricSquareNorms in
/-- The row bound precedes the seed rates. The rows are on the terminal
map of the installed grid with the stress basis and the normal rank
used by all three inverse prices. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_grid_with_updated_rows
    {F J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (g : Reference.Draft.Metric n M)
    (requestedJ : ℕ) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ (h7 : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (scale : ℝ), 0 < scale ∧
    ∃ (chord gap : ℝ) (bounds : Reference.Draft.heightMargins (fun x ↦ scale • height x) distance chord gap),
    ∃ (idx : Type u) (finite : Fintype idx) (decideIdx : DecidableEq idx),
      letI := finite
      letI := decideIdx
      ∃ (ag : BufferedScalarAtlas idx n M) (cut : ∀ i y, |ag.cutoff i y| ≤ 1),
      ∃ (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧
        guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
          (criticalHeightReadout n h7) (half_pos bounds.1) (half_pos bounds.2.1)).choose ∧
      ∃ (b : Module.Basis (Fin n) ℝ X) (rank : ℕ) (B₀ : ℝ), 0 ≤ B₀ ∧
      let j := (NativeStress.coordinateEquiv b).toLinearEquiv.symm
      let geometry := spatialObservedPriceGeometry ag
      ∃ collar : MaterialPhaseCollar ag geometry.window,
      ∀ (primaryK primaryFee : ℕ → ℝ≥0) (inverse : ℕ → Fin 3 → MixedInverseRates)
        (kernel : ℕ → Fin 3 → MaterialGridKernelCosts) (seed : ℕ → NativeGridSeedCosts),
        Endpoint.NativeSpatialGridInstallationWith (q:=rank) j dual basis ag geometry collar g h7
          (fun x ↦ scale • height x) chord gap L α guard hg primaryK primaryFee inverse kernel seed
          (fun f e μ run ↦ Endpoint.FundedUpdatedRoomRows ag j rank f e μ guard B₀ ∧ run) := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,hpos,inventory,b,Tg,ag,cut,L,α,guard,hg,hL,hα,within,B₀,hB,buy⟩ :=
    Endpoint.absoluteEndpoint_original_metric_atlas_schedules_with_row_price (κ:=Key) (g:=g) (requestedJ:=requestedJ) dimension
  let rank := (Fintype.card (Fin inventory.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))))
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,Tg.ids,inferInstance,inferInstance,ag,cut,L,α,guard,hg,hL,hα,within,b,rank,B₀,hB,?_⟩
  intro j geometry
  obtain ⟨collar⟩ := exists_materialPhaseCollar ag geometry.window geometry.closed geometry.inside
  refine ⟨collar,?_⟩
  intro primaryK primaryFee inverse kernel seed
  exact Endpoint.NativeSpatialGridInstallationWith.of_schedules (q:=rank) j dual basis ag geometry collar g h7
    (fun x ↦ scale • height x) chord gap L α guard hg primaryK primaryFee inverse kernel seed
    (fun f e μ run ↦ Endpoint.FundedUpdatedRoomRows ag j rank f e μ guard B₀ ∧ run)
    (fun _ _ _ {r t} send h ↦ ⟨h.1,send h.2⟩) buy

/-- Buy the primary velocity and comparison slots from the fixed growing
menu, its physical overlap count and the single-node reconstruction price.
The other three slots, their schedule and their caps use the same seed table. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_material_installation
    {S F J : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    {Index Param : Type*} [Fintype Index] [NormedAddCommGroup Param] [NormedSpace ℝ Param] [FiniteDimensional ℝ Param]
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (g : Reference.Draft.Metric n M)
    (requestedJ : ℕ) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ (h7 : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (scale : ℝ), 0 < scale ∧
    ∃ (chord gap : ℝ) (bounds : Reference.Draft.heightMargins (fun x ↦ scale • height x) distance chord gap),
    ∃ (idx : Type u) (finite : Fintype idx) (decideIdx : DecidableEq idx),
      letI := finite
      letI := decideIdx
      ∃ (ag : BufferedScalarAtlas idx n M) (cut : ∀ i y, |ag.cutoff i y| ≤ 1),
      ∃ (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧
        guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
          (criticalHeightReadout n h7) (half_pos bounds.1) (half_pos bounds.2.1)).choose ∧
      let geometry := spatialObservedPriceGeometry ag
      ∃ collar : MaterialPhaseCollar ag geometry.window,
      ∀ (menu : ℕ → GrowingPrimaryMenu Index Param n) (tags nodes : ℕ → ℕ)
        (halo overlap atom freq nodeError : ℕ → ℝ≥0) (inverse : ℕ → Fin 3 → MixedInverseRates)
        (kernel : ℕ → Fin 3 → MaterialGridKernelCosts) (initial : ℕ → NativeGridSeedCosts),
        let grade := fun r : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (r+1))
        let order := fun r ↦ quarticFeedbackOrder (grade r) (nativeGridFeedbackDepth n r)
        let gains := fun r ↦ spatialPrimaryTotalPrice n (tags r) (nodes r) (halo r) (atom r)
        let count := fun r ↦ primaryGridCountRate n (tags r * nodes r) (halo r) (overlap r)
        let raw := fun r ↦ (initial r).withSpatialGaussian ag geometry r (grade r) (count r) (atom r)
          ((menu r).positionPrice (order r+1)) (freq r)
        let movement := fun r ↦ (gains r * (packetTransitionPrice
          (ag.integerPacketTransitionCost geometry.window geometry.closed geometry.inside (order r)) (order r) *
          spatialPrimaryNativePrice (order r) (freq r) ((menu r).positionPrice (order r+1)))).toNNReal
        let errorFee := fun r ↦ (gains r * (gaussianProjectionFactor ag geometry.window geometry.closed
          geometry.inside (grade r) * nodeError r)).toNNReal
        Endpoint.NativeSpatialGridInstallation (q:=q) j dual basis ag geometry collar g h7
          (fun x ↦ scale • height x) chord gap L α guard hg movement errorFee inverse kernel raw := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,within,collar,buy⟩ :=
    Endpoint.absoluteEndpoint_spatial_grid_installation (q:=q) j dual basis dimension g requestedJ
  letI := finite
  letI := decideIdx
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,within,?_⟩
  intro geometry
  refine ⟨collar,?_⟩
  intro menu tags nodes halo overlap atom freq nodeError inverse kernel initial grade order gains count raw movement errorFee
  exact buy movement errorFee inverse kernel raw

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_material_installation

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_grid_installation


#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_component_prices
#print axioms CriticalEmbedding.Endpoint.UniformFeedbackPhysicalSeries.exists_prescribed_metric

section PurchasedGridExit
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

/-- Run the installed endpoint on the three actual purchases. The primary
can choose its origin after the mesh is known. The two later suppliers see
the returns of this very solve, including the vanishing cubic mean. -/
theorem _root_.CriticalEmbedding.Endpoint.NativeSpatialGridInstallationWith.with_common_grid_sources
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (chord gap L α guard : ℝ) (hg : 0 < guard) (primaryK primaryFee : ℕ → ℝ≥0)
    (inverse : ℕ → Fin 3 → MixedInverseRates) (kernel : ℕ → Fin 3 → MaterialGridKernelCosts)
    (seed : ℕ → NativeGridSeedCosts)
    (paid : (M → Y) → {v : ℝ // 0 < v} → ℝ → Prop)
    (installed : Endpoint.NativeSpatialGridInstallationWith (q := q) j dual basis ag geometry collar g h7
      heightMap chord gap L α guard hg primaryK primaryFee inverse kernel seed (fun f e μ run ↦ paid f e μ ∧ run))
    (carry : ∀ a, tsupport (ag.part a) ⊆ geometry.window a)
    (extra : ℕ → {t : ℝ // 0 < t}) (c : idx → X) (coarseGrid : Bool) :
  let grade := fun r : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (r+1))
  let rates := fun r (i : Fin 3) ↦ MaterialGridKernelCosts.rates basis (inverse r i)
  let sampling := fun r ↦ pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry r (grade r) (rates r) (seed r)
  let book := fun r ↦ spatialFeedbackPrices (q:=q) j dual basis ag geometry r (grade r) (inverse r) (seed r)
  let K := fun r ↦ Fin.cases (primaryK r) (fun i ↦ (book r i).1.toNNReal)
  let fee := fun r ↦ Fin.cases (primaryFee r) (fun i ↦ (book r i).2.toNNReal)
  let fraction := fun r : ℕ ↦
    let common := commonMaterialSpectralFraction (fun i ↦ (kernel r i).spectralFraction j dual basis (inverse r i))
    let spectral := (⟨min 1 (common:ℝ),lt_min zero_lt_one common.2⟩ : {v : ℝ // 0 < v})
    let collared := (⟨min (spectral:ℝ) ((collar.radius:ℝ)/2),lt_min spectral.2 (half_pos collar.radius.2)⟩ : {v : ℝ // 0 < v})
    materialGridFraction n ⟨ag.radius,ag.radius_pos⟩ collared (commonMaterialDeterminantPrice (seed r).determinant)
  let gridCap := fun r ↦ pricedGridAmplitudeCap (κ:=Key) (q:=q) j dual basis ag geometry r (grade r)
    (rates r) (seed r) (fraction r)
  let commonCap := fun r ↦ commonMaterialGridCap (κ:=Key) (q:=q) j dual basis
    (inverse r) (kernel r) (seed r) ag geometry r (grade r)
  ∃ (blocks : PhysicalTransferBlocks ag)
      (ticket : ObservedQuarticBlockPrices blocks (fun r ↦ quarticBlockComparisonPrice (grade r) (K r) (fee r))
        (fun r ↦ quarticBlockVelocityPrice (K r)))
      (h : ℝ) (hp : 0 < h) (hsmall : h < 1)
      (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
      (s : {t : ℝ // 0 < t}) (hs : (s:ℝ) ≤ 1) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
      (I : FiniteInstallationTo g heightMap (criticalHeightReadout n h7) Fstar (chord/2) (gap/4)),
      2 ≤ I.K ∧ paid Fstar s μ ∧ ∃ rowPrice : ℝ, 0 ≤ rowPrice ∧
      ((∀ r (p : PhysicalIterationState (n:=n) (M:=M)),
        PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p →
        p.amplitude ≤ h → p.amplitude ≤ commonCap r → p.amplitude ≤ (extra r:ℝ) →
        ‖p.low ag c s‖ < guard →
        PhysicalCorrectionOrderAt ag c s blocks.block g Fstar μ L α guard r
          (quarticFeedbackOrder (grade r) (nativeGridFeedbackDepth n r)) p →
        QuarticFeedbackPassRows ag blocks (nativeGridFeedbackDepth n) c s hs g Fstar μ guard r p →
        IncomingReferenceRows ag blocks.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r p →
        FirstBlockFeedbackHessianAt ag blocks (allQuarticOrders blocks (nativeGridFeedbackDepth n)) c s Fstar r p →
        let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ unit r (sampling r) p
          (⟨geometry,0,0⟩ : FeedbackMaterialWindows ag Key)
        let depth := nativeGridFeedbackDepth n r
        let atlasPrices := (seed r).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r (grade r)
        let paid := prepaidGridBook (κ:=Key) («ι»:=idx) (q:=q) (M:=M) j dual basis (grade r) depth
          (fun i ↦ (rates r i).buffered) atlasPrices (nativeGridCountRate idx n)
        let band := fun y : ℝ ↦ y = blockExponent r ∨ y = blockExponent r + 2*(sampling r).β
        ∃ (phase : Key → M → ℝ) (wave : Key → ℝ),
        let material := site.withMaterialPhases phase wave
        ∃ (primary : PrimaryFeedbackComponents material (grade r) (primaryK r) (primaryFee r))
          (cover : MixedPrimaryCover material primary.selected),
          cover.countRate ≤ (seed r).primaryCount.coefficient ∧
          (cover.loss:ℝ) ≤ ((seed r).primaryCount.loss:ℝ)*((sampling r).β+(sampling r).η) ∧
          primary.selected.weight.mean = 0 ∧
          (∀ (i : Fin 3) (y : ℝ), band y → ∀ a z, z ∈ material.obs a →
            let w : {t : ℝ // 0 < t} := ⟨Real.sqrt (site.amplitude^y),
              Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
            material.observedVelocityWindow primary.selected a (quarticFeedbackSourceOrder (grade r) depth i)
              w (paid.2 0) ((sampling r).β+(sampling r).η) 0 z) ∧
          ∀ b : {t : ℝ // 0 < t},
            (b:ℝ) = (if coarseGrid then Real.sqrt (site.amplitude^(blockExponent r))
              else physicalGridSpacing site.amplitude p.width (blocks.block r).ε (sampling r).detLoss (fraction r)) →
            (b:ℝ) ≤ 1 → (∀ y, band y → Real.sqrt (site.amplitude^y) ≤ b) →
            2*materialGridRadius n b ≤ ag.radius →
            (∀ (i : Fin 3) (Δ : ℝ), 0 < Δ → Δ ≤ 1 →
              site.amplitude^(sampling r).detLoss ≤ ((seed r).det i:ℝ)*Δ →
              (b:ℝ) ≤ Δ ∧ 2*materialGridRadius n b ≤ collar.radius) →
            ∃ o : idx → X, ∀ box : Finset (Fin n → ℤ),
              ∀ stencil : ∀ a z, z ∈ tsupport (ag.part a) →
                gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
              (∀ i : Fin 3, PhysicalGridSelectedPurchase (q:=q) material o b box j dual basis
                (inverse r i) (kernel r i) (quarticFeedbackSourceOrder (grade r) depth i)
                (site.amplitude^(sampling r).detLoss) ((seed r).det i) stencil) →
              Nonempty (CommonGridFourthSourceStages (q:=q) j dual basis (inverse r) (kernel r) (seed r)
                site phase wave r (grade r) o b box primary.selected cover)) →
        ∃ F : M → Y, PrescribedMetricWitness g F) := by
  intro grade rates sampling book K fee fraction gridCap commonCap
  obtain ⟨blocks,ticket,_,install⟩ := installed
  obtain ⟨h,hp,hsmall,Fstar,smooth,s,μ,hμ,unit,I,length,funded,atCenter⟩ := install extra
  obtain ⟨hs,budget,rowPrice,limits,common,tight,_,nonneg,_,_,_,_,finish⟩ := atCenter c
  refine ⟨blocks,ticket,h,hp,hsmall,Fstar,smooth,s,hs,μ,hμ,unit,I,length,funded,rowPrice,nonneg,?_⟩
  intro supply
  apply finish
  unfold ReachedFeedbackComponents
  intro β σ cap system record r p reached std small low source pass rows hessian
  have amplitude : p.amplitude ≤ h := reached_weight_amplitude_le_initial (A:=ag) (B:=blocks)
    (c:=c) (s:=s) (hs:=hs) (g:=g) (Fstar:=Fstar) (μ:=μ) (ρ:=guard) (hρ:=hg)
    (h:=h) (hp:=hp) (hsmall:=hsmall) (analytic:=budget) (β:=β) (record:=record) (r:=r) (p:=p) reached
  have bound : p.amplitude ≤ commonCap r := small.trans (common r)
  have ordinal : allQuarticOrders blocks (nativeGridFeedbackDepth n) r =
      quarticFeedbackOrder (grade r) (nativeGridFeedbackDepth n r) :=
    congrArg (fun k ↦ quarticFeedbackOrder k (nativeGridFeedbackDepth n r)) (ticket.prices (r+1)).1
  rw [ordinal] at source
  let windows : FeedbackMaterialWindows ag Key := ⟨geometry,0,0⟩
  let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ unit r (sampling r) p windows
  obtain ⟨phase,wave,primary,cover,many,loss,zero,velocity,provide⟩ :=
    supply r p std amplitude bound (small.trans (tight r)) low source pass rows hessian
  let material := site.withMaterialPhases phase wave
  have exponent := (ticket.prices r).2.1
  let spectral := commonMaterialSpectralFraction
    (fun i ↦ (kernel r i).spectralFraction j dual basis (inverse r i))
  let clip : {v : ℝ // 0 < v} := ⟨min 1 (spectral:ℝ),lt_min zero_lt_one spectral.2⟩
  let scale : {v : ℝ // 0 < v} :=
    ⟨min (clip:ℝ) ((collar.radius:ℝ)/2),lt_min clip.2 (half_pos collar.radius.2)⟩
  let price := commonMaterialDeterminantPrice (seed r).determinant
  have entry : p.amplitude ≤ physicalFeedbackEntryCap r (fraction r:ℝ)⁻¹ 1 :=
    (small.trans (limits r).2).trans (pricedGridAmplitudeCap_spec (κ:=Key) (q:=q)
      j dual basis ag geometry r (grade r) (rates r) (seed r) (fraction r)).2.2.1
  have standard : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p := std
  obtain ⟨pos,wideSmall,wideAtlas,wideFits,span⟩ :=
    standard.material_grid_spacing exponent (sampling r) scale price entry
  let wide : {v : ℝ // 0 < v} :=
    ⟨physicalGridSpacing p.amplitude p.width (blocks.block r).ε (sampling r).detLoss (fraction r),pos⟩
  have chooseMesh : ∃ b : {v : ℝ // 0 < v},
      (b:ℝ) = (if coarseGrid then Real.sqrt (site.amplitude^(blockExponent r))
        else physicalGridSpacing site.amplitude p.width (blocks.block r).ε (sampling r).detLoss (fraction r)) ∧
      (b:ℝ) ≤ wide ∧ ∀ y : ℝ, y = blockExponent r ∨ y = blockExponent r+2*(sampling r).β →
        Real.sqrt (site.amplitude^y) ≤ b := by
    cases coarseGrid
    · exact ⟨wide,rfl,le_rfl,wideFits⟩
    · let a : {v : ℝ // 0 < v} := ⟨Real.sqrt (site.amplitude^(blockExponent r)),
        Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      refine ⟨a,rfl,wideFits _ (Or.inl rfl),?_⟩
      intro y band
      apply Real.sqrt_le_sqrt
      apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      rcases band with eq | eq
      · exact eq.ge
      · rw [eq]
        exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sampling r).beta_pos.le)
  obtain ⟨b,beq,sub,fits⟩ := chooseMesh
  have narrow : (b:ℝ) ≤ 1 := sub.trans wideSmall
  have shrink : materialGridRadius n b ≤ materialGridRadius n wide :=
    mul_le_mul_of_nonneg_left sub (add_nonneg (Real.sqrt_nonneg _) zero_le_one)
  have atlas : 2*materialGridRadius n b ≤ ag.radius :=
    (mul_le_mul_of_nonneg_left shrink (by norm_num : (0:ℝ) ≤ 2)).trans wideAtlas
  have localize (i : Fin 3) (Δ : ℝ) (hd : 0 < Δ)
      (paid : site.amplitude^(sampling r).detLoss ≤ ((seed r).det i:ℝ)*Δ) :
      materialGridRadius n b ≤ (scale:ℝ)*Δ :=
    shrink.trans (span Δ (paid.trans (mul_le_mul_of_nonneg_right
      (le_commonMaterialDeterminantPrice (seed r).determinant i) hd.le)))
  have size (i : Fin 3) (Δ : ℝ) (hd : 0 < Δ) (upper : Δ ≤ 1)
      (paid : site.amplitude^(sampling r).detLoss ≤ ((seed r).det i:ℝ)*Δ) :
      (b:ℝ) ≤ Δ ∧ 2*materialGridRadius n b ≤ collar.radius := by
    have here := localize i Δ hd paid
    have unitScale : (scale:ℝ) ≤ 1 := (min_le_left (clip:ℝ) ((collar.radius:ℝ)/2)).trans (min_le_left 1 (spectral:ℝ))
    have radius : (scale:ℝ) ≤ (collar.radius:ℝ)/2 := min_le_right _ _
    have inside : (b:ℝ) ≤ materialGridRadius n b :=
      le_mul_of_one_le_left b.2.le (le_add_of_nonneg_left (Real.sqrt_nonneg _))
    refine ⟨inside.trans (here.trans (mul_le_of_le_one_left hd.le unitScale)),?_⟩
    have half := here.trans ((mul_le_of_le_one_right scale.2.le upper).trans radius)
    linarith only [half]
  obtain ⟨o,atOrigin⟩ := provide b beq narrow fits atlas size
  obtain ⟨box,stencil⟩ := exists_gridStencil_truncation ag c s o b
  have purchase (i : Fin 3) : PhysicalGridSelectedPurchase (q:=q) material o b box j dual basis
      (inverse r i) (kernel r i) (quarticFeedbackSourceOrder (grade r) (nativeGridFeedbackDepth n r) i)
      (site.amplitude^(sampling r).detLoss) ((seed r).det i) stencil := by
    intro U V W stage primaryCover x Δ palette labels rad floors supplied
    refine exists_selected_material_grid_geometry material o b box stencil j dual basis (inverse r i)
      (kernel r i) (quarticFeedbackSourceOrder (grade r) (nativeGridFeedbackDepth n r) i)
      U V W stage primaryCover x Δ atlas ?_ supplied
    intro cell label
    have positive : 0 < Δ cell label := pos_of_mul_pos_right
      ((Real.rpow_pos_of_pos site.positive _).trans_le (floors cell label).2) ((seed r).det i).2
    have spec : (scale:ℝ) ≤ ((kernel r i).spectralFraction j dual basis (inverse r i):ℝ) :=
      le_trans (show (scale:ℝ) ≤ spectral from (min_le_left (clip:ℝ) ((collar.radius:ℝ)/2)).trans (min_le_right 1 (spectral:ℝ)))
        (commonMaterialSpectralFraction_le
          (fun k ↦ (kernel r k).spectralFraction j dual basis (inverse r k)) i)
    exact ⟨positive,(floors cell label).1,(localize i _ positive (floors cell label).2).trans
      (mul_le_mul_of_nonneg_right spec positive.le)⟩
  obtain ⟨data⟩ := atOrigin box stencil purchase
  obtain ⟨_,_,parts,_⟩ := CommonGridFourthSourceStages.spatial_components
    (q:=q) (K₀:=primaryK r) (E₀:=primaryFee r) j dual basis site phase wave r (grade r)
    (inverse r) (kernel r) (seed r) o b box primary.selected cover primary rfl data stencil purchase
    narrow fits rfl bound many loss carry velocity zero
  refine ⟨⟨geometry,material.phase,material.wavelength⟩,?_⟩
  rw [(ticket.prices (r+1)).1]
  exact ⟨parts⟩

/-- Project the common-grid construction to the original installation interface. -/
theorem _root_.CriticalEmbedding.Endpoint.NativeSpatialGridInstallation.with_common_grid_sources
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (chord gap L α guard : ℝ) (hg : 0 < guard) (primaryK primaryFee : ℕ → ℝ≥0)
    (inverse : ℕ → Fin 3 → MixedInverseRates) (kernel : ℕ → Fin 3 → MaterialGridKernelCosts)
    (seed : ℕ → NativeGridSeedCosts)
    (installed : Endpoint.NativeSpatialGridInstallation (q := q) j dual basis ag geometry collar g h7
      heightMap chord gap L α guard hg primaryK primaryFee inverse kernel seed)
    (carry : ∀ a, tsupport (ag.part a) ⊆ geometry.window a)
    (extra : ℕ → {t : ℝ // 0 < t}) (c : idx → X) :
  let grade := fun r : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (r+1))
  let rates := fun r (i : Fin 3) ↦ MaterialGridKernelCosts.rates basis (inverse r i)
  let sampling := fun r ↦ pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry r (grade r) (rates r) (seed r)
  let book := fun r ↦ spatialFeedbackPrices (q:=q) j dual basis ag geometry r (grade r) (inverse r) (seed r)
  let K := fun r ↦ Fin.cases (primaryK r) (fun i ↦ (book r i).1.toNNReal)
  let fee := fun r ↦ Fin.cases (primaryFee r) (fun i ↦ (book r i).2.toNNReal)
  let fraction := fun r : ℕ ↦
    let common := commonMaterialSpectralFraction (fun i ↦ (kernel r i).spectralFraction j dual basis (inverse r i))
    let spectral := (⟨min 1 (common:ℝ),lt_min zero_lt_one common.2⟩ : {v : ℝ // 0 < v})
    let collared := (⟨min (spectral:ℝ) ((collar.radius:ℝ)/2),lt_min spectral.2 (half_pos collar.radius.2)⟩ : {v : ℝ // 0 < v})
    materialGridFraction n ⟨ag.radius,ag.radius_pos⟩ collared (commonMaterialDeterminantPrice (seed r).determinant)
  let gridCap := fun r ↦ pricedGridAmplitudeCap (κ:=Key) (q:=q) j dual basis ag geometry r (grade r)
    (rates r) (seed r) (fraction r)
  let commonCap := fun r ↦ commonMaterialGridCap (κ:=Key) (q:=q) j dual basis
    (inverse r) (kernel r) (seed r) ag geometry r (grade r)
  ∃ (blocks : PhysicalTransferBlocks ag)
      (ticket : ObservedQuarticBlockPrices blocks (fun r ↦ quarticBlockComparisonPrice (grade r) (K r) (fee r))
        (fun r ↦ quarticBlockVelocityPrice (K r)))
      (h : ℝ) (hp : 0 < h) (hsmall : h < 1)
      (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
      (s : {t : ℝ // 0 < t}) (hs : (s:ℝ) ≤ 1) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
      (I : FiniteInstallationTo g heightMap (criticalHeightReadout n h7) Fstar (chord/2) (gap/4)),
      2 ≤ I.K ∧ ∃ rowPrice : ℝ, 0 ≤ rowPrice ∧
      ((∀ r (p : PhysicalIterationState (n:=n) (M:=M)),
        PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p →
        p.amplitude ≤ h → p.amplitude ≤ commonCap r → p.amplitude ≤ (extra r:ℝ) →
        ‖p.low ag c s‖ < guard →
        PhysicalCorrectionOrderAt ag c s blocks.block g Fstar μ L α guard r
          (quarticFeedbackOrder (grade r) (nativeGridFeedbackDepth n r)) p →
        QuarticFeedbackPassRows ag blocks (nativeGridFeedbackDepth n) c s hs g Fstar μ guard r p →
        IncomingReferenceRows ag blocks.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r p →
        FirstBlockFeedbackHessianAt ag blocks (allQuarticOrders blocks (nativeGridFeedbackDepth n)) c s Fstar r p →
        let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ unit r (sampling r) p
          (⟨geometry,0,0⟩ : FeedbackMaterialWindows ag Key)
        let depth := nativeGridFeedbackDepth n r
        let atlasPrices := (seed r).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r (grade r)
        let paid := prepaidGridBook (κ:=Key) («ι»:=idx) (q:=q) (M:=M) j dual basis (grade r) depth
          (fun i ↦ (rates r i).buffered) atlasPrices (nativeGridCountRate idx n)
        let band := fun y : ℝ ↦ y = blockExponent r ∨ y = blockExponent r + 2*(sampling r).β
        ∃ (phase : Key → M → ℝ) (wave : Key → ℝ),
        let material := site.withMaterialPhases phase wave
        ∃ (primary : PrimaryFeedbackComponents material (grade r) (primaryK r) (primaryFee r))
          (cover : MixedPrimaryCover material primary.selected),
          cover.countRate ≤ (seed r).primaryCount.coefficient ∧
          (cover.loss:ℝ) ≤ ((seed r).primaryCount.loss:ℝ)*((sampling r).β+(sampling r).η) ∧
          primary.selected.weight.mean = 0 ∧
          (∀ (i : Fin 3) (y : ℝ), band y → ∀ a z, z ∈ material.obs a →
            let w : {t : ℝ // 0 < t} := ⟨Real.sqrt (site.amplitude^y),
              Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
            material.observedVelocityWindow primary.selected a (quarticFeedbackSourceOrder (grade r) depth i)
              w (paid.2 0) ((sampling r).β+(sampling r).η) 0 z) ∧
          ∀ b : {t : ℝ // 0 < t},
            (b:ℝ) = physicalGridSpacing site.amplitude p.width (blocks.block r).ε (sampling r).detLoss
              (fraction r) →
            (b:ℝ) ≤ 1 → (∀ y, band y → Real.sqrt (site.amplitude^y) ≤ b) →
            2*materialGridRadius n b ≤ ag.radius →
            (∀ (i : Fin 3) (Δ : ℝ), 0 < Δ → Δ ≤ 1 →
              site.amplitude^(sampling r).detLoss ≤ ((seed r).det i:ℝ)*Δ →
              (b:ℝ) ≤ Δ ∧ 2*materialGridRadius n b ≤ collar.radius) →
            ∃ o : idx → X, ∀ box : Finset (Fin n → ℤ),
              ∀ stencil : ∀ a z, z ∈ tsupport (ag.part a) →
                gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
              (∀ i : Fin 3, PhysicalGridSelectedPurchase (q:=q) material o b box j dual basis
                (inverse r i) (kernel r i) (quarticFeedbackSourceOrder (grade r) depth i)
                (site.amplitude^(sampling r).detLoss) ((seed r).det i) stencil) →
              Nonempty (CommonGridFourthSourceStages (q:=q) j dual basis (inverse r) (kernel r) (seed r)
                site phase wave r (grade r) o b box primary.selected cover)) →
        ∃ F : M → Y, PrescribedMetricWitness g F) := by
  have keep : Endpoint.NativeSpatialGridInstallationWith (q:=q) j dual basis ag geometry collar g h7
      heightMap chord gap L α guard hg primaryK primaryFee inverse kernel seed (fun _ _ _ run ↦ True ∧ run) := by
    obtain ⟨blocks,ticket,checks,install⟩ := installed
    refine ⟨blocks,ticket,checks,?_⟩
    intro tighter
    obtain ⟨h,hp,hsmall,Fstar,smooth,s,μ,hμ,unit,I,length,atCenter⟩ := install tighter
    exact ⟨h,hp,hsmall,Fstar,smooth,s,μ,hμ,unit,I,length,trivial,atCenter⟩
  obtain ⟨blocks,ticket,h,hp,hsmall,Fstar,smooth,s,hs,μ,hμ,unit,I,length,_,rest⟩ :=
    Endpoint.NativeSpatialGridInstallationWith.with_common_grid_sources (q:=q) j dual basis ag geometry collar g h7
      heightMap chord gap L α guard hg primaryK primaryFee inverse kernel seed
      (fun _ _ _ ↦ True) keep carry extra c false
  exact ⟨blocks,ticket,h,hp,hsmall,Fstar,smooth,s,hs,μ,hμ,unit,I,length,rest⟩

#print axioms CriticalEmbedding.Endpoint.NativeSpatialGridInstallation.with_common_grid_sources

end PurchasedGridExit

section RegisteredPrimary
open CriticalEmbedding.Phase1 Correction.Phase1 Correction.IntegerCarriers IsManifold
open scoped BigOperators Classical
set_option maxHeartbeats 1800000

private theorem registered_zero_native (e : OpenPartialHomeomorph M X) (z : X) (m : ℕ) (δ : ℝ) :
    NativePacketBound e z m δ (0 : M → Y) 0 := by
  refine ⟨by simp,?_⟩
  intro j _
  change δ^j*‖iteratedFDerivWithin ℝ (j+1) (fun _ : X ↦ (0:Y)) e.target z‖ ≤ 0
  simp [iteratedFDerivWithin_const_of_ne (by omega : j+1 ≠ 0)]

private theorem registered_zero_strain (F : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (σ : ℝ) :
    linearStrain (I:=IM) σ F (0 : M → Y) = 0 := by
  funext x
  ext u v
  change σ⁻¹*metricCrossTerm (I:=IM) F (fun _ : M ↦ (0 : Y)) x u v = 0
  rw [←deriv_actual_metric_path F _ smooth contMDiff_const]
  simp

private theorem registered_zero_jet (z : X) (k : ℕ) (δ : ℝ) :
    Nonempty (QuarticComponentJet (fun _ : X ↦ (0:ℝ)) z k δ 0) := by
  refine ⟨⟨univ,isOpen_univ,mem_univ _,contDiffWithinAt_const,?_⟩⟩
  cases k with
  | zero => simp [norm_iteratedFDerivWithin_zero]
  | succ j => simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero j)]

/-- A single-letter harmonic may have a singular pencil. Carry the actual
strain left by its normal and tangential returns into the transport term,
retaining the two real variations in the complex equation. -/
theorem _root_.CriticalEmbedding.Endpoint.registered_harmonic_germ
    (mode : QuarticModeField n M) (F : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (e : OpenPartialHomeomorph M X) (u v z : X) (k : ℕ)
    (σ δ wave fee : ℝ) (hσ : σ ≠ 0) (hw : wave ≠ 0)
    (carrier principal : X → ℂ) (unit : ∀ y, carrier y ≠ 0)
    (residual : QuarticComponentJet (fun y ↦ quarticPacketComponent e u v
      (linearStrain (I:=IM) σ F mode.realField) y - (carrier y * principal y).re) z k δ fee) :
    Nonempty (QuarticModeGerm mode F e u v z k σ δ wave fee carrier principal) := by
  let re := primaryMetricSpeed F mode.realField e u v
  let im := primaryMetricSpeed F mode.imagField e u v
  let diff (y : X) : ℂ := ((σ⁻¹ * re y : ℝ) : ℂ) +
    Complex.I * ((σ⁻¹ * im y : ℝ) : ℂ) - carrier y * principal y
  let transport (y : X) := (carrier y)⁻¹ * (((wave⁻¹ : ℝ) : ℂ) * diff y)
  have cancels (y : X) : carrier y * transport y = ((wave⁻¹ : ℝ) : ℂ) * diff y := by
    dsimp only [transport]
    rw [← mul_assoc,mul_inv_cancel₀ (unit y),one_mul]
  have actual : (fun y ↦ wave * (carrier y * transport y).re) =
      fun y ↦ quarticPacketComponent e u v (linearStrain (I:=IM) σ F mode.realField) y -
        (carrier y * principal y).re := by
    funext y
    rw [cancels,← primaryMetricSpeed_divided F mode.realField smooth mode.realSmooth]
    simp only [diff,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,one_mul,sub_zero,add_zero]
    rw [← mul_assoc,mul_inv_cancel₀ hw,one_mul]
  refine ⟨⟨transport,actual.symm ▸ residual,fun y _ ↦ unit y,?_⟩⟩
  intro y _
  change (carrier y)⁻¹ * ((re y : ℂ) + Complex.I * (im y : ℂ)) =
    (σ : ℂ) * (principal y + (wave : ℂ) * transport y)
  have hs : (σ:ℂ) ≠ 0 := by exact_mod_cast hσ
  have hv : (wave:ℂ) ≠ 0 := by exact_mod_cast hw
  dsimp only [transport,diff]
  push_cast
  field_simp [unit y,hs,hv] <;> ring

/-- Use the integer inverse on mixed words only. For an ordinary harmonic
the real strain defect of the placed pair pays the very same slot, with
the same principal symbol that occurs in the mean comparison. -/
theorem _root_.CriticalEmbedding.Endpoint.registered_return_mode
    {idx : Type*} [Fintype idx] (site : MixedPhysicalSite Key idx n M) {N : ℕ}
    (data : QuarticComponentData n idx N) (m : ℕ) (a : Fin N) (mode : QuarticModeField n M)
    (word : Key →₀ ℤ) (body : Set M) (closed : IsClosed body)
    (realSupport : tsupport mode.realField ⊆ body) (imagSupport : tsupport mode.imagField ⊆ body)
    (off : ∀ b y, y ∈ (site.chart b).target → (site.chart b).symm y ∉ body →
      data.carrier b a y ≠ 0 ∧ ∀ u v, data.principal b a u v y = 0)
    (fees : ∀ b, ∀ z ∈ site.obs b, 0 ≤ data.packetValue b z a ∧ ∀ k ≤ m, 0 ≤ data.packetError b z k a)
    (mixed : 2 ≤ word.support.card → ∀ b, ∀ z ∈ site.obs b, (site.chart b).symm z ∈ body →
      Nonempty (IntegerModeObservation data b a (site.chart b) z site.reference site.σ site.δ m mode))
    (ordinary : word.support.card ≤ 1 → data.wavelength a ≠ 0 ∧
      (∀ b y, data.carrier b a y ≠ 0) ∧
      ∀ b, ∀ z ∈ site.obs b, (site.chart b).symm z ∈ body →
        NativePacketBound (site.chart b) z (m+2) site.δ mode.realField (data.packetValue b z a) ∧
        ∀ k ≤ m, ∀ u v : X, Nonempty (QuarticComponentJet
          (fun y ↦ quarticPacketComponent (site.chart b) u v
            (linearStrain (I:=IM) site.σ site.reference mode.realField) y -
            (data.carrier b a y * data.principal b a u v y).re)
          z k site.δ (data.packetError b z k a * (‖u‖*‖v‖)))) :
    data.ModeReady site.chart site.obs site.reference site.σ site.δ m a mode := by
  have target : ∀ b, site.obs b ⊆ (site.chart b).target :=
    fun b _ hz ↦ nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
  apply data.modeReady_of_closed_body site.chart site.obs target site.reference site.σ site.δ m
    a mode body closed realSupport imagSupport off fees
  intro b z hz member
  by_cases many : 2 ≤ word.support.card
  · exact (mixed many b z hz member).some.active (target b hz) (Real.rpow_nonneg site.positive.le _)
  obtain ⟨wave,unit,active⟩ := ordinary (by omega)
  obtain ⟨native,jet⟩ := active b z hz member
  refine ⟨native,?_⟩
  intro k hk u v
  exact Endpoint.registered_harmonic_germ mode site.reference site.smooth (site.chart b) u v z k
    site.σ site.δ (data.wavelength a) _ (mul_ne_zero site.scale.property.ne' site.slope_ne)
    wave (data.carrier b a) (data.principal b a u v) (unit b) (jet k hk u v).some

/-- A measured family can have different numbers of angular atoms at
different sites. Use its existing enumeration for both the primary field
and its Fourier labels. A single mass estimate pays both block prices. -/
theorem _root_.CriticalEmbedding.Endpoint.exists_registered_primary_components
    {idx : Type*} [Fintype idx] (site : MixedPhysicalSite Key idx n M)
    (W : QuarticWeight n M) (m : ℕ) (K fee : ℝ≥0)
    (zero : W.mean = 0) (wave : ∀ a, W.wavelength a ≠ 0)
    (cover : MixedPrimaryCover site (⟨W,sampledPrimaryLabel⟩ : MixedPhysicalWeight Key n M))
    (nativePrice jetPrice : ℝ≥0) (reserve : (cover.loss:ℝ) ≤ 1/40)
    (budget : (cover.countRate:ℝ)*nativePrice ≤ K) (errorBudget : (cover.countRate:ℝ)*jetPrice ≤ fee)
    (native : ∀ b z, z ∈ site.obs b → ∀ a,
      (site.chart b).symm z ∈ tsupport (W.realField a) ∪ tsupport (W.imagField a) →
      NativePacketBound (site.chart b) z (m+2) site.δ (W.realField a) nativePrice)
    (jets : ∀ b z, z ∈ site.obs b → ∀ a,
      (site.chart b).symm z ∈ tsupport (W.realField a) ∪ tsupport (W.imagField a) →
      ∀ k, k ≤ m → ∀ u v : X, Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (site.chart b) u v
        (linearStrain (I:=IM) site.σ site.reference (W.realField a)) y)
        z k site.δ ((jetPrice:ℝ)*site.amplitude^(2:ℝ)*(‖u‖*‖v‖)))) :
    ∃ paid : PrimaryFeedbackComponents site m K fee, paid.selected =
      (⟨W,sampledPrimaryLabel⟩ : MixedPhysicalWeight Key n M) := by
  let active := activeIntegerPacketModes site.chart cover.source cover.body
  let mass (b : idx) (z : X) (a : Fin W.count) : ℝ := if a ∈ active b z then 1 else 0
  have localMass (b : idx) (z : X) (hz : z ∈ site.obs b) :
      ∑ a, mass b z a ≤ (cover.countRate:ℝ)*site.amplitude^(-(cover.loss:ℝ)) := by
    have eq : Finset.univ.filter (fun a ↦ a ∈ active b z) = active b z := by ext; simp
    simp only [mass,← Finset.sum_filter,eq,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact cover.count b z hz
  let mode (i : Fin W.count) : QuarticModeField n M := ⟨W.realField i,W.imagField i,W.realSmooth i⟩
  let base : QuarticMeanField n M := ⟨W.mean,W.meanSmooth⟩
  let data : QuarticComponentData n idx W.count :=
    { wavelength := W.wavelength
      carrier := fun b a ↦ materialIntegerPhase (sampledPrimaryLabel a) (site.phase b) (site.wavelength b)
      principal := fun _ _ _ _ _ ↦ 0
      meanValue := fun _ _ ↦ 0
      packetValue := fun b z a ↦ mass b z a*nativePrice
      meanError := fun _ _ _ ↦ 0
      packetError := fun b z _ a ↦ mass b z a*((jetPrice:ℝ)*site.amplitude^(2:ℝ)) }
  have charge (b : idx) (z : X) (hz : z ∈ site.obs b) (p : ℝ) (hp : 0 ≤ p) :
      ∑ a, mass b z a*p ≤ (cover.countRate:ℝ)*p*site.amplitude^(-(cover.loss:ℝ)) := by
    rw [← Finset.sum_mul,mul_right_comm (cover.countRate:ℝ) p]
    exact mul_le_mul_of_nonneg_right (localMass b z hz) hp
  have totals (b : idx) (z : X) (hz : z ∈ site.obs b) :=
    spatialPrimary_two_charges site.positive site.small cover.countRate.property nativePrice.property jetPrice.property reserve
      (charge b z hz _ nativePrice.property)
      (charge b z hz _ (mul_nonneg jetPrice.property (Real.rpow_nonneg site.positive.le (2:ℝ))))
  refine ⟨⟨W.count,data,base,mode,sampledPrimaryLabel,?_,?_,?_,?_⟩,rfl⟩
  · intro b z hz
    refine ⟨?_,?_⟩
    · simpa only [base,zero,data] using registered_zero_native (site.chart b) z (m+2) site.δ
    intro k hk u v
    have eq : (fun y ↦ quarticPacketComponent (site.chart b) u v (0:TensorSection (I:=IM) (M:=M)) y -
        quarticPacketComponent (site.chart b) u v (linearStrain (I:=IM) site.σ site.reference base.field) y -
        ∑ a, (data.carrier b a y*data.principal b a u v y).re) = fun _ : X ↦ (0:ℝ) := by
      funext y
      simp [base,zero,data,registered_zero_strain site.reference site.smooth site.σ,quarticPacketComponent,chartBilinCoefficient]
    rw [eq]
    simpa only [data,zero_mul] using registered_zero_jet z k site.δ
  · intro a
    have unit (b : idx) (y : X) : data.carrier b a y ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [show ‖data.carrier b a y‖ = 1 from materialIntegerPhase_unit _ _ _ _]; norm_num)
    apply data.modeReady_of_closed_body site.chart site.obs
      (fun b _ hz ↦ nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz)
      site.reference site.σ site.δ m a (mode a)
      (tsupport (W.realField a) ∪ tsupport (W.imagField a))
      ((isClosed_tsupport _).union (isClosed_tsupport _)) subset_union_left subset_union_right
      (fun b y _ _ ↦ ⟨unit b y,fun _ _ ↦ rfl⟩)
    · intro b z _
      have nonneg : 0 ≤ mass b z a := by dsimp [mass]; split <;> norm_num
      exact ⟨mul_nonneg nonneg nativePrice.property,fun _ _ ↦
        mul_nonneg nonneg (mul_nonneg jetPrice.property (Real.rpow_nonneg site.positive.le _))⟩
    intro b z hz hit
    have selected : mass b z a = 1 := by
      have live : a ∈ active b z := by
        simp only [active,activeIntegerPacketModes,Finset.mem_filter,Finset.mem_univ,true_and]
        exact hit.elim (cover.realBody a) (cover.imagBody a)
      exact if_pos live
    refine ⟨?_,?_⟩
    · simpa only [data,mode,selected,one_mul] using native b z hz a hit
    intro k hk u v
    apply primaryModeGerm_of_homogeneous_strain (mode a) site.reference site.smooth (site.chart b) u v z k
      site.σ site.δ (W.wavelength a) _ (mul_ne_zero site.scale.property.ne' site.slope_ne) (wave a) (data.carrier b a)
      (unit b)
    simpa only [data,mode,selected,one_mul] using (jets b z hz a hit k hk u v).some
  · intro b z hz
    simp only [data,pow_one,zero_add,mul_zero,zero_mul,zero_div,Real.rpow_zero,mul_one]
    exact (totals b z hz).1.trans (mul_le_mul_of_nonneg_right budget (Real.rpow_nonneg site.positive.le _))
  · intro b z hz k hk
    simp only [data,pow_one,zero_add]
    exact (totals b z hz).2.trans (mul_le_mul_of_nonneg_right errorBudget (Real.rpow_nonneg site.positive.le _))

#print axioms CriticalEmbedding.Endpoint.exists_registered_primary_components
open Filter

section RegisteredMasks
open Endpoint.GaussianPrimary

private theorem registered_mask_positions (ξ : StrongDual ℝ X) (f g : X → Y)
    (c : X) (d : {s : ℝ // 0<s}) (mask : X → ℝ) (z : X) :
    let m := fun y : X => mask (c+(d:ℝ) • y)
    GaussianPrimary.realPosition ξ (m • f) (m • g) c d z =
      mask z • GaussianPrimary.realPosition ξ f g c d z ∧
    GaussianPrimary.imagPosition ξ (m • f) (m • g) c d z =
      mask z • GaussianPrimary.imagPosition ξ f g c d z := by
  intro m
  have same : c+(d:ℝ) • GaussianPrimary.offset c d z=z := by
    rw [GaussianPrimary.offset,smul_smul,mul_inv_cancel₀ d.property.ne',one_smul]
    abel
  have amp (a : X → Y) : GaussianPrimary.positionAmplitude (m • a) c d z =
      mask z • GaussianPrimary.positionAmplitude a c d z := by
    simp only [GaussianPrimary.positionAmplitude,Pi.smul_apply,m,same,smul_smul]
    congr 1
    ring
  let phase := Complex.exp (((GaussianPrimary.phase ξ c z/(d:ℝ)^2:ℝ):ℂ)*Complex.I)
  have carry (j : Fin (criticalDim n)) :
      phase*((GaussianPrimary.positionAmplitude (m • f) c d z j:ℂ)+
        Complex.I*(GaussianPrimary.positionAmplitude (m • g) c d z j:ℂ)) =
      (mask z:ℂ)*(phase*((GaussianPrimary.positionAmplitude f c d z j:ℂ)+
        Complex.I*(GaussianPrimary.positionAmplitude g c d z j:ℂ))) := by
    rw [amp f,amp g]
    change phase*(((mask z*(GaussianPrimary.positionAmplitude f c d z) j:ℝ):ℂ)+
      Complex.I*((mask z*(GaussianPrimary.positionAmplitude g c d z) j:ℝ):ℂ))=_
    push_cast
    ring
  constructor
  · ext j
    change (phase*_).re=mask z*(phase*_).re
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      using congrArg Complex.re (carry j)
  · ext j
    change (phase*_).im=mask z*(phase*_).im
    simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      using congrArg Complex.im (carry j)

/-- Apply the room amplitude to the two spatial profiles without
changing the center, chart, cutoff or carrier frequency. -/
def _root_.CriticalEmbedding.Convergence.FixedGaussianMaterial.withRegisteredMask
    {idx : Type*} [Fintype idx] {site : MixedPhysicalSite Key idx n M}
    («D» : FixedGaussianMaterial site) (mask : X → ℝ) (smooth : ContDiff ℝ ∞ mask) :
    FixedGaussianMaterial site :=
  let frozen := fun y ↦ mask («D».center+(«D».width:ℝ) • y)
  have reg : ContDiff ℝ ∞ frozen := smooth.comp (contDiff_const.add (contDiff_id.const_smul _))
  { «D» with
    cosine := frozen • «D».cosine
    sine := frozen • «D».sine
    cosine_regular := reg.smul «D».cosine_regular
    sine_regular := reg.smul «D».sine_regular }

theorem _root_.CriticalEmbedding.Convergence.FixedGaussianMaterial.registered_mask_native
    {idx : Type*} [Fintype idx] {site : MixedPhysicalSite Key idx n M}
    («D» : FixedGaussianMaterial site) (mask : X → ℝ) (smooth : ContDiff ℝ ∞ mask) :
    let B := «D».withRegisteredMask mask smooth
    ∀ z : X, B.nativeReal z = mask z • «D».nativeReal z ∧
      B.nativeImag z = mask z • «D».nativeImag z := by
  intro B
  let frozen := fun y ↦ mask («D».center+(«D».width:ℝ) • y)
  have re : B.realShape = frozen • «D».realShape := by
    funext y
    change «D».cutoff y • (frozen y • «D».cosine y) = frozen y • («D».cutoff y • «D».cosine y)
    rw [smul_smul,smul_smul,mul_comm]
  have im : B.imagShape = frozen • «D».imagShape := by
    funext y
    change «D».cutoff y • (frozen y • «D».sine y) = frozen y • («D».cutoff y • «D».sine y)
    rw [smul_smul,smul_smul,mul_comm]
  intro z
  unfold FixedGaussianMaterial.nativeReal FixedGaussianMaterial.nativeImag
  rw [re,im]
  exact registered_mask_positions «D».frequency «D».realShape «D».imagShape «D».center «D».width mask z

theorem _root_.CriticalEmbedding.Convergence.FixedGaussianMaterial.registered_mask_fields
    {idx : Type*} [Fintype idx] {site : MixedPhysicalSite Key idx n M}
    («D» : FixedGaussianMaterial site) (mask : X → ℝ) (smooth : ContDiff ℝ ∞ mask)
    (amp : M → ℝ) (onChart : ∀ x ∈ «D».chart.source, mask («D».chart x) = amp x) :
    let B := «D».withRegisteredMask mask smooth
    B.onManifold B.nativeReal = amp • «D».onManifold «D».nativeReal ∧
    B.onManifold B.nativeImag = amp • «D».onManifold «D».nativeImag := by
  intro B
  have eq := «D».registered_mask_native mask smooth
  have same : B.chart = «D».chart := rfl
  constructor
  · funext x
    simp only [FixedGaussianMaterial.onManifold,same,Pi.smul_apply]
    by_cases hx : x ∈ «D».chart.source
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,Function.comp_apply,Function.comp_apply,
        (eq («D».chart x)).1,onChart x hx]
    · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx,smul_zero]
  · funext x
    simp only [FixedGaussianMaterial.onManifold,same,Pi.smul_apply]
    by_cases hx : x ∈ «D».chart.source
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,Function.comp_apply,Function.comp_apply,
        (eq («D».chart x)).2,onChart x hx]
    · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx,smul_zero]

#print axioms CriticalEmbedding.Convergence.FixedGaussianMaterial.registered_mask_fields
/-- The charged amplitude localizes both positions to the intersection
of the original cutoff body with the support of the room amplitude. -/
theorem _root_.CriticalEmbedding.Convergence.FixedGaussianMaterial.registered_mask_support
    {idx : Type*} [Fintype idx] {site : MixedPhysicalSite Key idx n M}
    («D» : FixedGaussianMaterial site) (mask : X → ℝ) (smooth : ContDiff ℝ ∞ mask)
    (amp : M → ℝ) (onChart : ∀ x ∈ «D».chart.source, mask («D».chart x) = amp x) (a : ℝ) :
    let B := «D».withRegisteredMask mask smooth
    tsupport (a • B.onManifold B.nativeReal) ∪ tsupport (a • B.onManifold B.nativeImag) ⊆
      «D».chart.symm '' («D».body ∩ «D».chart.symm ⁻¹' tsupport amp) := by
  intro B
  have keep (f : M → Y) (held : tsupport f ⊆ «D».chart.symm '' «D».body) :
      tsupport (a • (amp • f)) ⊆ «D».chart.symm '' («D».body ∩ «D».chart.symm ⁻¹' tsupport amp) := by
    have both : tsupport (a • (amp • f)) ⊆ tsupport f ∩ tsupport amp := by
      apply closure_minimal _ ((isClosed_tsupport _).inter (isClosed_tsupport _))
      intro x hx
      change a • (amp x • f x) ≠ 0 at hx
      exact ⟨subset_tsupport _ (show f x ≠ 0 from fun h ↦ hx (by rw [h,smul_zero,smul_zero])),
        subset_tsupport _ (show amp x ≠ 0 from fun h ↦ hx (by rw [h,zero_smul,smul_zero]))⟩
    intro x hx
    obtain ⟨y,hy,eq⟩ := held (both hx).1
    exact ⟨y,⟨hy,show «D».chart.symm y ∈ tsupport amp by rw [eq]; exact (both hx).2⟩,eq⟩
  obtain ⟨re,im⟩ := «D».registered_mask_fields mask smooth amp onChart
  change tsupport (a • («D».withRegisteredMask mask smooth).onManifold
      («D».withRegisteredMask mask smooth).nativeReal) ∪
    tsupport (a • («D».withRegisteredMask mask smooth).onManifold
      («D».withRegisteredMask mask smooth).nativeImag) ⊆ _
  rw [re,im]
  exact union_subset (keep _ «D».real_spec.2.1) (keep _ «D».imag_spec.2.1)

#print axioms CriticalEmbedding.Convergence.FixedGaussianMaterial.registered_mask_support

end RegisteredMasks

/-- A point in the observed support comes from the charged part of the
source chart. Only the projection germs there enter the chart change. -/
private theorem registered_occupied_projection {idx : Type*} [Fintype idx]
    {L : MixedPhysicalSite Key idx n M} (B : FixedGaussianMaterial L)
    (K : Set X) (subset : K ⊆ B.body)
    (m S : ℕ) (buffer : {v : ℝ // 0 < v}) (E : ℝ≥0) (row : X → X → X → ℝ)
    (exactRow : ∀ x ∈ K, ∀ u v, B.spatialSite.sourceProjection L.reference L.σ u v =ᶠ[𝓝 x]
      (((B.width:ℝ)^2*((B.width:ℝ)/buffer)^S) • row u v))
    (smooth : ∀ x ∈ K, ∀ u v, ContDiffAt ℝ m (row u v) x)
    (jets : ∀ x ∈ K, ∀ k ≤ m, ∀ u v, L.δ^k*‖iteratedFDeriv ℝ k (row u v) x‖ ≤ (E:ℝ)*‖u‖*‖v‖)
    (ratio : (B.width:ℝ)^2*((B.width:ℝ)/buffer)^S ≤ L.amplitude^(2:ℝ))
    (b : idx) (z : X) (hz : z ∈ L.obs b) (activeK : (L.chart b).symm z ∈ B.chart.symm '' K)
    (k : ℕ) (hk : k ≤ m) (u v : X) :
    let price := gaussianProjectionFactor L.atlas L.window L.closed L.inside m*E*L.amplitude^(2:ℝ)
    Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (L.chart b) u v
      (linearStrain (I:=IM) L.σ L.reference (B.onManifold B.nativeReal)) y) z k L.δ (price*(‖u‖*‖v‖))) := by
  intro price
  let F := B.spatialSite
  let T := gaussianProjectionTransition L.atlas L.window L.closed L.inside m
  let A := gaussianProjectionFactor L.atlas L.window L.closed L.inside m
  have early := gaussianProjectionFactor_spec L.atlas L.window L.closed L.inside m
  have tpos : 0 ≤ T := zero_le_one.trans early.1
  have apos : 0 ≤ A := early.2.1
  have hob := nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale
  have zt := nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) (L.center b) L.scale hz
  have pn : 0 ≤ price := mul_nonneg (mul_nonneg apos E.2) (Real.rpow_nonneg L.positive.le _)
  have pay := mul_nonneg pn (mul_nonneg (norm_nonneg u) (norm_nonneg v))
  apply F.linearStrain_jet_on_support (L.chart b) hob L.reference L.σ u v z zt k L.δ _ pay
  intro hit
  have active : (L.chart b).symm z ∈ B.chart.symm '' B.body := image_mono subset activeK
  have xmem : B.chart ((L.chart b).symm z) ∈ K := by
    obtain ⟨x,hx,eq⟩ := activeK
    rw [← eq,B.chart.right_inv (B.target (subset hx))]
    exact hx
  let gain := (B.width:ℝ)^2*((B.width:ℝ)/buffer)^S
  have gain0 : 0 ≤ gain := mul_nonneg (sq_nonneg _) (pow_nonneg (div_nonneg B.width.2.le buffer.2.le) _)
  let unit := (E:ℝ)*L.amplitude^(2:ℝ)
  have unit0 : 0 ≤ unit := mul_nonneg E.2 (Real.rpow_nonneg L.positive.le _)
  have read (q : ℕ) (hq : q ≤ k) (a d : X) :
      L.δ^q*‖iteratedFDeriv ℝ q (F.sourceProjection L.reference L.σ a d) (B.chart ((L.chart b).symm z))‖ ≤ unit*‖a‖*‖d‖ := by
    let x := B.chart ((L.chart b).symm z)
    have reg := (smooth x xmem a d).of_le (show (q:ℕ∞ω) ≤ (m:ℕ∞ω) by exact_mod_cast hq.trans hk)
    have germ : B.spatialSite.sourceProjection L.reference L.σ a d =ᶠ[𝓝 x] (fun t ↦ gain • row a d t) := exactRow x xmem a d
    rw [(germ.iteratedFDeriv ℝ q).eq_of_nhds,iteratedFDeriv_const_smul_apply' reg,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg gain0]
    calc
      _ = gain*(L.δ^q*‖iteratedFDeriv ℝ q (row a d) x‖) := by ring
      _ ≤ gain*((E:ℝ)*‖a‖*‖d‖) := mul_le_mul_of_nonneg_left (jets x xmem q (hq.trans hk) a d) gain0
      _ ≤ L.amplitude^(2:ℝ)*((E:ℝ)*‖a‖*‖d‖) := mul_le_mul_of_nonneg_right ratio (by positivity)
      _ = _ := by dsimp only [unit]; ring
  have trans := early.2.2.2 L.center L.scale L.smallScale B.source b z hz (B.window active)
  obtain ⟨p⟩ := F.observed_projection_bound (L.chart b) hob L.reference L.smooth L.σ z zt hit k L.δ T unit
    (Real.rpow_pos_of_pos L.positive _) (Real.rpow_le_one L.positive.le L.small L.exponent_nonneg)
    tpos unit0 (fun j hj hq ↦ trans j hj (by omega)) read u v
  refine ⟨⟨p.window,p.isOpen,p.mem,p.reg,p.bound.trans ?_⟩⟩
  rw [show price = A*unit by dsimp only [price,unit,A]; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (early.2.2.1 k hk) unit0)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Read a variable number of registered atoms without changing their
enumeration. The determinant reserve pays the overlap exponent. The
reconstruction depth buys two powers of the current amplitude before
the summation over active real modes. -/
theorem _root_.CriticalEmbedding.Endpoint.registered_primary_of_source_rows
    {idx : Type*} [Fintype idx] {r : ℕ} (par : PhysicalFeedbackParameters n r)
    (site : MixedPhysicalSite Key idx n M) (ph : Key → M → ℝ) (wv : Key → ℝ)
    (W : QuarticWeight n M) (m steps : ℕ) (K fee : ℝ≥0)
    (zero : W.mean = 0) (src : Fin W.count → FixedGaussianMaterial site)
    (cover : MixedPrimaryCover (site.withMaterialPhases ph wv)
      (⟨W,sampledPrimaryLabel⟩ : MixedPhysicalWeight Key n M))
    (loss : cover.loss = ((n:ℝ≥0)*2)*⟨par.β,par.beta_pos.le⟩)
    (occupied : Fin W.count → Set X) (bodies : ∀ a, occupied a ⊆ (src a).body)
    (supported : ∀ a, tsupport (W.realField a) ∪ tsupport (W.imagField a) ⊆
      (src a).chart.symm '' occupied a)
    (coeff : Fin W.count → ℝ) (hcoeff : ∀ a, 0 ≤ coeff a)
    (real : ∀ a, W.realField a = coeff a • (src a).onManifold (src a).nativeReal)
    (wave : ∀ a, W.wavelength a = ((src a).width:ℝ)^2)
    (width : ∀ a, ((src a).width:ℝ) ≤ 1) (band : ∀ a, site.δ ≤ W.wavelength a)
    (carrier : Fin W.count → X → ℝ)
    (raw : ∀ a, SampledGaussianMaterial (src a).chart (occupied a)
      ((src a).onManifold (src a).nativeReal) ((src a).onManifold (src a).nativeImag)
      (carrier a) (W.wavelength a) (m+2))
    (buffer : {v : ℝ // 0 < v}) (depth : nativeGridFeedbackDepth n r+1 ≤ steps)
    (gap : ∀ a, ((src a).width:ℝ)/buffer ≤ site.amplitude^(physicalFeedbackMargin r))
    (row : Fin W.count → X → X → X → ℝ) (price : Fin W.count → ℝ≥0)
    (identity : ∀ a, ∀ x ∈ occupied a, ∀ u v, (src a).spatialSite.sourceProjection site.reference site.σ u v
      =ᶠ[𝓝 x] ((W.wavelength a)*(((src a).width:ℝ)/buffer)^steps) • row a u v)
    (regular : ∀ a, ∀ x ∈ occupied a, ∀ u v, ContDiffAt ℝ m (row a u v) x)
    (bounds : ∀ a, ∀ x ∈ occupied a, ∀ k ≤ m, ∀ u v,
      site.δ^k*‖iteratedFDeriv ℝ k (row a u v) x‖ ≤ (price a:ℝ)*‖u‖*‖v‖)
    (nativePrice jetPrice : ℝ≥0)
    (nativeCap : ∀ a, coeff a*(packetTransitionPrice (site.transition (m+2)) (m+2)*
      spatialPrimaryNativePrice (m+2) ‖(raw a).frequency‖ (raw a).profile) ≤ nativePrice)
    (jetCap : ∀ a, coeff a*(gaussianProjectionFactor site.atlas site.window site.closed site.inside m*price a) ≤ jetPrice)
    (budget : (cover.countRate:ℝ)*nativePrice ≤ K) (errorBudget : (cover.countRate:ℝ)*jetPrice ≤ fee) :
    ∃ paid : PrimaryFeedbackComponents (site.withMaterialPhases ph wv) m K fee,
      paid.selected = (⟨W,sampledPrimaryLabel⟩ : MixedPhysicalWeight Key n M) := by
  have reserve : (cover.loss:ℝ) ≤ 1/40 := by
    rw [loss]
    change (n:ℝ)*2*par.β ≤ 1/40
    have paid := par.determinant_loss
    unfold physicalFeedbackMargin at paid
    linarith only [paid,par.eta_pos,blockExponent_le r]
  have positive (a : Fin W.count) : W.wavelength a ≠ 0 := by
    rw [wave a]
    exact pow_ne_zero 2 (src a).width.2.ne'
  have located (a : Fin W.count) (b : idx) (z : X)
      (hit : (site.chart b).symm z ∈ tsupport (W.realField a) ∪ tsupport (W.imagField a)) :
      (site.chart b).symm z ∈ (src a).chart.symm '' (src a).body :=
    image_mono (bodies a) (supported a hit)
  refine Endpoint.exists_registered_primary_components (site.withMaterialPhases ph wv) W m K fee
    zero positive cover nativePrice jetPrice reserve budget errorBudget ?_ ?_
  · intro b z hz a hit
    have small : ((raw a).spatial:ℝ) ≤ 1 := by
      have sq : ((raw a).spatial:ℝ)^2 = ((src a).width:ℝ)^2 := (raw a).width.symm.trans (wave a)
      exact ((sq_eq_sq₀ (raw a).spatial.2.le (src a).width.2.le).1 sq).le.trans (width a)
    have he := nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
    have ht := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
    have hs := nativeChart_mem_maximalAtlas (site.atlas.smoothChart (src a).source) (site.center (src a).source) site.scale
    have member := (src a).window (located a b z hit)
    have localHit := supported a hit
    obtain ⟨y,hy,eq⟩ := localHit
    have ty := (src a).target (bodies a hy)
    have source := eq ▸ (src a).chart.map_target ty
    have atY : (src a).chart ((site.chart b).symm z) = y := by rw [← eq,(src a).chart.right_inv ty]
    have hδ : 0 ≤ site.δ := (Real.rpow_pos_of_pos site.positive _).le
    have smallWave : W.wavelength a ≤ 1 := by rw [wave a]; exact pow_le_one₀ (src a).width.2.le (width a)
    have here := ((raw a).native_pair small hδ (band a) y hy).1
    have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside (m+2)
    have observed := nativePacketBound_chart_transition (src a).chart (site.chart b) hs he _
      (src a).real_spec.1 z ht source (m+2) site.δ hδ ((band a).trans smallWave)
      (site.transition (m+2)) (spatialPrimaryNativePrice (m+2) ‖(raw a).frequency‖ (raw a).profile) tr.1
      (fun j hj hjm ↦ tr.2 site.center site.scale site.smallScale (src a).source b z hz member j hj (by omega))
      (atY.symm ▸ here)
    have bought := nativePacketBound_nonnegative_smul (src a).real_spec.1 he ht (hcoeff a) observed
    rw [real a]
    exact ⟨bought.1.trans (nativeCap a),fun k hk ↦ (bought.2 k hk).trans (nativeCap a)⟩
  · intro b z hz a hit k hk u v
    have gain : 2 ≤ physicalFeedbackMargin r*(steps:ℝ) := by
      have high := mul_le_mul_of_nonneg_left
        (show ((nativeGridFeedbackDepth n r+1:ℕ):ℝ) ≤ steps by exact_mod_cast depth)
        (physicalFeedbackMargin_pos r).le
      linarith only [(nativeGridFeedbackDepth_spec n r).1,high]
    have ratio := (spatialPrimary_depth_ratio site.positive site.small (sq_nonneg ((src a).width:ℝ))
      (pow_le_one₀ (src a).width.2.le (width a)) (src a).width.2.le buffer.2 (gap a) steps gain).2
    obtain ⟨p⟩ := registered_occupied_projection (src a) (occupied a) (bodies a) m steps buffer (price a) (row a)
      (by simpa only [wave a] using identity a) (regular a) (bounds a) ratio b z hz (supported a hit) k hk u v

    let f := fun y ↦ quarticPacketComponent (site.chart b) u v
      (linearStrain (I:=IM) site.σ site.reference ((src a).onManifold (src a).nativeReal)) y
    change Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (site.chart b) u v
      (linearStrain (I:=IM) site.σ site.reference (W.realField a)) y) z k site.δ
      ((jetPrice:ℝ)*site.amplitude^(2:ℝ)*(‖u‖*‖v‖)))
    have actual : (fun y ↦ quarticPacketComponent (site.chart b) u v
        (linearStrain (I:=IM) site.σ site.reference (W.realField a)) y) = coeff a • f := by
      rw [real a]
      exact funext fun y ↦ primary_strain_smul site.reference _ (src a).real_spec.1 site.σ (coeff a) _ _ _ y
    rw [actual]
    obtain ⟨jet⟩ := primary_jet_nonnegative_smul (hcoeff a) p
    refine ⟨⟨jet.window,jet.isOpen,jet.mem,jet.reg,jet.bound.trans ?_⟩⟩
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (jetCap a) (Real.rpow_nonneg site.positive.le (2:ℝ)))
      (mul_nonneg (norm_nonneg u) (norm_nonneg v))

#print axioms CriticalEmbedding.Endpoint.registered_primary_of_source_rows

end RegisteredPrimary

section UpdatedRoomColumns
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch09 Correction.IntegerCarriers
  Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets Installation.TerminalMetricBudget Installation.TerminalShapeBudget
open scoped BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1600000

private theorem funded_shape_column
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ) (G : X → Y)
    (frame : X → CriticalEmbedding.E q →L[ℝ] Y)
    (strength : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q)
    (T : X → S →L[ℝ] CriticalEmbedding.E q) (x : X)
    (read : PhysicalRowReading j μ G frame strength T x)
    (B : ℝ) (cap : ‖T x‖ ≤ B) (i : Fin q) :
    ‖normalizedNormalShapeRow μ G (physicalShapeColumns frame strength i) x‖ ≤
      ‖normalMeanStressReader j‖ * B := by
  let π : CriticalEmbedding.E q →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin q ↦ ℝ) i
  have same : normalMeanStressReader j (π.comp (T x)) =
      normalizedNormalShapeRow μ G (physicalShapeColumns frame strength i) x := by
    ext a b
    change (T x (j.symm (symmetricSquareProduct X a b))) i = _
    have col := normalizedNormalShapeRow_frame_apply μ G frame strength i x a b
    rw [read a b,col,ContinuousLinearMap.adjoint_comp]
    change μ⁻¹ * ((strength x).adjoint ((frame x).adjoint (nativeSecondFormArray G x a b))) i = _
    rw [div_eq_mul_inv,mul_comm]
  have projected : ‖π.comp (T x)‖ ≤ B := by
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (T x)).trans cap)
    intro s
    exact (PiLp.norm_apply_le (T x s) i).trans (((T x).le_opNorm s).trans
      (mul_le_mul_of_nonneg_right cap (norm_nonneg s)))
  rw [← same]
  exact ((normalMeanStressReader j).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left projected (norm_nonneg _))

/-- Use the installed room partition for every reached state. The same
row bound prices each normal column both in the geometric chart and
in the divided native comparison used to sample the mean. -/
theorem _root_.CriticalEmbedding.Endpoint.FundedUpdatedRoomRows.comparison_columns
    {idx : Type*} [Fintype idx] (ag : BufferedScalarAtlas idx n M)
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (F : M → Y) (e : {v : ℝ // 0 < v}) (μ guard B : ℝ)
    (paid : Endpoint.FundedUpdatedRoomRows ag j q F e μ guard B) (g : Reference.Draft.Metric n M) :
    ∃ (rooms : Finset M) (chart : ↥rooms → idx)
      (part : SmoothPartitionOfUnity (↥rooms) IM M (univ : Set M)),
      (∀ x : M, ∑ l, part l x = 1) ∧
      (∀ l, tsupport (part l) ⊆ (ag.chart (chart l)).source) ∧
      ∀ (blk : TransferBlock) (c : idx → X) (l : ↥rooms)
        (p : PhysicalIterationState (n:=n) (M:=M)),
      ‖p.low ag c e‖ ≤ guard → p.width*p.amplitude^blk.ε ≤ 1 →
      2*(p.width*p.amplitude^blk.ε) ≤ ag.radius →
      let i := chart l
      let ep := ag.nativeCharts c e i
      let Fbar := physicalSourceComparison ag e blk g F μ p
      let fbar := nativeReferenceMap ag c e Fbar i
      ∃ (upd : Endpoint.NormalMeanChart S q Fbar ep ((e:ℝ)*μ))
        (ef : X → CriticalEmbedding.E q →L[ℝ] Y)
        (gain : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q),
        let moved := carrierTransportedFrame (nativeReferenceMap ag c e F i) fbar ef
        upd.support = ep '' tsupport (part l) ∧ upd.stress = j ∧
        upd.frame = (fun z ↦ (moved z).comp (gain z)) ∧
        upd.row = physicalMaterialShapeRow j μ fbar moved gain ∧
        ∀ x ∈ upd.domain, ‖upd.row x‖ ≤ B ∧ ∀ t : Fin q,
          ‖normalizedNormalShapeRow ((e:ℝ)*μ) (Fbar ∘ (ep.symm : X → M))
            (physicalShapeColumns moved gain t) x‖ ≤ ‖normalMeanStressReader j‖*B ∧
          (ContDiffAt ℝ ∞ fbar x →
            ‖normalizedNormalShapeRow μ fbar (physicalShapeColumns moved gain t) x‖ ≤
              ‖normalMeanStressReader j‖*B) := by
  obtain ⟨rooms,chart,part,total,inside,buy⟩ := paid
  refine ⟨rooms,chart,part,total,inside,?_⟩
  intro blk c l p low small fit i ep Fbar fbar
  obtain ⟨old,ef,gain,supp,stress,_,_,advance⟩ := buy blk.grade c l
  obtain ⟨upd,_,body,_,same,frame,row,bound⟩ := advance p low (p.width*p.amplitude^blk.ε)
    (mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)) small fit
    (originalTransferDemand g (installedPosition F p.position ((e:ℝ)*μ)) ((e:ℝ)*μ) p.amplitude)
  refine ⟨upd,ef,gain,?_⟩
  intro moved
  have hj := same.trans stress
  refine ⟨body.trans supp,hj,frame,row,?_⟩
  intro x hx
  refine ⟨bound x hx,?_⟩
  intro t
  constructor
  · have read : PhysicalRowReading j ((e:ℝ)*μ) (Fbar ∘ (ep.symm : X → M)) moved gain upd.row x := by
      intro a b
      have shape := upd.shape x hx a b
      rw [hj,frame] at shape
      exact shape
    exact funded_shape_column _ _ _ _ _ _ _ read B (bound x hx) t
  · intro smooth
    have cap : ‖physicalMaterialShapeRow j μ fbar moved gain x‖ ≤ B := by
      rw [← show upd.row = physicalMaterialShapeRow j μ fbar moved gain from row]
      exact bound x hx
    exact funded_shape_column _ _ _ _ _ _ _ (physicalMaterialShapeRow_read j μ fbar moved gain smooth) B cap t

end UpdatedRoomColumns

section SampledPureReturn

open Module MeasureTheory Metric Filter IsManifold GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
  CriticalEmbedding.NewBatch09 CriticalEmbedding.Phase1 Correction.IntegerCarriers Endpoint.GaussianPrimary Endpoint.PrimaryGaussianTransport
open scoped BigOperators Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

/-- The extra buffer in the lowered position pays exactly for the
derivative of the registered room mask. Neither the resulting quoted
price nor its two inputs require division by the stage gain. -/
theorem _root_.CriticalEmbedding.Convergence.FixedGaussianMaterial.registered_mask_projection
    {idx : Type*} [Fintype idx] {site : MixedPhysicalSite Key idx n M}
    («D» : FixedGaussianMaterial site) (mask : X → ℝ) (smooth : ContDiff ℝ ∞ mask)
    (m steps : ℕ) (δ b : {s : ℝ // 0 < s}) (fine : (δ:ℝ) ≤ b)
    (Ω Z : Set X) (op : IsOpen Ω) (seen : Z ⊆ Ω) (inside : Ω ⊆ «D».chart.target)
    (A C L : ℝ) (amp : ForcingJet (m+1) b Ω Z mask A) :
    let S := («D».withRegisteredMask mask smooth).spatialSite
    let T := «D».spatialSite
    let G := site.reference ∘ («D».chart.symm : X → M)
    let gain := («D».width:ℝ)^2 * ((«D».width:ℝ)/b)^steps
    (∀ u v : X, ForcingJet m δ Ω Z (T.sourceProjection site.reference site.σ u v)
      (gain*(C*‖u‖*‖v‖))) →
    ForcingJet m δ Ω Z (site.σ⁻¹ • primaryLowered G T.localReal) (gain*(b:ℝ)*L) →
    ∀ u v : X,
      let row := gain⁻¹ • S.sourceProjection site.reference site.σ u v
      S.sourceProjection site.reference site.σ u v = gain • row ∧
      ForcingJet m δ Ω Z row (((2:ℝ)^m*A*C+(2:ℝ)^(m+1)*A*L)*‖u‖*‖v‖) := by
  intro S T G gain source lowered u v row
  have gainPos : 0 < gain := mul_pos (pow_pos «D».width.2 _)
    (pow_pos (div_pos «D».width.2 b.2) _)
  have place : S.localReal = fun z ↦ mask z • T.localReal z := by
    funext z
    exact («D».registered_mask_native mask smooth z).1
  have derivative : ForcingJet m b Ω Z (fderiv ℝ mask) (A/(b:ℝ)) := by
    apply ForcingJet.derivative op amp.smooth (div_nonneg amp.budget.2.1 b.2.le)
    intro k hk x hx
    apply (le_div_iff₀ b.2).mpr
    calc
      _ = (b:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) mask x‖ := by rw [pow_succ]; ring
      _ ≤ A := amp.budget.2.2 (k+1) (Nat.succ_le_succ hk) x hx
  have atScale : ForcingJet m δ Ω Z (fderiv ℝ mask) (A/(b:ℝ)) := by
    simpa only [max_eq_left ((div_le_one b.2).2 fine),one_pow,one_mul] using
      derivative.change_width (v := δ) (U' := Ω) (Z' := Z) (le_refl m) Subset.rfl Subset.rfl
  have value : ForcingJet m δ Ω Z mask A := by
    simpa only [max_eq_left ((div_le_one b.2).2 fine),one_pow,one_mul] using
      amp.change_width (v := δ) (U' := Ω) (Z' := Z) (Nat.le_succ m) Subset.rfl Subset.rfl
  have tangent (w : X) : ForcingJet m δ Ω Z
      (fun x ↦ site.σ⁻¹ * inner ℝ (fderiv ℝ G x w) (T.localReal x)) (gain*(b:ℝ)*L*‖w‖) := by
    let read : X →L[ℝ] ℝ := innerSL ℝ w
    have norm : ‖read‖ ≤ ‖w‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      (fun a ↦ norm_inner_le_norm w a)
    have paid := (ForcingJet.linear op seen read lowered).increase
      ((mul_le_mul_of_nonneg_right norm lowered.budget.2.1).trans_eq (mul_comm _ _))
    apply ForcingJet.congr op seen paid
    intro x _
    change site.σ⁻¹ * inner ℝ (fderiv ℝ G x w) (T.localReal x) =
      inner ℝ w (site.σ⁻¹ • primaryLowered G T.localReal x)
    rw [real_inner_smul_right,real_inner_comm w]
    exact congrArg (site.σ⁻¹ * ·) ((real_inner_comm _ _).trans
      ((fderiv ℝ G x).adjoint_inner_left w (T.localReal x)).symm)
  have masked := primary_projection_of_spatial_mask S T rfl site.reference site.smooth site.σ u v m δ
    Ω Z op seen inside mask place A (A/(b:ℝ)) (gain*(C*‖u‖*‖v‖)) (gain*(b:ℝ)*L)
    value atScale (source u v) tangent
  refine ⟨by simp [row,smul_smul,gainPos.ne'],?_⟩
  apply (ForcingJet.scale op seen gain⁻¹ masked).increase (le_of_eq ?_)
  rw [abs_of_pos (inv_pos.mpr gainPos)]
  field_simp [gainPos.ne',b.2.ne'] <;> ring

#print axioms CriticalEmbedding.Convergence.FixedGaussianMaterial.registered_mask_projection

/-- Recover the actual Gaussian carrying an angular atom, including its
partition amplitude. The phase may be extended further, while the profile
jets are used on the intersection selected by the charged cell. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_grid_registered_samples
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {«ι» : Type*} [Fintype «ι»] {site : MixedPhysicalSite Key «ι» n M} {owner : M → «ι»}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {H : «ι» → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (order p N : ℕ) (C : ℝ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (step w : {s : ℝ // 0 < s}) (within : Real.sqrt (site.amplitude^x) ≤ (w:ℝ))
    (bumps : E₀.PhysicalBumps R w)
    (cut : ∀ i : ↥E₀.labels, (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (positive : 0 < rate)
    (early : ∀ i : ↥E₀.labels, (R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted : ∀ i a, E₀.admitsBand R order par x site.amplitude i a)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    let magnitude := fun a:Fin U.weight.count=>Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
      Real.sqrt (jac*((R (room a).val).packet.density (pick a).1:ℝ)*
        max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    ∀ a : Fin U.weight.count,
      let K := E₀.chargedGridBody R order par (x:=x) site.positive (room a) (pick a).1 (center a)
      ∃ «D» : FixedGaussianMaterial site, «D».source = owner (room a).val ∧ «D».center = center a ∧
        «D».width = d ∧ U.weight.wavelength a = («D».width:ℝ)^2 ∧ K ⊆ «D».body ∧
        tsupport (U.weight.realField a) ∪ tsupport (U.weight.imagField a) ⊆ «D».chart.symm '' K ∧
        0 ≤ magnitude a ∧ U.weight.realField a = magnitude a • «D».onManifold «D».nativeReal ∧
        U.weight.imagField a = magnitude a • «D».onManifold «D».nativeImag ∧
        ∃ carrier : X → ℝ, ∃ raw : SampledGaussianMaterial «D».chart K
          («D».onManifold «D».nativeReal) («D».onManifold «D».nativeImag) carrier (U.weight.wavelength a) N,
          ‖raw.frequency‖ ≤ value ∧ (raw.profile:ℝ) = tariff := by
  classical
  intro d prim U layout enum room pick center jac magnitude tariff a K
  let i := room a
  let l := (pick a).1
  let z := center a
  let j := (enum a).2.2
  let pickedAtoms := atoms i (enum a).1.2
  let θ := pickedAtoms.point j
  have hz : z ∈ (E₀.equation R i).domain := by
    apply ((E₀.buffer i.val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
  let G := E₀.gaussian R order i
  let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
  let plan := Q.plan l
  have good : (d:ℝ) ∈ Ioc (0:ℝ) plan.cap :=
    ⟨d.2,((E₀.admitsBand_iff R order par band site.positive i l).mp (admitted i l)).2⟩
  have active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
  let orig := plan.selected (d:ℝ) good z active θ
  let e := site.chart (owner i.val)
  let amp := E₀.amplitude R i
  let mask := materialChartPart e amp
  have smooth : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
  have onChart (y : M) (hy : y ∈ orig.chart.source) : mask (orig.chart y) = amp y := by
    change materialChartPart e amp (e y) = amp y
    exact (materialChartPart_on_target e amp (e.map_source hy)).trans (congrArg amp (e.left_inv hy))
  let «D» := orig.withRegisteredMask mask smooth
  have registered := orig.registered_mask_fields mask smooth amp onChart
  let field := materialAmplitudePrimary (plan.family (d:ℝ) z) amp ((E₀.amplitude_data R).1 i).1
  have real : field.realPosition θ = «D».onManifold «D».nativeReal := by
    change amp • (plan.family (d:ℝ) z).realPosition θ = _
    rw [plan.family_at (d:ℝ) good z active]
    exact registered.1.symm
  have imag : field.imagPosition θ = «D».onManifold «D».nativeImag := by
    change amp • (plan.family (d:ℝ) z).imagPosition θ = _
    rw [plan.family_at (d:ℝ) good z active]
    exact registered.2.symm
  have radius : Q.radius l d = site.amplitude^par.β := ((physical_band_radius par band).2.2 _ site.positive).1
  have occupied : K = orig.body ∩ (orig.chart.symm : X → M) ⁻¹' tsupport amp := by
    change _ = primaryCutoffBody (fun y ↦ (G.menu l).cutoff (Q.radius l d • y)) z d ∩
      (e.symm : X → M) ⁻¹' tsupport amp
    rw [radius] <;> rfl
  obtain ⟨buffer,_,_,_,_,_,_,_,data,_,_,_,bound,profile,readR,readI⟩ :=
    E₀.charged_site_sampled_material_with_buffer R order p N C i l (cut i) rate value positive (early i)
      par band site.positive site.small (admitted i l) w within bumps site.smallScale z hz jac pickedAtoms j
  have read₁ : U.weight.realField a = magnitude a • «D».onManifold «D».nativeReal :=
    readR.trans (congrArg (fun V : M → Y ↦ magnitude a • V) real)
  have read₂ : U.weight.imagField a = magnitude a • «D».onManifold «D».nativeImag :=
    readI.trans (congrArg (fun V : M → Y ↦ magnitude a • V) imag)
  refine ⟨«D»,rfl,rfl,rfl,rfl,?_,?_,mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),read₁,read₂,?_⟩
  · rw [occupied]
    exact inter_subset_left
  · rw [read₁,read₂,occupied]
    exact orig.registered_mask_support mask smooth amp onChart (magnitude a)
  · refine ⟨buffer.extension.phase ∘ (e.symm : X → M),?_⟩
    rw [← real,← imag]
    exact ⟨data,bound,profile⟩

#print axioms CriticalEmbedding.Endpoint.charged_grid_registered_samples

private theorem registered_atom_amplitude
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {«ι» : Type*} [Fintype «ι»] {site : MixedPhysicalSite Key «ι» n M} {owner : M → «ι»}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {H : «ι» → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (order p J:ℕ) (C:ℝ)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (d w step:{t:ℝ//0<t}) (small:(d:ℝ)≤w) (mesh:(step:ℝ)≤d)
    (c:X) (hc:c∈(E₀.equation R i).domain) (fees:ℕ→ℝ×ℝ)
    (source:∀j≤p,WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2)
    (μcap sheetCap:ℝ≥0) (hm:(E₀.gaussian R order i).law₀.real univ≤μcap)
    (hs:((R i.val).packet.density a:ℝ)≤sheetCap)
    (atoms:OriginalAngularAtoms (E₀.gaussian R order i).law₀) (l:Fin atoms.count) :
    let jac:=((step:ℝ)/(d:ℝ))^n
    Real.sqrt (atoms.weight l)*Real.sqrt (jac*((R i.val).packet.density a:ℝ)*
      max 0 (E₀.actualStrength R order p C i a d c)) ≤
      Real.sqrt μcap*Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees) := by
  intro jac
  have mass : atoms.weight l≤μcap := (Finset.single_le_sum (s:=Finset.univ)
    (fun j _=>(atoms.positive j).le) (Finset.mem_univ l)).trans (atoms.mass.le.trans hm)
  let coef:=fun j:ℕ=>(E₀.sharedTargets R order C j).densityRead R E₀ order j C i a c
  have one : (d:ℝ)/(w:ℝ)≤1 := (div_le_one w.property).mpr small
  have point (j : Fin (p+1)) : (d:ℝ)^j.val*coef j.val≤|(fees j.val).2| := by
    have h := (source j.val (Nat.le_of_lt_succ j.isLt)).2 0 (Nat.zero_le _) c hc
    have weight : |(w:ℝ)^j.val*coef j.val|≤(fees j.val).2 := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs,smul_eq_mul,coef] using h
    calc
      _ ≤ |(d:ℝ)^j.val*coef j.val| := le_abs_self _
      _ = ((d:ℝ)/(w:ℝ))^j.val*|(w:ℝ)^j.val*coef j.val| := by
        rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos d.property,abs_of_pos w.property,div_pow]
        field_simp [pow_ne_zero j.val w.property.ne'] <;> ring
      _ ≤ |(w:ℝ)^j.val*coef j.val| :=
        mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (div_nonneg d.property.le w.property.le) one)
      _ ≤ _ := weight.trans (le_abs_self _)
  have strength : E₀.actualStrength R order p C i a d c≤physicalDensityPolynomialFee p 0 fees := by
    simpa only [ReachedGaussianPartition.actualStrength,physicalDensityPolynomialFee,coef,pow_zero,one_pow,one_mul]
      using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>point j)
  have nonneg : 0≤physicalDensityPolynomialFee p 0 fees := by
    unfold physicalDensityPolynomialFee
    exact Finset.sum_nonneg (fun _ _=>by positivity)
  have space : jac≤1 := pow_le_one₀ (div_nonneg step.property.le d.property.le) ((div_le_one d.property).mpr mesh)
  have sheet : jac*((R i.val).packet.density a:ℝ)≤sheetCap :=
    (mul_le_of_le_one_left ((R i.val).packet.density a).property space).trans hs
  exact mul_le_mul (Real.sqrt_le_sqrt mass)
    (Real.sqrt_le_sqrt (mul_le_mul sheet (max_le nonneg strength) (le_max_left _ _) sheetCap.property))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Bind the primary reconstruction to the exact atoms used by the radial
mean and receiver estimates. The occupied slots, their mass bound and both
band inequalities are fixed before the recovered projection rows are read. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_grid_primary_from_registered_rows
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {«ι» : Type*} [Fintype «ι»] {site : MixedPhysicalSite Key «ι» n M} {owner : M → «ι»}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {H : «ι» → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (order p J m : ℕ) (C : ℝ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (step w : {s : ℝ // 0 < s}) (within : Real.sqrt (site.amplitude^x) ≤ (w:ℝ))
    (bumps : E₀.PhysicalBumps R w)
    (cut : ∀ i : ↥E₀.labels, (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (positive : 0 < rate)
    (early : ∀ i : ↥E₀.labels, (R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted : ∀ i a, E₀.admitsBand R order par x site.amplitude i a)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (spacing : (step:ℝ) = Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (fees : ℕ → ℝ × ℝ) (μcap sheetCap : ℝ≥0)
    (lawBound : ∀ i : ↥E₀.labels, (E₀.gaussian R order i).law₀.real univ ≤ μcap)
    (sheetMass : ∀ (i : ↥E₀.labels) a, ((R i.val).packet.density a:ℝ) ≤ sheetCap)
    (density : ∀ (i : ↥E₀.labels) a j, j ≤ p → WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z ↦ (w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2)
    {blocks : ℕ → TransferBlock} {metric : Reference.Draft.Metric n M}
    {Fstar : M → Y} {σ : ℝ} {state : PhysicalIterationState (n:=n) (M:=M)}
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale blocks metric Fstar σ stage state)
    (same : site.amplitude = state.amplitude) (exp : (blocks stage).ε = blockExponent stage/2048)
    (fine : site.exponent = blockExponent stage+2*par.β) :
    let N := m+2
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    let magnitude := fun a:Fin U.weight.count=>Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
      Real.sqrt (jac*((R (room a).val).packet.density (pick a).1:ℝ)*
        max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let cap := Real.sqrt μcap * Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees)
    let nativeFee := (cap*(packetTransitionPrice (site.transition N) N*spatialPrimaryNativePrice N value tariff)).toNNReal
    let buffer := (⟨state.width*state.amplitude^(blocks stage).ε,
      mul_pos state.width_pos (Real.rpow_pos_of_pos state.positive _)⟩ : {s : ℝ // 0 < s})
    let occupied := fun a : Fin U.weight.count ↦ E₀.chargedGridBody R order par (x:=x) site.positive
      (room a) (pick a).1 (center a)
    ∃ src : Fin U.weight.count → FixedGaussianMaterial site,
      (∀ a, (src a).source = owner (room a).val ∧ (src a).center = center a ∧ (src a).width = d ∧
        U.weight.realField a = magnitude a • (src a).onManifold (src a).nativeReal ∧
        U.weight.imagField a = magnitude a • (src a).onManifold (src a).nativeImag) ∧
      (∀ a, 0 ≤ magnitude a ∧ magnitude a ≤ cap) ∧
      ∀ (ph : Key → M → ℝ) (wv : Key → ℝ)
        (cover : MixedPrimaryCover (site.withMaterialPhases ph wv) U),
        cover.loss = ((n:ℝ≥0)*2)*⟨par.β,par.beta_pos.le⟩ →
        ∀ steps : ℕ, nativeGridFeedbackDepth n stage+1 ≤ steps →
        ∀ (row : Fin U.weight.count → X → X → X → ℝ) (price : ℝ≥0),
        (∀ a, ∀ z ∈ occupied a, ∀ u v, (src a).spatialSite.sourceProjection site.reference site.σ u v
          =ᶠ[𝓝 z] (((d:ℝ)^2*((d:ℝ)/buffer)^steps) • row a u v)) →
        (∀ a, ∀ z ∈ occupied a, ∀ u v, ContDiffAt ℝ m (row a u v) z) →
        (∀ a, ∀ z ∈ occupied a, ∀ k ≤ m, ∀ u v,
          site.δ^k*‖iteratedFDeriv ℝ k (row a u v) z‖ ≤ (price:ℝ)*‖u‖*‖v‖) →
        let projectionFee := (cap*(gaussianProjectionFactor site.atlas site.window site.closed site.inside m*price)).toNNReal
        ∀ K fee : ℝ≥0, (cover.countRate:ℝ)*nativeFee ≤ K → (cover.countRate:ℝ)*projectionFee ≤ fee →
          ∃ paid : PrimaryFeedbackComponents (site.withMaterialPhases ph wv) m K fee, paid.selected = U := by
  classical
  intro N d prim U layout enum room pick center jac magnitude tariff cap nativeFee buffer occupied
  have samples := Endpoint.charged_grid_registered_samples R E₀ order p N C par band step w within bumps cut
    rate value positive early admitted atoms


  choose src owners centers widths waves subsetK both nonneg re im carrier raw frequencies profiles using samples
  have lower : blockExponent stage ≤ x := by
    rcases band with eq | eq <;> rw [eq] <;> linarith only [par.beta_pos]
  have narrow : (d:ℝ) ≤ 1 := (Real.sqrt_le_sqrt
    (Real.rpow_le_one site.positive.le site.small ((blockExponent_pos stage).le.trans lower))).trans_eq Real.sqrt_one
  have mesh : (step:ℝ) ≤ d := spacing.le.trans (mul_le_of_le_one_right d.property.le
    (Real.rpow_le_one site.positive.le site.small par.beta_pos.le))
  have scalar (a : Fin U.weight.count) : magnitude a ≤ cap := by
    have hc : center a ∈ (E₀.equation R (room a)).domain := by
      apply ((E₀.buffer (room a).val).2.trans inter_subset_left)
      exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
    exact registered_atom_amplitude R E₀ order p J C (room a) (pick a).1 d w step within mesh (center a) hc
      fees (density _ _) μcap sheetCap (lawBound _) (sheetMass _ _) (atoms _ _) (enum a).2.2
  refine ⟨src,fun a ↦ ⟨owners a,centers a,widths a,re a,im a⟩,fun a ↦ ⟨nonneg a,scalar a⟩,?_⟩
  intro ph wv cover loss steps depth row price identity regular bound projectionFee K fee budget errorBudget
  have width (a : Fin U.weight.count) : ((src a).width:ℝ) ≤ 1 := by rw [widths a]; exact narrow
  have bandPaid (a : Fin U.weight.count) : site.δ ≤ U.weight.wavelength a := by
    change site.amplitude^site.exponent ≤ (Real.sqrt (site.amplitude^x))^2
    rw [Real.sq_sqrt (Real.rpow_nonneg site.positive.le _),fine]
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    rcases band with eq | eq <;> rw [eq] <;> linarith only [par.beta_pos]
  have ratio (a : Fin U.weight.count) : ((src a).width:ℝ)/buffer ≤ site.amplitude^(physicalFeedbackMargin stage) := by
    rw [widths a]
    change Real.sqrt (site.amplitude^x)/(buffer:ℝ) ≤ _
    rw [same]
    exact (std.spatialPrimary_ratio exp lower).1
  refine Endpoint.registered_primary_of_source_rows par site ph wv U.weight m steps K fee rfl src cover loss
    occupied subsetK both magnitude nonneg re waves width bandPaid carrier raw buffer depth ratio row (fun _ ↦ price)
    ?_ regular bound nativeFee projectionFee ?_ ?_ budget errorBudget
  · intro a
    rw [waves a, widths a]
    exact identity a
  · intro a
    have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N
    have tr0 : 0 ≤ packetTransitionPrice (site.transition N) N := by
      have hT : 0 ≤ site.transition N := zero_le_one.trans tr.1
      unfold packetTransitionPrice
      positivity
    have fee0 : 0 ≤ tariff := (raw a).profile.2.trans_eq (profiles a)
    have prof : spatialPrimaryNativePrice N ‖(raw a).frequency‖ (raw a).profile ≤
        spatialPrimaryNativePrice N value tariff := by
      unfold spatialPrimaryNativePrice
      rw [profiles a]
      have pw := pow_le_pow_left₀ (show 0 ≤ max 1 ‖(raw a).frequency‖ by positivity)
        (max_le_max_left 1 (frequencies a)) (N+1)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left pw (by positivity)) fee0) (by norm_num)
    have nonnegative : 0 ≤ spatialPrimaryNativePrice N ‖(raw a).frequency‖ (raw a).profile := by
      unfold spatialPrimaryNativePrice
      positivity
    exact (mul_le_mul (scalar a) (mul_le_mul_of_nonneg_left prof tr0)
      (mul_nonneg tr0 nonnegative) ((nonneg a).trans (scalar a))).trans (Real.le_coe_toNNReal _)
  · intro a
    have h := (gaussianProjectionFactor_spec site.atlas site.window site.closed site.inside m).2.1
    exact (mul_le_mul_of_nonneg_right (scalar a) (mul_nonneg h price.2)).trans (Real.le_coe_toNNReal _)

#print axioms CriticalEmbedding.Endpoint.charged_grid_primary_from_registered_rows

/-- Decode the physical address of a registered lattice letter, down to the
original Haar sample. The normal row and its stress metric belong to the
owner chart recorded in the register. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_grid_ordinary_address
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {«ι» : Type*} [Fintype «ι»] {site : MixedPhysicalSite Key «ι» n M} {owner : M → «ι»}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {H : «ι» → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (order : ℕ) (step : {s : ℝ // 0 < s}) (d : ℝ)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀) :
    let layout := Σ p : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin 1 × Fin (atoms p.1 p.2).count
    ∀ a : Fin (Fintype.card layout),
      let node := (Fintype.equivFin layout).symm a
      let i := node.1.1
      let key := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm node.1.2
      let c := physicalLatticeSite (step : ℝ) key.2.val
      let P := (R i.val).packet
      let θ := (atoms i node.1.2).point node.2.2
      let t := P.key key.1 θ
      let field := P.original key.1
      let ξ := field.frequency (c,field.offset c+P.samplingRadius • t.val)
      E₀.chargedGridPhaseData R order step d atoms a = (owner i.val,c,ξ) ∧
        c ∈ P.window ∧ (R i.val).normal.metric c = met := by
  classical
  intro layout a node i key c P θ t field ξ
  have hc : c ∈ (R i.val).active := by
    apply ((E₀.buffer i.val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp key.2.property
  refine ⟨?_,(R i.val).subset hc,congrFun (R i.val).metric_eq c⟩
  change (owner i.val,c,(R i.val).ground.gate c • ξ) = (owner i.val,c,ξ)
  rw [((R i.val).ground.plateau c (subset_closure hc)).eq_of_nhds,one_smul]

#print axioms CriticalEmbedding.Endpoint.charged_grid_ordinary_address

/-- The actual ordinary double return, read in the source chart.
Only the explicit kernel remainder and the two changes of projection
need further differentiation. The same fields supply every order. -/
theorem MaterialHaarRoom.placed_double_mode_germs
    {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg] {qFrame : ℕ}
    {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (c : X) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {ε : ℝ} (pos : 0 < ε) (sel : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε)
    {floor cap : ℝ} (lower : 0 < floor) (upper : 0 ≤ cap)
    (paid : P.PolynomialGaussianBounds P.samplingRadius floor cap)
    (he : chart ∈ IsManifold.maximalAtlas IM ∞ M)
    (sF : ContMDiff IM 𝓘(ℝ,Y) ∞ F₁) (nonzero : σ₁ ≠ 0)
    {κ : Type*} [DecidableEq κ] {A₀ B₀ C₀ : QuarticWeight n M}
    {pa : WeightCarrierTable A₀} {pb : WeightCarrierTable B₀} {pc : WeightCarrierTable C₀}
    (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
    (kc : LiftedWeightCarriers pc (κ →₀ ℤ))
    (ia : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (A₀.imagField i))
    (ib : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (B₀.imagField i))
    (ic : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (C₀.imagField i))
    (sa : ∀ i, ContDiffOn ℝ ∞ (pa.phase i) (P.window ∩ chart.target))
    (sb : ∀ i, ContDiffOn ℝ ∞ (pb.phase i) (P.window ∩ chart.target))
    (sc : ∀ i, ContDiffOn ℝ ∞ (pc.phase i) (P.window ∩ chart.target))
    (source : X → ℝ) (ss : ContDiff ℝ ∞ source) (cs : HasCompactSupport source)
    (sub : tsupport source ⊆ P.window ∩ chart.target)
    (l : κ) (grade : Fin 3) (d : ℝ) (hd : 0 < d) (φ : κ → X → ℝ) (wave : κ → ℝ)
    (regφ : ContDiffOn ℝ ∞ (φ l) (P.window ∩ chart.target))
    {Z : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ} :
    let Ω := P.window ∩ chart.target
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let label := Finsupp.single l (2 : ℤ)
    let rows := quarticFoldedSourceRows N₁.stress ka kb kc chart chart label grade source
    let carrier := materialIntegerPhase label φ wave
    let G := F₁ ∘ (chart.symm : X → M)
    let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)
    Module.finrank ℝ sym.ker = 2 →
    (∀ z ∈ Ω, N₁.metric z = N₁.metric c) →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    ∃ (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
      (χ : X → ℝ) (U V : M → Y),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ ↦ 1) ∧
      ∃ sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U, ContMDiff IM 𝓘(ℝ,Y) ∞ V ∧
      tsupport U ⊆ chart.symm '' tsupport χ ∧ tsupport V ⊆ chart.symm '' tsupport χ ∧
      let mode : QuarticModeField n M := ⟨U,V,sU⟩
      let row := fun u w x ↦
        let v := N₁.stress.symm (symmetricSquareProduct X u w)
        (rows.1 x v : ℂ)+Complex.I*(rows.2 x v : ℂ)
      let defect := fun (u w x : X) ↦
          let y := d⁻¹ • (x-c)
          let v := N₁.stress.symm (symmetricSquareProduct X u w)
          let proj := fun z ↦ metricKernelProjection (N₁.metric z) (N₁.row z)
          let k := proj x v
          let q : (N₁.row c).ker := ⟨proj c k,metricKernelProjection_mem (N₁.metric c)
            (N₁.positive c (P.inDomain hc)) (N₁.row c) (N₁.onto c (P.inDomain hc)) k⟩
          let R₀ := metricRowRightInverse (N₁.metric c) (N₁.row c)
          let drift := (proj x-proj c) (R₀ ((N₁.row x-N₁.row c) k))
          let row := fun v : Vg ↦ (rows.1 x v : ℂ)+Complex.I*(rows.2 x v : ℂ)
          let cov := ordinaryReturnCovectors c d β carrier A B a b
          let hom := fun v : Vg ↦ (homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).1) x v : ℂ) +
            Complex.I*(homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).2) x v : ℂ)
          (2*carrier x*P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ +
            carrier x*row drift - 2*hom drift).re
      ∀ (u w z center : X), z ∈ Ω → wave l = d^2 → (φ l =ᶠ[𝓝 z] fun x ↦ ξ (x-center)) →
        ∀ (k : ℕ) (δ fee : ℝ), Nonempty (QuarticComponentJet (defect u w) z k δ fee) →
          Nonempty (QuarticModeGerm mode F₁ chart u w z k σ₁ δ (d^2) fee carrier (row u w)) := by
  intro Ω field addr ξ β sym label rows carrier G str rank metric geo
  obtain ⟨A,B,a,b,χ,U,V,sχ,cχ,kχ,buffer,sU,sV,kU,kV,read⟩ :=
    P.exists_placed_quartic_double_residual j std c hc t pos sel lower upper paid he sF nonzero
      ka kb kc ia ib ic sa sb sc source ss cs sub l grade d hd φ wave regφ rank metric geo
  refine ⟨A,B,a,b,χ,U,V,sχ,cχ,kχ,buffer,sU,sV,kU,kV,?_⟩
  intro mode row defect u w z center hz hWave phase k δ fee jet
  obtain ⟨J⟩ := jet
  have unit (x : X) : carrier x ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [show ‖carrier x‖ = 1 from materialIntegerPhase_unit _ _ _ _]; norm_num)
  let actual := fun x ↦ quarticPacketComponent chart u w (linearStrain (I:=IM) σ₁ F₁ U) x -
    (carrier x * row u w x).re
  have same : actual =ᶠ[𝓝 z] defect u w := by
    obtain ⟨O,subO,openO,memO⟩ := mem_nhds_iff.mp (show {x | φ l x = ξ (x-center)} ∈ 𝓝 z from phase)
    have op : IsOpen Ω := P.openWindow.inter chart.open_target
    filter_upwards [op.mem_nhds hz,openO.mem_nhds memO] with x hx hO
    have affine : φ l =ᶠ[𝓝 x] fun v ↦ ξ (v-center) :=
      Filter.eventually_of_mem (openO.mem_nhds hO) fun _ h ↦ subO h
    let y := d⁻¹ • (x-c)
    have atX : c+d • y = x := by
      dsimp only [y]
      rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
      abel
    have result := read y u w center
    dsimp only at result
    rw [atX] at result
    have realPart {r s : ℝ} {u v : ℂ}
        (h : (r:ℂ) + Complex.I * (s:ℂ) - u = v) : r - u.re = v.re := by
      rw [← h]
      simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
        Complex.I_im,Complex.ofReal_im,zero_mul,one_mul,sub_zero,add_zero]
    exact realPart (result hx hWave affine)
  apply Endpoint.registered_harmonic_germ mode F₁ sF chart u w z k σ₁ δ (d^2) fee
    nonzero (pow_ne_zero _ hd.ne') carrier (row u w) unit
  change QuarticComponentJet actual z k δ fee
  refine ⟨J.window,J.isOpen,J.mem,?_,?_⟩
  · exact ((J.reg.contDiffAt (J.isOpen.mem_nhds J.mem)).congr_of_eventuallyEq same).contDiffWithinAt
  · rw [iteratedFDerivWithin_of_isOpen k J.isOpen J.mem,(same.iteratedFDeriv ℝ k).eq_of_nhds,
      ← iteratedFDerivWithin_of_isOpen k J.isOpen J.mem]
    exact J.bound

/-- The positive doubled letter of the selected first weight is sent through the
ordinary inverse on its own room. The projected inhomogeneous source and both
remainder operators use the same four Schwartz fields at the sampled wavelength. -/
theorem _root_.CriticalEmbedding.Endpoint.sampled_primary_double_ordinary_return
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F «ι» : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype «ι»]
    {site : MixedPhysicalSite Key «ι» n M} {owner : M → «ι»} {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {met : S ≃L[ℝ] StrongDual ℝ S} {H : «ι» → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (order p : ℕ) (C : ℝ) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (step : {s : ℝ // 0 < s})
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (other : Key → M → ℝ) (later : Key → ℝ) («D» : MixedIntegerWord Key «ι» S F n q)
    (mask : X → ℝ) (reg : ContDiff ℝ ∞ mask) (compact : HasCompactSupport mask) :
    let d := Real.sqrt (site.amplitude^x)
    let prim := fun i ↦ E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight Key n M := ⟨originalSiteLatticeWeight atoms prim (fun _ ↦ d^2),sampledPrimaryLabel⟩
    let layout := Σ p : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin 1 × Fin (atoms p.1 p.2).count
    ∀ (src : Fin U.weight.count → FixedGaussianMaterial site),
      let L := site.withMaterialPhases (chargedPhaseRegister src other) (chargedWaveRegister U.weight.count d later)
      ∀ (cover : MixedPrimaryCover L U),
        E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms)
          (E₀.chargedGridRoom R order step atoms) →
    ∀ (slot : Fin U.weight.count), «D».label = Finsupp.single (.inl slot.val : Key) (2:ℤ) →
      «D».source = cover.source slot →
    let node := (Fintype.equivFin layout).symm slot
    let i := node.1.1
    let key := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm node.1.2
    let j := key.1
    let c := physicalLatticeSite (step : ℝ) key.2.val
    let N := (R i.val).normal
    let P := (R i.val).packet
    let t := P.key j ((atoms i node.1.2).point node.2.2)
    let e := site.chart (owner i.val)
    let W := «D».withFoldedSource tensor L U U U 0 mask
    let ξ := (src slot).frequency
    let symbol := mixedStressPencil tensor (N.row c) ξ
    P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis →
    ∀ {ε floor cap : ℝ}, 0 < ε → Endpoint.SpectralSeparated (P.fieldRatio j c t) ε →
    0 < floor → 0 ≤ cap → P.PolynomialGaussianBounds P.samplingRadius floor cap →
    tsupport mask ⊆ P.window ∩ e.target →
    finrank ℝ (mixedStressPencil N.stress (N.row c) ((P.original j).frequency
       (c,(P.original j).offset c+P.samplingRadius • t.val))).ker = 2 →
    fderiv ℝ (L.phase «D».source (.inl slot.val)) c = ξ ∧
    L.wavelength «D».source (.inl slot.val) = d^2 ∧
    ∃ A B : SchwartzMap X ℂ, ∃ a b : SchwartzMap X (StrongDual ℝ X), ∀ v : (N.row c).ker,
      let pos := P.ordinaryOffsetSymbols j c t v 1
      let neg := P.ordinaryOffsetSymbols j c t v (-1)
      let remP := ordinaryOffsetRemainder d 2 c pos.1 pos.2.1 pos.2.2 A
      let remN := ordinaryOffsetRemainder d 2 c neg.1 neg.2.1 neg.2.2 B
      let complement := fun y ↦ Complex.I*(2:ℂ)*((symbol (a y) v:ℂ)+Complex.I*(symbol (b y) v:ℂ))
      let rhs := fun y ↦
        let x := c+d • y
        let pulled := metricKernelProjection met (N.row x) v.val
        ((W.forcing.1 x pulled : ℂ)+Complex.I*(W.forcing.2 x pulled : ℂ))/2
      (∀ y, P.ordinaryKernelAction j c t 2 A B y v+complement y = rhs y ∧
        ordinaryOffsetOperator d 2 c pos.1 pos.2.1 pos.2.2 A y+
          ordinaryOffsetOperator d 2 c neg.1 neg.2.1 neg.2.2 B y+complement y = rhs y+(remP y+remN y)) ∧
      ∀ (J : ℕ) (buf K₀ : ℝ), d ≤ buf → buf ≤ 1 → 0 ≤ K₀ →
        ContDiff ℝ ∞ pos.1 → (∀ i, ContDiff ℝ ∞ (pos.2.1 i)) → ContDiff ℝ ∞ pos.2.2 →
        ContDiff ℝ ∞ neg.1 → (∀ i, ContDiff ℝ ∞ (neg.2.1 i)) → ContDiff ℝ ∞ neg.2.2 →
        OrdinaryOffsetCoefficientPrice buf J K₀ pos.1 pos.2.1 pos.2.2 →
        OrdinaryOffsetCoefficientPrice buf J K₀ neg.1 neg.2.1 neg.2.2 →
        ∀ k ≤ J, ∀ l ≤ J, ∀ y : X,
          (1+‖y‖)^k*(‖iteratedFDeriv ℝ l remP y‖+‖iteratedFDeriv ℝ l remN y‖) ≤
            (d/buf)*((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*(2:ℝ)^l*K₀*
              (ordinarySchwartzRectangle n J A+ordinarySchwartzRectangle n J B) := by
  classical
  intro d prim U layout src L cover receipt slot label actual node i key j c N P t e W ξ symbol
  intro basis ε floor cap εpos separated lower upper paid supported dim
  let lifts := U.carriers (L.phase (owner i.val)) (L.wavelength (owner i.val))
  let tab := WeightCarrierTable.integer U.weight U.label (L.phase (owner i.val)) (L.wavelength (owner i.val))
  have atlas : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i.val)) (site.center _) site.scale
  have regular (a : Fin U.weight.count) : ContDiffOn ℝ ∞ (tab.phase a) (P.window ∩ e.target) := by
    let angle := L.phase (owner i.val) (.inl a.val)
    let wave := L.wavelength (owner i.val) (.inl a.val)
    have smooth : ContDiffOn ℝ ∞ angle (P.window ∩ e.target) := by
      intro z hz
      change ContDiffWithinAt ℝ ∞ (chargedPhaseRegister src other (.inl a.val) ∘ (e.symm : X → M)) _ z
      simp only [chargedPhaseRegister,dif_pos a.isLt]
      exact ((((src a).extension.smooth _).comp z (contMDiffAt_symm_of_mem_maximalAtlas atlas hz.2)).contDiffAt).contDiffWithinAt
    have one : tab.phase a = fun z ↦ Complex.exp (Complex.I*((angle z/wave:ℝ):ℂ)) := by
      funext z
      change materialIntegerPhase (Finsupp.single (.inl a.val : Key) 1) _ _ z = _
      simp [materialIntegerPhase,angle,wave]
    rw [one]
    exact (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (smooth.div_const wave))).cexp
  have imag (l : Fin U.weight.count) : ContMDiff IM 𝓘(ℝ,Y) ∞ (U.weight.imagField l) := by
    let k := (Fintype.equivFin layout).symm l
    exact ((atoms k.1.1 k.1.2).positions (prim k.1.1 k.1.2)).imagSmooth k.2.2
  have hd : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)
  have address := Endpoint.charged_grid_ordinary_address R E₀ order step d atoms slot
  have member : c ∈ P.window := address.2.1
  have ownerEq : «D».source = owner i.val :=
    actual.trans (((receipt.1 slot).1).trans (congrArg Prod.fst address.1))
  have sameFreq : ξ = (P.original j).frequency (c,(P.original j).offset c+P.samplingRadius • t.val) :=
    ((receipt.1 slot).2.2.2.1).trans (congrArg (fun p ↦ p.2.2) address.1)
  have stressEq : N.stress = tensor := (R i.val).tensor_eq
  have metEq : N.metric = fun _ ↦ met := (R i.val).metric_eq
  have live : c ∈ (src slot).body := by
    rw [(receipt.2 slot).2.1]
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp key.2.property
  let mat := src slot
  have hc : c ∈ mat.chart.target := mat.target live
  have inside : mat.chart (mat.chart.symm c) ∈ mat.body := by
    rw [mat.chart.right_inv hc]
    exact live
  have angular := (mat.extension.observed_germ mat.chart hc (mat.chart.map_target hc) inside).symm
  change mat.extension.phase ∘ (mat.chart.symm : X → M) =ᶠ[𝓝 c]
      fun z ↦ ξ (mat.chart (mat.chart.symm z)-mat.center) at angular
  have affine : (fun z ↦ ξ (mat.chart (mat.chart.symm z)-mat.center)) =ᶠ[𝓝 c]
      fun z : X ↦ ξ z - ξ mat.center := by
    filter_upwards [mat.chart.open_target.mem_nhds hc] with z hz
    rw [mat.chart.right_inv hz,map_sub]
  have source : «D».source = mat.source := actual.trans (receipt.1 slot).2.1.symm
  have grad : fderiv ℝ (L.phase «D».source (.inl slot.val)) c = ξ := by
    rw [source]
    change fderiv ℝ (chargedPhaseRegister src other (.inl slot.val) ∘ (mat.chart.symm : X → M)) c = ξ
    simp only [chargedPhaseRegister,dif_pos slot.isLt]
    exact (angular.trans affine).fderiv_eq.trans ((ξ.hasFDerivAt.sub_const (ξ mat.center)).fderiv)
  refine ⟨grad,by simp [L,MixedPhysicalSite.withMaterialPhases,chargedWaveRegister,slot.isLt],?_⟩
  have sameRows : W.forcing = quarticFoldedSourceRows N.stress lifts lifts lifts e e
      (Finsupp.single (.inl slot.val : Key) 2) 0 mask := by
    dsimp only [W,MixedIntegerWord.withFoldedSource]
    rw [ownerEq,label,stressEq] <;> rfl
  obtain ⟨A,B,a,b,solve⟩ := P.pure_quartic_complete_rows j c member t εpos separated lower upper paid
    atlas lifts lifts lifts imag imag imag
    regular regular regular mask reg compact supported (.inl slot.val : Key) 2 (by decide) 0 d hd dim
  refine ⟨A,B,a,b,?_⟩
  intro v pos neg remP remN complement rhs
  constructor
  · intro y
    have center := P.ordinaryKernelAction_first basis j c member t 2 A B y v
    have result : P.ordinaryKernelAction j c t 2 A B y v+complement y = rhs y := by
      dsimp only [complement,rhs,symbol]
      rw [sameRows,sameFreq,← stressEq]
      simpa [metEq] using solve y v
    refine ⟨result,?_⟩
    rw [ordinaryOffsetOperator_eq d 2 hd.ne' c pos.1 pos.2.1 pos.2.2 A y,
      ordinaryOffsetOperator_eq d 2 hd.ne' c neg.1 neg.2.1 neg.2.2 B y]
    have zp : pos.1 c = 0 := center.2.1
    have zn : neg.1 c = 0 := center.2.2
    simp only [zp,zn,mul_zero,zero_mul,zero_add]
    rw [center.1] at result
    dsimp only [remP,remN]
    linear_combination result
  · intro J buf K₀ fit small nonneg p₀ pi p₂ n₀ ni n₂ bookP bookN k hk l hl y
    have plus := ordinaryOffsetRemainder_rectangle c d buf 2 hd fit small J K₀ nonneg
      pos.1 pos.2.1 pos.2.2 p₀ pi p₂ bookP A hk hl y
    have minus := ordinaryOffsetRemainder_rectangle c d buf 2 hd fit small J K₀ nonneg
      neg.1 neg.2.1 neg.2.2 n₀ ni n₂ bookN B hk hl y
    simpa only [mul_add] using add_le_add plus minus

#print axioms CriticalEmbedding.Endpoint.sampled_primary_double_ordinary_return

/-- At a common material point the transported projected test belongs to the
owner's stressed kernel. Its difference from the owner projection is the raw
right inverse applied to the variation of the frozen-center row. -/
private theorem projection_difference_of_kernel_transport
    {S Q : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
    (h h₁ : S ≃L[ℝ] StrongDual ℝ S) (B B₀ B₁ : S →L[ℝ] Q) (T : S →L[ℝ] S)
    (positive : ∀ v : S, v ≠ 0 → 0 < h v v) (onto : Function.Surjective B)
    (transport : ∀ v ∈ B.ker, T v ∈ B₁.ker) (q : B₀.ker) :
    let P := metricKernelProjection h B
    let P₁ := metricKernelProjection h₁ B₁
    let inv := metricRowRightInverse h B
    T (P q.val) - P₁ (T q.val) = -P₁ (T (inv ((B-B₀) q.val))) ∧
      ‖T (P q.val) - P₁ (T q.val)‖ ≤
        ‖P₁‖*‖T‖*‖inv‖*‖B-B₀‖*‖q.val‖ := by
  intro P P₁ inv
  have belongs := transport (P q.val) (metricKernelProjection_mem h positive B onto q.val)
  have fixed : P₁ (T (P q.val)) = T (P q.val) := metricKernelProjection_of_mem h₁ B₁ _ belongs
  have delta : (B-B₀) q.val = B q.val := by
    rw [ContinuousLinearMap.sub_apply,show B₀ q.val = 0 from q.property,sub_zero]
  have back : P q.val = q.val-inv (B q.val) := rfl
  have exactError : T (P q.val)-P₁ (T q.val) = -P₁ (T (inv ((B-B₀) q.val))) := by
    calc
      _ = P₁ (T (P q.val))-P₁ (T q.val) := by rw [fixed]
      _ = _ := by rw [back,map_sub,map_sub,delta]; abel
  refine ⟨exactError,?_⟩
  rw [exactError,norm_neg]
  calc
    _ ≤ ‖P₁‖*‖T (inv ((B-B₀) q.val))‖ := P₁.le_opNorm _
    _ ≤ ‖P₁‖*(‖T‖*(‖inv‖*(‖B-B₀‖*‖q.val‖))) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((inv.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((B-B₀).le_opNorm _) (norm_nonneg _))) (norm_nonneg _))
    _ = _ := by ring

private theorem normal_room_projection_germ
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {map₀ : M → Y} (reg : ContMDiff IM 𝓘(ℝ,Y) ∞ map₀) {σ : ℝ}
    {ob own : OpenPartialHomeomorph M X} (hob : ob ∈ maximalAtlas IM ∞ M) (hown : own ∈ maximalAtlas IM ∞ M)
    (B : NormalMeanChart S q map₀ ob σ) (C : NormalMeanChart S q map₀ own σ)
    (h : X → S ≃L[ℝ] StrongDual ℝ S) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ z ∈ B.domain, ∀ a : S, a ≠ 0 → 0 < h z a a)
    (dim : finrank ℝ Y = finrank ℝ X + finrank ℝ (CriticalEmbedding.E q))
    (imm : ∀ x ∈ B.domain, Function.Injective (fderiv ℝ (map₀ ∘ (ob.symm : X → M)) x)) :
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let T := fun x ↦ meanObserverStressMap B.stress C.stress (fderiv ℝ back x)
    let P := fun x ↦ metricKernelProjection (h x) (B.row x)
    let P₁ := fun x ↦ metricKernelProjection met (C.row (back x))
    let inv := fun x ↦ metricRowRightInverse (h x) (B.row x)
    ∀ z ∈ B.domain, ob.symm z ∈ own.source → back z ∈ C.domain → ∀ c (v : (B.row c).ker),
      let error := fun x ↦ T x (P x v.val)-P₁ x (T x v.val)
      (error =ᶠ[𝓝 z] fun x ↦ -P₁ x (T x (inv x ((B.row x-B.row c) v.val)))) ∧
        ‖error z‖ ≤ ‖P₁ z‖*‖T z‖*‖inv z‖*‖B.row z-B.row c‖*‖v.val‖ := by
  intro back T P P₁ inv z hz overlap reached c v error
  have localError (y : X) (hy : y ∈ B.domain) (ho : ob.symm y ∈ own.source) (hc : back y ∈ C.domain) :=
    projection_difference_of_kernel_transport (h y) met (B.row y) (B.row c) (C.row (back y)) (T y)
      (positive y hy) (B.onto y hy)
      (fun u hu ↦ ((material_normal_row_kernel_at_common_point map₀ reg σ ob own hob hown
        B C y hy ho hc dim (imm y hy)).2.2 u).mp hu) v
  have window : ob.target ∩ (ob.symm : X → M) ⁻¹' own.source ∈ 𝓝 z :=
    (ob.isOpen_inter_preimage_symm own.open_source).mem_nhds ⟨B.inside hz,overlap⟩
  have smoothBack := maximalTransition_contDiffOn hown hob
  have inRoom : back ⁻¹' C.domain ∈ 𝓝 z :=
    (smoothBack.continuousOn.continuousAt window).preimage_mem_nhds (C.openDomain.mem_nhds reached)
  refine ⟨?_,(localError z hz overlap reached).2⟩
  filter_upwards [B.openDomain.mem_nhds hz,window,inRoom] with y hy ho hc
  exact (localError y hy ho.2 hc).1

/-- The ordinary test at a charged room and the selected raw word may use
different charts, frames and stress metrics. Their exact discrepancy on a
common observation neighborhood only sees the raw row's spatial variation.
All geometry on the observing side comes from the same raw word. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_room_raw_projection_germ
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F «ι» J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype «ι»] [Fintype J] [DecidableEq J]
    {site : MixedPhysicalSite Key «ι» n M} {owner : M → «ι»} {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {met : S ≃L[ℝ] StrongDual ℝ S} {H : «ι» → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)} {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)}
    {r : ℝ} (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    («D» : MixedIntegerWord Key «ι» S F n q) (N : ℕ) (P₀ P₁ R₀ V₀ R_B F₀ E₀' cG G₀ : ℝ)
    (raw : «D».Raw tensor β basis (site.chart «D».source) site.G site.slope site.amplitude P₀ P₁ R₀ V₀ R_B F₀ E₀' cG G₀ N)
    (dim : finrank ℝ Y = finrank ℝ X + finrank ℝ (CriticalEmbedding.E q)) :
    let ob := site.chart «D».source
    let own := site.chart (owner i.val)
    let C := E₀.collarEquation R i
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let transport := fun x ↦ meanObserverStressMap tensor tensor (fderiv ℝ back x)
    let rawProj := fun x ↦ metricKernelProjection («D».H x) («D».B x)
    let ownProj := fun x ↦ metricKernelProjection met ((R i.val).normal.row (back x))
    let inv := fun x ↦ metricRowRightInverse («D».H x) («D».B x)
    ∀ z ∈ «D».domain, ob.symm z ∈ own.source → back z ∈ C.domain → ∀ v : («D».B «D».center).ker,
      let error := fun x ↦ transport x (rawProj x v.val)-ownProj x (transport x v.val)
      (error =ᶠ[𝓝 z] fun x ↦ -ownProj x (transport x (inv x ((«D».B x-«D».B «D».center) v.val)))) ∧
        ‖error z‖ ≤ ‖ownProj z‖*‖transport z‖*‖inv z‖*‖«D».B z-«D».B «D».center‖*‖v.val‖ := by
  intro ob own C back transport rawProj ownProj inv z hz overlap reached v error
  have hob : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) (site.center _) site.scale
  have hown : own ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) (site.center _) site.scale
  have reg : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun v : Y ↦ (site.scale:ℝ)⁻¹ • v) from
      contDiff_id.const_smul _).contMDiff.comp site.smooth
  have physical := (reg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hob)).contDiffOn
  have rows : ContDiffOn ℝ ∞ «D».B «D».domain := by
    apply (physicalMaterialShapeRow_smooth tensor site.slope (site.G ∘ (ob.symm : X → M))
      «D».frame «D».strength raw.rowSmooth).congr
    intro y hy
    exact PhysicalRowReading.eq_material (j:=tensor) (μ:=site.slope) (G:=site.G ∘ (ob.symm : X → M))
      (frame:=«D».frame) (strength:=«D».strength) (B:=«D».B) (raw.shape y hy)
      (physical.contDiffAt (ob.open_target.mem_nhds (raw.inChart hy)))
  let actual : NormalMeanChart S q site.G ob site.slope :=
    { domain := «D».domain, openDomain := raw.openDomain, inside := raw.inChart,
      support := ∅, compact := isCompact_empty, buffered := empty_subset _,
      stress := tensor, metric := fun _ ↦ (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv,
      row := «D».B, frame := fun x ↦ («D».frame x).comp («D».strength x), forcing := 0,
      metricSmooth := contDiffOn_const, rowSmooth := rows, frameSmooth := raw.frameSmooth.clm_comp raw.strengthSmooth,
      forcingSmooth := contDiffOn_const, positive := fun _ _ _ hn ↦ real_inner_self_pos.mpr hn,
      onto := raw.surj, vanishes := fun _ _ _ ↦ rfl, normal := raw.normal, shape := raw.shape }
  have sameStress : C.stress = tensor := (R i.val).tensor_eq
  have localError := normal_room_projection_germ reg hob hown actual C «D».H met raw.positive dim
    raw.immersion z hz overlap reached «D».center v
  simpa only [actual,sameStress] using localError

#print axioms CriticalEmbedding.Endpoint.charged_room_raw_projection_germ

/-- The physical column budget counts every row derivative on the same
segment. Converting the coordinate readings to the material operator uses
only the stress identification and the Euclidean coordinate equivalence. -/
private theorem physical_row_variation_from_columns
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ) (G : X → Y)
    (frame : X → CriticalEmbedding.E q →L[ℝ] Y) (strength : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q)
    {Ω Z : Set X} (op : IsOpen Ω) {ell Δ cG G₀ R₀ R_B F₀ E₁ : ℝ} {N : ℕ}
    (geo : PhysicalSourceRowGeometry tensor μ G frame strength Ω Z ell Δ N cG G₀ R₀ R_B F₀ E₁)
    (positive : 0 < ell) (first : 1 ≤ N) {K : Set X} (convex : Convex ℝ K)
    (interior : K ⊆ Ω) (priced : K ⊆ Z) {c z : X} (hc : c ∈ K) (hz : z ∈ K) :
    let row := physicalMaterialShapeRow tensor μ G frame strength
    let coord := (EuclideanSpace.equiv (Fin q) ℝ).symm.toContinuousLinearMap
    ‖row z-row c‖ ≤ ‖coord‖*‖integerFeedbackStressRead tensor‖*(R₀*Δ/ell)*‖z-c‖ := by
  intro row coord
  let read := integerFeedbackStressRead tensor
  let col := fun k : Fin q ↦ normalizedNormalShapeRow μ G (physicalShapeColumns frame strength k)
  have total (y : X) (hy : y ∈ K) :
      (∑ k : Fin q, ell*‖fderiv ℝ (col k) y‖) ≤ R₀*Δ := by
    simpa only [col,pow_one,norm_iteratedFDeriv_one] using geo.rows 1 le_rfl first y (priced hy)
  have nn : 0 ≤ R₀*Δ :=
    (Finset.sum_nonneg (fun k _ ↦ mul_nonneg positive.le (norm_nonneg (fderiv ℝ (col k) z)))).trans (total z hz)
  have rateNN : 0 ≤ R₀*Δ/ell := div_nonneg nn positive.le
  have varies (k : Fin q) : ‖col k z-col k c‖ ≤ (R₀*Δ/ell)*‖z-c‖ := by
    apply convex.norm_image_sub_le_of_norm_fderiv_le _ _ hc hz
    · intro y hy
      exact ((geo.components k).contDiffAt (op.mem_nhds (interior hy))).differentiableAt (by simp)
    · intro y hy
      apply (le_div_iff₀ positive).2
      rw [mul_comm]
      exact (Finset.single_le_sum (fun k _ ↦ mul_nonneg positive.le (norm_nonneg (fderiv ℝ (col k) y)))
        (Finset.mem_univ k)).trans (total y hy)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let tab := fun x : X ↦ fun k : Fin q ↦ read (col k x) v
  have coords : ‖tab z-tab c‖ ≤ ‖read‖*((R₀*Δ/ell)*‖z-c‖)*‖v‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro k
    change ‖read (col k z) v-read (col k c) v‖ ≤ _
    rw [←ContinuousLinearMap.sub_apply,←map_sub]
    exact ((read (col k z-col k c)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((read.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (varies k) (norm_nonneg _))) (norm_nonneg _))
  change ‖coord (tab z)-coord (tab c)‖ ≤ _
  rw [←map_sub]
  calc
    _ ≤ ‖coord‖*‖tab z-tab c‖ := coord.le_opNorm _
    _ ≤ ‖coord‖*(‖read‖*((R₀*Δ/ell)*‖z-c‖)*‖v‖) := mul_le_mul_of_nonneg_left coords (norm_nonneg _)
    _ = _ := by dsimp only [read]; ring

/-- Before selecting any determinant or solving a word, the actual divided
normal geometry of the observing cell already transports the same tests to a
charged owner. The price of the discrepancy keeps the row difference explicit. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_room_carrier_projection_germ
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {«ι» : Type*} [Fintype «ι»] {site : MixedPhysicalSite Key «ι» n M} {owner : M → «ι»}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {H : «ι» → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)} {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)}
    {r : ℝ} (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels) (o : «ι»)
    (frame : X → CriticalEmbedding.E q →L[ℝ] Y) (strength : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q)
    {Ω Z : Set X} (openΩ : IsOpen Ω) (inside : Ω ⊆ (site.chart o).target)
    {ell Δ cG G₀ R₀ R_B F₀ E₁ : ℝ} {N : ℕ}
    (geo : PhysicalSourceRowGeometry tensor site.slope (site.G ∘ ((site.chart o).symm : X → M)) frame strength
      Ω Z ell Δ N cG G₀ R₀ R_B F₀ E₁)
    (dim : finrank ℝ Y = finrank ℝ X + finrank ℝ (CriticalEmbedding.E q)) :
    let ob := site.chart o
    let own := site.chart (owner i.val)
    let C := E₀.collarEquation R i
    let row := physicalMaterialShapeRow tensor site.slope (site.G ∘ (ob.symm : X → M)) frame strength
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let transport := fun x ↦ meanObserverStressMap tensor tensor (fderiv ℝ back x)
    let proj := fun x ↦ metricKernelProjection met (row x)
    let ownProj := fun x ↦ metricKernelProjection met ((R i.val).normal.row (back x))
    let inv := fun x ↦ metricRowRightInverse met (row x)
    ∀ z ∈ Ω, ob.symm z ∈ own.source → back z ∈ C.domain → ∀ c (v : (row c).ker),
      let error := fun x ↦ transport x (proj x v.val)-ownProj x (transport x v.val)
      (error =ᶠ[𝓝 z] fun x ↦ -ownProj x (transport x (inv x ((row x-row c) v.val)))) ∧
        ‖error z‖ ≤ ‖ownProj z‖*‖transport z‖*‖inv z‖*‖row z-row c‖*‖v.val‖ ∧
        ∀ (hell : 0 < ell) (first : 1 ≤ N) (K : Set X), Convex ℝ K → K ⊆ Ω → K ⊆ Z → c ∈ K → z ∈ K →
          ‖error z‖ ≤ ‖ownProj z‖*‖transport z‖*‖inv z‖*
            (‖(EuclideanSpace.equiv (Fin q) ℝ).symm.toContinuousLinearMap‖*
              ‖integerFeedbackStressRead tensor‖*(R₀*Δ/ell)*‖z-c‖)*‖v.val‖ := by
  intro ob own C row back transport proj ownProj inv z hz overlap reached c v error
  have hob : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) (site.center _) site.scale
  have hown : own ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) (site.center _) site.scale
  have reg : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun a : Y ↦ (site.scale:ℝ)⁻¹ • a) from
      contDiff_id.const_smul _).contMDiff.comp site.smooth
  let actual : NormalMeanChart S q site.G ob site.slope :=
    { domain := Ω, openDomain := openΩ, inside := inside, support := ∅, compact := isCompact_empty,
      buffered := empty_subset _, stress := tensor, metric := fun _ ↦ met, row := row,
      frame := fun x ↦ (frame x).comp (strength x), forcing := 0, metricSmooth := contDiffOn_const,
      rowSmooth := geo.rowSmooth, frameSmooth := geo.frameSmooth.clm_comp geo.strengthSmooth, forcingSmooth := contDiffOn_const,
      positive := fun _ _ a ha ↦ by simpa only [(R i.val).metric_eq] using (R i.val).normal.positive _ (R i.val).inside a ha,
      onto := geo.onto, vanishes := fun _ _ _ ↦ rfl, normal := geo.normal, shape := geo.reading }
  have sameStress : C.stress = tensor := (R i.val).tensor_eq
  have result := normal_room_projection_germ reg hob hown actual C (fun _ ↦ met) met actual.positive dim
    geo.immersion z hz overlap reached c v
  refine ⟨by simpa only [actual,sameStress] using result.1,?_,?_⟩
  · simpa only [actual,sameStress] using result.2
  · intro hell first K convex interior priced hc hzK
    have drift := physical_row_variation_from_columns tensor site.slope (site.G ∘ (ob.symm : X → M))
      frame strength openΩ geo hell first convex interior priced hc hzK
    have original : ‖error z‖ ≤ ‖ownProj z‖*‖transport z‖*‖inv z‖*‖row z-row c‖*‖v.val‖ := by
      simpa only [actual,sameStress] using result.2
    exact original.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left drift (by positivity)) (norm_nonneg _))

#print axioms CriticalEmbedding.Endpoint.charged_room_carrier_projection_germ

/-- Pull both stress duals of the complete selected source to the solving
chart. The mask is the same function of the material point in both charts. -/
theorem _root_.CriticalEmbedding.Endpoint.folded_rows_in_owner_chart
    {S F «ι» : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype «ι»]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (site : MixedPhysicalSite Key «ι» n M)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : MixedPhysicalWeight Key n M)
    (k : Fin 3) (mask : M → ℝ) («D» : MixedIntegerWord Key «ι» S F n q)
    (inside : «D».domain ⊆ (site.chart «D».source).target) (owner : «ι») :
    let L := site.withMaterialPhases phase wave
    let ob := site.chart «D».source
    let own := site.chart owner
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let W := «D».withFoldedSource tensor L U V Z k (mask ∘ (ob.symm : X → M))
    let DW := ({«D» with source := owner} : MixedIntegerWord Key «ι» S F n q)
    let O := DW.withFoldedSource tensor L U V Z k (mask ∘ (own.symm : X → M))
    ∀ z ∈ «D».domain, ob.symm z ∈ own.source →
      let T := meanObserverStressMap tensor tensor (fderiv ℝ back z)
      W.forcing.1 z = (O.forcing.1 (back z)).comp T ∧
        W.forcing.2 z = (O.forcing.2 (back z)).comp T := by
  intro L ob own back W DW O z hz hit T
  have target : back z ∈ own.target := own.map_source hit
  have samePoint : own.symm (back z) = ob.symm z := own.left_inv hit
  let KU := U.carriers (L.phase owner) (L.wavelength owner)
  let KV := V.carriers (L.phase owner) (L.wavelength owner)
  let KZ := Z.carriers (L.phase owner) (L.wavelength owner)
  have self : ((own : M → X) ∘ (own.symm : X → M)) =ᶠ[𝓝 (back z)] id :=
    (show EqOn ((own : M → X) ∘ (own.symm : X → M)) id own.target from
      fun _ h ↦ own.right_inv h).eventuallyEq_of_mem (own.open_target.mem_nhds target)
  have jac (u : X) : fderiv ℝ ((own : M → X) ∘ (own.symm : X → M)) (back z) u = u := by
    rw [self.fderiv_eq,fderiv_id] <;> rfl
  have principal (u v : X) :
      integerReturnPrincipal tensor W.forcing u v z =
        integerReturnPrincipal tensor O.forcing (fderiv ℝ back z u) (fderiv ℝ back z v) (back z) := by
    have raw := «D».withFoldedSource_reads tensor site phase wave U V Z k (mask ∘ (ob.symm : X → M))
      inside owner z hz hit u v
    have material := quarticFoldedSourceRows_principal tensor KU KV KZ own own «D».label k
      (mask ∘ (own.symm : X → M)) (back z) (fderiv ℝ back z u) (fderiv ℝ back z v)
    change integerReturnPrincipal tensor W.forcing u v z =
      (mask (ob.symm z) : ℂ)*(foldedIntegerSource (L.forcing U V Z k owner (fderiv ℝ back z u)
        (fderiv ℝ back z v) (back z)) «D».label + foldedIntegerSource (L.forcing U V Z k owner
        (fderiv ℝ back z v) (fderiv ℝ back z u) (back z)) «D».label)/2 at raw
    apply raw.trans
    symm
    simpa only [jac,Function.comp_apply,own.right_inv target,samePoint] using material
  constructor
  · apply mean_stress_read_ext tensor
    intro u v
    rw [ContinuousLinearMap.comp_apply,mean_observer_stress_product]
    simpa [integerReturnPrincipal,Complex.mul_re] using congrArg Complex.re (principal u v)
  · apply mean_stress_read_ext tensor
    intro u v
    rw [ContinuousLinearMap.comp_apply,mean_observer_stress_product]
    simpa [integerReturnPrincipal,Complex.mul_im] using congrArg Complex.im (principal u v)

#print axioms CriticalEmbedding.Endpoint.folded_rows_in_owner_chart

/-- On a common observation neighborhood the actual folded half-source on
the raw word splits into the owner's ordinary tested source and the priced
projection error. The register, mask, and both lower-field quadratures are
the same even when the owner and solving chart identifiers differ. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_folded_half_source_germ
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F «ι» : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype «ι»]
    {site : MixedPhysicalSite Key «ι» n M} {owner : M → «ι»} {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {met : S ≃L[ℝ] StrongDual ℝ S} {H : «ι» → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)} {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)}
    {r : ℝ} (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels) («D» : MixedIntegerWord Key «ι» S F n q)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : MixedPhysicalWeight Key n M)
    (grade : Fin 3) (mask : M → ℝ) (op : IsOpen «D».domain) (inside : «D».domain ⊆ (site.chart «D».source).target)
    {samples : Set X} {ell Δ cG G₀ R₀ R_B F₀ E₁ : ℝ} {N : ℕ}
    (geo : PhysicalSourceRowGeometry tensor site.slope (site.G ∘ ((site.chart «D».source).symm : X → M))
      «D».frame «D».strength «D».domain samples ell Δ N cG G₀ R₀ R_B F₀ E₁)
    (dim : finrank ℝ Y = finrank ℝ X + finrank ℝ (CriticalEmbedding.E q)) :
    let ob := site.chart «D».source
    let own := site.chart (owner i.val)
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let T := fun x ↦ meanObserverStressMap tensor tensor (fderiv ℝ back x)
    let row := physicalMaterialShapeRow tensor site.slope (site.G ∘ (ob.symm : X → M)) «D».frame «D».strength
    let P := fun x ↦ metricKernelProjection met (row x)
    let P₁ := fun x ↦ metricKernelProjection met ((R i.val).normal.row (back x))
    let inv := fun x ↦ metricRowRightInverse met (row x)
    let L := site.withMaterialPhases phase wave
    let W := «D».withFoldedSource tensor L U V Z grade (mask ∘ (ob.symm : X → M))
    let O := ({«D» with source := owner i.val} : MixedIntegerWord Key «ι» S F n q).withFoldedSource tensor L U V Z grade
      (mask ∘ (own.symm : X → M))
    let half := fun x ↦ (2:ℂ)⁻¹ • ((Complex.ofRealCLM.comp (O.forcing.1 (back x))) +
      Complex.I • (Complex.ofRealCLM.comp (O.forcing.2 (back x))))
    ∀ z ∈ «D».domain, ob.symm z ∈ own.source → back z ∈ (E₀.collarEquation R i).domain →
      ∀ c (v : (row c).ker),
        let raw := fun x ↦ (((W.forcing.1 x (P x v.val):ℝ):ℂ)+Complex.I*((W.forcing.2 x (P x v.val):ℝ):ℂ))/2
        let principal := fun x ↦ half x (P₁ x (T x v.val))
        (raw =ᶠ[𝓝 z] fun x ↦ principal x-half x (P₁ x (T x (inv x ((row x-row c) v.val))))) ∧
        ∀ (hell : 0 < ell) (first : 1 ≤ N) (K : Set X), Convex ℝ K → K ⊆ «D».domain → K ⊆ samples → c ∈ K → z ∈ K →
          ‖raw z-principal z‖ ≤ ‖half z‖*(‖P₁ z‖*‖T z‖*‖inv z‖*
            (‖(EuclideanSpace.equiv (Fin q) ℝ).symm.toContinuousLinearMap‖*‖integerFeedbackStressRead tensor‖*
              (R₀*Δ/ell)*‖z-c‖)*‖v.val‖) := by
  intro ob own back T row P P₁ inv L W O half z hz hit live c v raw principal
  have pulled (x : X) (hx : x ∈ «D».domain) (ho : ob.symm x ∈ own.source) :
      raw x = half x (T x (P x v.val)) := by
    obtain ⟨re,im⟩ := Endpoint.folded_rows_in_owner_chart tensor site phase wave U V Z grade mask «D» inside
      (owner i.val) x hx ho
    change W.forcing.1 x = (O.forcing.1 (back x)).comp (T x) at re
    change W.forcing.2 x = (O.forcing.2 (back x)).comp (T x) at im
    dsimp only [raw]
    rw [re,im]
    simp only [half,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      Complex.ofRealCLM_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  obtain ⟨germ,_,price⟩ := Endpoint.charged_room_carrier_projection_germ R E₀ i «D».source «D».frame «D».strength
    op inside geo dim z hz hit live c v
  have visible := (ob.isOpen_inter_preimage_symm own.open_source).mem_nhds ⟨inside hz,hit⟩
  constructor
  · filter_upwards [op.mem_nhds hz,visible,germ] with x hx ho compare
    rw [pulled x hx ho.2]
    change T x (P x v.val)-P₁ x (T x v.val) = -P₁ x (T x (inv x ((row x-row c) v.val))) at compare
    rw [sub_eq_iff_eq_add.mp compare,map_add,map_neg]
    dsimp only [principal]
    abel
  · intro hell first K convex interior priced hc hzK
    rw [pulled z hz hit]
    change ‖half z (T z (P z v.val))-half z (P₁ z (T z v.val))‖ ≤ _
    rw [←map_sub]
    exact ((half z).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (price hell first K convex interior priced hc hzK) (norm_nonneg _))

#print axioms CriticalEmbedding.Endpoint.charged_folded_half_source_germ

/-- The selected lower fields pay the actual folded word in its source chart,
before a determinant or an inverse on that word is considered. -/
theorem _root_.CriticalEmbedding.Convergence.MixedWordNativeSource.folded_input
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F «ι» : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype «ι»]
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {L : MixedPhysicalSite Key «ι» n M}
    {«D» : MixedIntegerWord Key «ι» S F n q} {U V Z : MixedPhysicalWeight Key n M}
    {grade : Fin 3} {N : ℕ} {mask : X → ℝ}
    (native : MixedWordNativeSource tensor «D» L U V Z grade N mask)
    (op : IsOpen «D».domain) (inside : «D».domain ⊆ (L.chart «D».source).target)
    (sample : «D».samples ⊆ «D».domain) (small : L.amplitude^«D».exponent ≤ 1) :
    let W := «D».withFoldedSource tensor L U V Z grade mask
    IntegerReturnInput «D».domain «D».samples «D».outerBody (Real.sqrt (L.amplitude^«D».exponent)) N «D».seed W.forcing := by
  intro W
  let e := L.chart «D».source
  let ell : {a : ℝ // 0 < a} := ⟨Real.sqrt (L.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
  let T := (e : M → X) ∘ (e.symm : X → M)
  have same : EqOn T id «D».domain := fun x hx ↦ e.right_inv (inside hx)
  have maps : MapsTo T «D».domain «D».domain := fun x hx ↦ by rw [same hx]; exact hx
  have image : T '' «D».samples = «D».samples := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [same (sample hy)] using hy
    · intro hx
      exact ⟨x,hx,same (sample hx)⟩
  have tr (x : X) (hx : x ∈ «D».samples) (k : ℕ) (h₁ : 1 ≤ k) (_ : k ≤ N+1) :
      ‖iteratedFDeriv ℝ k T x‖ ≤ (1:ℝ)^k := by
    have germ := same.eventuallyEq_of_mem (op.mem_nhds (sample hx))
    rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds,one_pow]
    rcases eq_or_lt_of_le h₁ with h | h
    · subst k
      rw [norm_iteratedFDeriv_one,fderiv_id]
      exact ContinuousLinearMap.norm_id_le
    · have one : fderiv ℝ (id : X → X) = fun _ ↦ ContinuousLinearMap.id ℝ X := funext fun _ ↦ fderiv_id
      rw [←show k-1+1 = k by omega,←norm_iteratedFDeriv_fderiv,one,
        iteratedFDeriv_const_of_ne (by omega : k-1 ≠ 0) _,Pi.zero_apply,norm_zero]
      exact zero_le_one
  obtain ⟨cut,off,first,second,third,seed⟩ := native.bounds
  let ku := U.carriers (L.phase «D».source) (L.wavelength «D».source)
  let kv := V.carriers (L.phase «D».source) (L.wavelength «D».source)
  let kz := Z.carriers (L.phase «D».source) (L.wavelength «D».source)
  have one : (ell:ℝ) ≤ 1 := by simpa only [ell,Real.sqrt_one] using Real.sqrt_le_sqrt small
  have raw := quarticFoldedSourceRows_input tensor ku kv kz e e «D».label grade mask N ell one
    «D».domain «D».domain «D».samples «D».outerBody op op sample native.first native.second native.third 1 native.cutoffPrice
    zero_le_one cut off (contDiffOn_id.congr same) maps tr
  have rows := raw (by change FullVelocityJetTable _ e N ell «D».domain (T '' «D».samples) _; rwa [image])
    (fun h ↦ by change FullVelocityJetTable _ e N ell «D».domain (T '' «D».samples) _; rw [image]; exact second h)
    (fun h ↦ by change FullVelocityJetTable _ e N ell «D».domain (T '' «D».samples) _; rw [image]; exact third h)
  exact ⟨rows.1,rows.2.1,rows.2.2.1,fun k hk x hx ↦
    ⟨(rows.2.2.2 k hk x hx).1.trans seed,(rows.2.2.2 k hk x hx).2.trans seed⟩⟩

#print axioms CriticalEmbedding.Convergence.MixedWordNativeSource.folded_input

/-- Place the real and imaginary normal displacements of the registered
folded word on its true support. Their divided metric variation recovers
the complete row-space reading, with the original stress metric and the
same material character in both quadratures. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_folded_normal_positions
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F «ι» : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype «ι»]
    {site : MixedPhysicalSite Key «ι» n M} {owner : M → «ι»} {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {met : S ≃L[ℝ] StrongDual ℝ S} {H : «ι» → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)} {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)}
    {r : ℝ} (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels) («D» : MixedIntegerWord Key «ι» S F n q)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : MixedPhysicalWeight Key n M)
    (grade : Fin 3) (mask : X → ℝ) (N : ℕ)
    (native : MixedWordNativeSource tensor «D» (site.withMaterialPhases phase wave) U V Z grade N mask)
    (op : IsOpen «D».domain) (inside : «D».domain ⊆ (site.chart «D».source).target)
    (sample : «D».samples ⊆ «D».domain) (compact : IsCompact «D».outerBody) (buffer : «D».outerBody ⊆ «D».domain)
    (small : site.amplitude^«D».exponent ≤ 1)
    {ell Δ cG G₀ R₀ R_B F₀ E₁ : ℝ}
    (geo : PhysicalSourceRowGeometry tensor site.slope (site.G ∘ ((site.chart «D».source).symm : X → M))
      «D».frame «D».strength «D».domain «D».samples ell Δ N cG G₀ R₀ R_B F₀ E₁) :
    let e := site.chart «D».source
    let L := site.withMaterialPhases phase wave
    let W := «D».withFoldedSource tensor L U V Z grade mask
    let a := materialIntegerPhase «D».label (L.phase «D».source) (L.wavelength «D».source)
    let B := physicalMaterialShapeRow tensor site.slope (site.G ∘ (e.symm : X → M)) «D».frame «D».strength
    let P := fun y ↦ metricKernelProjection met (B y)
    let rhs := fun (im : Bool) (y : X) ↦ if im then
      (a y).im • W.forcing.1 y+(a y).re • W.forcing.2 y else
      (a y).re • W.forcing.1 y-(a y).im • W.forcing.2 y
    let ν := fun (im : Bool) (y : X) ↦ «D».frame y («D».strength y
      ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm
        ((-1/2:ℝ) • metricRowCoefficient met (B y) (rhs im y))))
    ContDiffOn ℝ ∞ a «D».domain →
    ∃ mode : QuarticModeField n M, ContMDiff IM 𝓘(ℝ,Y) ∞ mode.imagField ∧
      tsupport mode.realField ⊆ e.symm '' W.body ∧ tsupport mode.imagField ⊆ e.symm '' W.body ∧
      (∀ y ∈ «D».domain, mode.realField ∘ (e.symm : X → M) =ᶠ[𝓝 y] ν false ∧
        mode.imagField ∘ (e.symm : X → M) =ᶠ[𝓝 y] ν true) ∧
      ∀ y ∈ «D».domain, ∀ u v : X,
        let t := tensor.symm (symmetricSquareProduct X u v)
        let full := ((W.forcing.1 y t : ℝ):ℂ)+Complex.I*((W.forcing.2 y t : ℝ):ℂ)
        let ker := ((W.forcing.1 y (P y t) : ℝ):ℂ)+Complex.I*((W.forcing.2 y (P y t) : ℝ):ℂ)
        let strain := fun (f : M → Y) ↦ quarticPacketComponent e u v (linearStrain (I:=IM) site.slope site.G f) y
        ((strain mode.realField:ℝ):ℂ)+Complex.I*((strain mode.imagField:ℝ):ℂ) = a y*(full-ker) := by
  classical
  intro e L W a B P rhs ν reg
  have input := native.folded_input op inside sample small
  change IntegerReturnInput «D».domain «D».samples «D».outerBody (Real.sqrt (site.amplitude^«D».exponent)) N «D».seed W.forcing at input
  have sub : W.body ⊆ «D».outerBody := mixedWordBody_subset W.forcing compact.isClosed input.2.2.1
  have cc : IsCompact W.body := compact.of_isClosed_subset isClosed_closure sub
  have positive (s : S) (hs : s ≠ 0) : 0 < met s s := by
    simpa only [(R i.val).metric_eq] using (R i.val).normal.positive _ (R i.val).inside s hs
  have re : ContDiffOn ℝ ∞ (fun y ↦ (a y).re) «D».domain := Complex.reCLM.contDiff.comp_contDiffOn reg
  have im : ContDiffOn ℝ ∞ (fun y ↦ (a y).im) «D».domain := Complex.imCLM.contDiff.comp_contDiffOn reg
  let C (b : Bool) : NormalMeanChart S q site.G e site.slope :=
    { domain := «D».domain, openDomain := op, inside := inside, support := W.body, compact := cc,
      buffered := sub.trans buffer, stress := tensor, metric := fun _ ↦ met, row := B,
      frame := fun x ↦ («D».frame x).comp («D».strength x), forcing := rhs b,
      metricSmooth := contDiffOn_const, rowSmooth := geo.rowSmooth, frameSmooth := geo.frameSmooth.clm_comp geo.strengthSmooth,
      forcingSmooth := by
        cases b
        · exact (re.smul input.1).sub (im.smul input.2.1)
        · exact (im.smul input.1).add (re.smul input.2.1)
      positive := fun _ _ ↦ positive, onto := geo.onto, normal := geo.normal, shape := geo.reading,
      vanishes := by
        intro x hx off
        obtain ⟨h₁,h₂⟩ := mixedWordBody_exterior W.forcing hx off
        cases b <;> simp [rhs,h₁,h₂] }
  have atlas : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) (site.center _) site.scale
  have smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun y : Y ↦ (site.scale:ℝ)⁻¹ • y) from contDiff_id.const_smul _).contMDiff.comp site.smooth
  obtain ⟨realField,rs,rg⟩ := (C false).exists_placed atlas
  obtain ⟨imagField,isupp,ig⟩ := (C true).exists_placed atlas
  let output : QuarticModeField n M := ⟨realField.field,imagField.field,realField.smooth⟩
  refine ⟨output,imagField.smooth,rs,isupp,fun y hy ↦ ⟨rg y hy,ig y hy⟩,?_⟩
  intro y hy u v t full ker strain
  have rread := (C false).strain atlas smooth site.slope_ne hy (rg y hy) u v
  have iread := (C true).strain atlas smooth site.slope_ne hy (ig y hy) u v
  change strain output.realField = rhs false y t-rhs false y (P y t) at rread
  change strain output.imagField = rhs true y t-rhs true y (P y t) at iread
  rw [rread,iread]
  apply Complex.ext <;> simp [rhs,full,ker,Complex.mul_re,Complex.mul_im] <;> ring

#print axioms CriticalEmbedding.Endpoint.charged_folded_normal_positions

/-- Evaluating the original row metric through a Riesz reconstruction only
changes the covector by its moving kernel component. This identity holds at
each physical point for any covector of the selected material. -/
private theorem material_normal_position_eq
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (met : S ≃L[ℝ] StrongDual ℝ S) (μ : ℝ) (G : X → Y)
    (frame : X → CriticalEmbedding.E q →L[ℝ] Y)
    (strength : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q) (x : X)
    (surj : Function.Surjective (physicalMaterialShapeRow tensor μ G frame strength x))
    (σ : StrongDual ℝ S) :
    let B := physicalMaterialShapeRow tensor μ G frame strength x
    let P := metricKernelProjection met B
    frame x (strength x ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm
      ((-1/2 : ℝ) • metricRowCoefficient met B σ))) =
      normalSynthesisMap tensor μ G frame strength x ((-1/2 : ℝ) • (σ-σ.comp P)) := by
  intro B P
  let h := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  let R := metricRowRightInverse h B
  have own (w : CriticalEmbedding.E q) : B (R w) = w := metricRowRightInverse_rightInverse h
    (fun t ht ↦ real_inner_self_pos.mpr ht) B surj w
  have same : (-1/2 : ℝ) • metricRowCoefficient met B σ =
      ((-1/2 : ℝ) • (σ-σ.comp P)).comp R := by
    apply ContinuousLinearMap.ext
    intro w
    change (-1/2:ℝ)*σ (metricRowRightInverse met B w) =
      (-1/2:ℝ)*(σ (R w)-σ (R w-metricRowRightInverse met B (B (R w))))
    rw [own,map_sub]
    ring
  rw [same]
  rfl

private theorem normal_position_jet_from_synthesis
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (μ : ℝ) (G : X → Y) (frame : X → CriticalEmbedding.E q →L[ℝ] Y)
    (strength : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q) (σ : X → StrongDual ℝ S)
    {O Z : Set X} (op : IsOpen O) (inside : Z ⊆ O) {b : {r : ℝ // 0 < r}} {N : ℕ}
    {projectionCost liftCost fee : ℝ} :
    let B := physicalMaterialShapeRow tensor μ G frame strength
    (∀ x ∈ O, Function.Surjective (B x)) →
    ForcingJet N b O Z (fun x ↦ metricKernelProjection met (B x)) projectionCost →
    ForcingJet N b O Z (normalSynthesisMap tensor μ G frame strength) liftCost →
    ForcingJet N b O Z σ fee →
    ForcingJet N b O Z (fun x ↦ frame x (strength x ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm
      ((-1/2:ℝ) • metricRowCoefficient met (B x) (σ x)))))
      ((2:ℝ)^N*liftCost*(1/2*(fee+(2:ℝ)^N*fee*projectionCost))) := by
  intro B onto proj synth cov
  have restricted := ForcingJet.bilinear op inside (ContinuousLinearMap.compL ℝ S S ℝ)
    (ContinuousLinearMap.norm_compL_le ℝ S S ℝ) cov proj
  have corrected := ForcingJet.scale op inside (-1/2:ℝ) (ForcingJet.sub op inside cov restricted)
  rw [show |(-1/2:ℝ)|=1/2 by norm_num] at corrected
  have read := ForcingJet.bilinear op inside (ContinuousLinearMap.id ℝ (StrongDual ℝ S →L[ℝ] Y))
    ContinuousLinearMap.norm_id_le synth corrected
  exact ForcingJet.congr op inside read (fun x hx ↦ material_normal_position_eq tensor met μ G frame strength x (onto x hx) (σ x))


private theorem folded_position_modulation
    {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (met : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] CriticalEmbedding.E q)
    (frame : CriticalEmbedding.E q →L[ℝ] Y) (strength : CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q)
    (R I : StrongDual ℝ S) (a : ℂ) :
    let T := fun (σ : StrongDual ℝ S) ↦ frame (strength
      ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm ((-1/2:ℝ) • metricRowCoefficient met B σ)))
    T (a.re • R-a.im • I) = WithLp.toLp 2 (fun k : Fin (criticalDim n) ↦
      (a*((T R k:ℂ)+Complex.I*(T I k:ℂ))).re) ∧
    T (a.im • R+a.re • I) = WithLp.toLp 2 (fun k : Fin (criticalDim n) ↦
      (a*((T R k:ℂ)+Complex.I*(T I k:ℂ))).im) := by
  let lift := (ContinuousLinearMap.compL ℝ (CriticalEmbedding.E q) S ℝ).flip (metricRowRightInverse met B)
  let sharp := (InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let T' := frame.comp (strength.comp (sharp.comp ((-1/2:ℝ) • lift)))
  change T' (a.re • R-a.im • I) = _ ∧ T' (a.im • R+a.re • I) = _
  rw [map_sub,map_add,map_smul,map_smul,map_smul,map_smul]
  constructor <;> ext k <;> simp [T',lift,sharp,Complex.mul_re,Complex.mul_im] <;> ring

private theorem indicator_eq_of_normal_position
    (e : OpenPartialHomeomorph M X) (Ω K : Set X) (inside : Ω ⊆ e.target) (buffer : K ⊆ Ω)
    (f : M → Y) (localField : X → Y) (supp : tsupport f ⊆ e.symm '' K)
    (germ : ∀ y ∈ Ω, f ∘ (e.symm : X → M) =ᶠ[𝓝 y] localField) :
    f = e.source.indicator (Ω.indicator localField ∘ (e : M → X)) := by
  classical
  funext x
  have outside (off : x ∉ e.symm '' K) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ off (supp h))
  by_cases hx : x ∈ e.source
  · rw [Set.indicator_of_mem hx,Function.comp_apply]
    by_cases h : e x ∈ Ω
    · rw [Set.indicator_of_mem h]
      have eq := (germ (e x) h).eq_of_nhds
      simpa only [Function.comp_apply,e.left_inv hx] using eq
    · rw [Set.indicator_of_notMem h]
      apply outside
      rintro ⟨y,hy,rfl⟩
      exact h (by rw [e.right_inv (inside (buffer hy))]; exact buffer hy)
  · rw [Set.indicator_of_notMem hx]
    apply outside
    rintro ⟨y,hy,rfl⟩
    exact hx (e.map_target (inside (buffer hy)))

private theorem placed_normal_component
    {«ι» : Type*} [Fintype «ι»]
    (site : MixedPhysicalSite Key «ι» n M) (e : OpenPartialHomeomorph M X)
    (Ω Z K : Set X) (op : IsOpen Ω) (inside : Ω ⊆ e.target) (sample : Z ⊆ Ω) (buffer : K ⊆ Ω)
    (w : {s : ℝ // 0 < s}) (m : ℕ) (value : ℝ) (a : X → ℂ) (unit : ∀ x ∈ Ω, a x ≠ 0)
    (principal : X → X → X → ℂ) (ν : Bool → X → Y) (mode : QuarticModeField n M)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ mode.imagField)
    (rs : tsupport mode.realField ⊆ e.symm '' K) (isupp : tsupport mode.imagField ⊆ e.symm '' K)
    (germs : ∀ y ∈ Ω, mode.realField ∘ (e.symm : X → M) =ᶠ[𝓝 y] ν false ∧
      mode.imagField ∘ (e.symm : X → M) =ᶠ[𝓝 y] ν true)
    (jets : ∀ im, ForcingJet (m+1) w Ω Z (ν im) value)
    (metric : ∀ y ∈ Ω, ∀ u v : X,
      let strain := fun (f : M → Y) ↦ quarticPacketComponent e u v (linearStrain (I:=IM) site.slope site.G f) y
      ((strain mode.realField : ℝ):ℂ) + Complex.I*((strain mode.imagField : ℝ):ℂ) = a y*principal u v y) :
    Nonempty (PlacedIntegerMode site.G e Ω Z K site.slope w m value (value/(w:ℝ)) 0 a principal
      (fun _ _ _ ↦ 0) (ν false) (ν true)) := by
  have sreg : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun y : Y ↦ (site.scale:ℝ)⁻¹ • y) from contDiff_id.const_smul _).contMDiff.comp site.smooth
  have price (im : Bool) (z : X) (hz : z ∈ Z) :
      ‖ν im z‖ ≤ value ∧ ∀ k ≤ m, (w:ℝ)^k*‖iteratedFDeriv ℝ k (fderiv ℝ (ν im)) z‖ ≤ value/(w:ℝ) := by
    refine ⟨by simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      (jets im).budget.2.2 0 (Nat.zero_le _) z hz,?_⟩
    intro k hk
    apply (le_div_iff₀ w.property).2
    rw [norm_iteratedFDeriv_fderiv,mul_right_comm,←pow_succ]
    exact (jets im).budget.2.2 (k+1) (Nat.succ_le_succ hk) z hz
  refine ⟨⟨mode,indicator_eq_of_normal_position e Ω K inside buffer _ _ rs (fun y hy ↦ (germs y hy).1),
    indicator_eq_of_normal_position e Ω K inside buffer _ _ isupp (fun y hy ↦ (germs y hy).2),
    smooth,rs,isupp,?_,?_,?_,?_⟩⟩
  · intro δ hδ y hy
    exact ⟨nativePacketBound_of_integer_mode e y (inside (sample hy)) _ _ (germs y (sample hy)).1
      w.property hδ m (price false y hy).1 (price false y hy).2,
      nativePacketBound_of_integer_mode e y (inside (sample hy)) _ _ (germs y (sample hy)).2
      w.property hδ m (price true y hy).1 (price true y hy).2⟩
  · intro u v
    simpa only [mul_zero,Complex.zero_re,mul_zero] using (contDiffOn_const (c := (0:ℝ)) : ContDiffOn ℝ ∞ (fun _ : X ↦ (0:ℝ)) Ω)
  · intro δ hδ u v k hk y hy
    simp
  · intro y hy u v
    refine ⟨unit y hy,?_⟩
    let s := site.slope
    let strain := fun f ↦ quarticPacketComponent e u v (linearStrain (I:=IM) s site.G f) y
    have restore (f : M → Y) (hf : ContMDiff IM 𝓘(ℝ,Y) ∞ f) :
        primaryMetricSpeed site.G f e u v y = s*strain f := by
      have h := primaryMetricSpeed_divided site.G f sreg hf e u v y s
      calc
        _ = s*(s⁻¹*primaryMetricSpeed site.G f e u v y) := by rw [←mul_assoc,mul_inv_cancel₀ site.slope_ne,one_mul]
        _ = _ := congrArg (fun t : ℝ ↦ s*t) h
    change (a y)⁻¹*(((primaryMetricSpeed site.G mode.realField e u v y:ℝ):ℂ)+
      Complex.I*((primaryMetricSpeed site.G mode.imagField e u v y:ℝ):ℂ)) = _
    rw [restore _ mode.realSmooth,restore _ smooth]
    have read := metric y hy u v
    calc
      _ = (s:ℂ)*((a y)⁻¹*(((strain mode.realField:ℝ):ℂ)+Complex.I*((strain mode.imagField:ℝ):ℂ))) := by push_cast; ring
      _ = _ := by
        rw [read,←mul_assoc (a y)⁻¹ (a y) (principal u v y),inv_mul_cancel₀ (unit y hy),one_mul]
        simp only [mul_zero,add_zero]


/-- Every letter of a charged first Gram word is actually in its primary
support at a point of the closed folded body. Closure causes no loss since
the registered primary support is closed on the manifold. -/
theorem _root_.CriticalEmbedding.Endpoint.folded_primary_body_in_registered_support
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F «ι» : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype «ι»]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (site : MixedPhysicalSite Key «ι» n M)
    («D» : MixedIntegerWord Key «ι» S F n q) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (U : MixedPhysicalWeight Key n M) (mask : X → ℝ)
    (named : ∀ a, U.label a=Finsupp.single (Sum.inl a.val) 1)
    (inside : «D».domain ⊆ (site.chart «D».source).target) :
    let L := site.withMaterialPhases phase wave
    let W := «D».withFoldedSource tensor L U U U 0 mask
    let e := site.chart «D».source
    ∀ cover : MixedPrimaryCover L U, ∀ x ∈ W.body, x ∈ e.target →
      ∀ a : Fin U.weight.count, Sum.inl a.val ∈ «D».label.support →
        e.symm x ∈ (site.chart (cover.source a)).symm '' cover.body a := by
  classical
  intro L W e cover x body target a letter
  by_contra off
  let K := (site.chart (cover.source a)).symm '' cover.body a
  let O := e.target ∩ (e.symm : X → M) ⁻¹' Kᶜ
  have openO : IsOpen O := e.isOpen_inter_preimage_symm (cover.closed a).isOpen_compl
  have atX : O ∈ 𝓝 x := openO.mem_nhds ⟨target,off⟩
  change x ∈ closure {y | y ∈ «D».domain ∧ (W.forcing.1 y ≠ 0 ∨ W.forcing.2 y ≠ 0)} at body
  obtain ⟨y,here,solve,nonzero⟩ := (mem_closure_iff_nhds.mp body) O atX
  have vanish (u v : X) : foldedIntegerSource (L.forcing U U U 0 «D».source u v y) «D».label = 0 := by
    by_contra nz
    have active := (charged_first_gram_word_support cover named «D».source y u v «D».label
      ((foldedIntegerSource_ne_zero_iff _ _).1 nz)).1 a letter
    exact here.2 active
  have all (u v : X) : integerReturnPrincipal tensor W.forcing u v y = 0 := by
    have read := «D».withFoldedSource_reads tensor site phase wave U U U 0 mask inside «D».source y solve
      (e.map_target (inside solve)) u v
    let T := (e : M → X) ∘ (e.symm : X → M)
    change integerReturnPrincipal tensor W.forcing u v y = (mask y : ℂ)*
      (foldedIntegerSource (L.forcing U U U 0 «D».source (fderiv ℝ T y u) (fderiv ℝ T y v) (T y)) «D».label+
       foldedIntegerSource (L.forcing U U U 0 «D».source (fderiv ℝ T y v) (fderiv ℝ T y u) (T y)) «D».label)/2 at read
    have self : T y = y := e.right_inv (inside solve)
    simpa only [self,vanish,add_zero,mul_zero,zero_div] using read
  have zero := integerReturnPrincipal_zero_at tensor W.forcing y all
  exact nonzero.elim (fun h ↦ h zero.1) (fun h ↦ h zero.2)

#print axioms CriticalEmbedding.Endpoint.folded_primary_body_in_registered_support

/-- The registered chart and the true body of the primary return determine
its complete axial jet at the sample. The held atlas price is measured at
the original covector, also when the word is read in another chart. -/
theorem _root_.CriticalEmbedding.Endpoint.folded_primary_phase_on_body
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F «ι» : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype «ι»]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (site : MixedPhysicalSite Key «ι» n M)
    («D» : MixedIntegerWord Key «ι» S F n q) (U : MixedPhysicalWeight Key n M)
    (src : Fin U.weight.count → FixedGaussianMaterial site) (other : Key → M → ℝ) (wave : Key → ℝ)
    (mask : X → ℝ) (named : ∀ a, U.label a=Finsupp.single (Sum.inl a.val) 1)
    (inside : «D».domain ⊆ (site.chart «D».source).target) :
    let L := site.withMaterialPhases (chargedPhaseRegister src other) wave
    let W := «D».withFoldedSource tensor L U U U 0 mask
    let e := site.chart «D».source
    ∀ (cover : MixedPrimaryCover L U) (geometry : Fin U.weight.count → «ι» × X × StrongDual ℝ X),
      ChargedPhaseLayout cover src geometry → ∀ a : Fin U.weight.count, Sum.inl a.val ∈ «D».label.support →
      ∀ x ∈ W.body, x ∈ site.obs «D».source →
      let φ := L.phase «D».source (Sum.inl a.val)
      let cov := (geometry a).2.2
      (φ =ᶠ[𝓝 x] fun y ↦ cov ((site.chart (cover.source a)) (e.symm y)-(geometry a).2.1)) ∧
      ∀ N k : ℕ, 1 ≤ k → k ≤ N+1 → ‖iteratedFDeriv ℝ k φ x‖ ≤
          ‖cov‖*(site.atlas.integerPacketTransitionCost site.window site.closed site.inside N)^k := by
  classical
  intro L W e cover geometry layout a letter x used observed φ cov
  have target : x ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff «D».source) _ _ observed
  have support := Endpoint.folded_primary_body_in_registered_support tensor site «D»
    (chargedPhaseRegister src other) wave U mask named inside cover x used target a letter
  have hit : e.symm x ∈ (src a).chart.symm '' (src a).body := by
    obtain ⟨y,hy,back⟩ := support
    exact ⟨y,(layout a).2.2.2.2 hy,by simpa only [FixedGaussianMaterial.chart,(layout a).2.1] using back⟩
  refine ⟨layout.observer_germ other a e target support,?_⟩
  intro N k first high
  exact (layout.phase_price_of_source_body other a «D».source x observed hit N).2 k first high

#print axioms CriticalEmbedding.Endpoint.folded_primary_phase_on_body


theorem _root_.CriticalEmbedding.Endpoint.exists_physical_projection_positive_jet_price
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (Mrow R_B : ℝ) (N : ℕ) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ (b : {s : ℝ // 0 < s}) (Ω Z : Set X) (row : X → S →L[ℝ] CriticalEmbedding.E q),
      IsOpen Ω → Z ⊆ Ω → (∀ x ∈ Ω, Function.Surjective (row x)) →
      ContDiffOn ℝ ∞ row Ω →
      (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Z, (b:ℝ)^k*‖iteratedFDeriv ℝ k row x‖ ≤ Mrow) →
      (∀ x ∈ Z, ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (row x)‖ ≤ R_B) →
      ForcingJet N b Ω Z (fun x ↦ metricKernelProjection met (row x)) fee := by
  obtain ⟨A,hA,operator⟩ := exists_metricKernelProjection_derivative_price_of_rightInverse
    (W := CriticalEmbedding.E q) met positive R_B N
  let m₀ := max 1 Mrow
  have one : 1 ≤ m₀ := le_max_left _ _
  let cost := fun k : ℕ ↦ (k.factorial:ℝ)*A*m₀^k
  have nonneg (k : ℕ) : 0 ≤ cost k := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hA) (pow_nonneg (zero_le_one.trans one) _)
  refine ⟨∑ k ∈ Finset.range (N+1), cost k,Finset.sum_nonneg (fun k _ ↦ nonneg k),?_⟩
  intro b Ω Z row op inside onto regRow inner inverse
  let proj := (metricKernelProjection met : (S →L[ℝ] CriticalEmbedding.E q) → (S →L[ℝ] S))
  have smooth := contDiffOn_metricKernelProjection (fun _ ↦ met) row contDiffOn_const regRow
    (fun _ _ ↦ positive) onto
  refine ⟨smooth,smooth.of_le (by simp),Finset.sum_nonneg (fun k _ ↦ nonneg k),?_⟩
  intro k hk x hx
  let h := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  let R := metricRowRightInverse h (row x)
  have right : (row x).comp R = ContinuousLinearMap.id ℝ (CriticalEmbedding.E q) := by
    apply ContinuousLinearMap.ext
    exact metricRowRightInverse_rightInverse h (fun v hv ↦ real_inner_self_pos.mpr hv) (row x) (onto x (inside hx))
  obtain ⟨regular,outer⟩ := operator (row x) R right (inverse x hx)
  obtain ⟨nbhd,nearPoint,reg⟩ := regular.contDiffOn (m := (k : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨O,hO,openO,pointO⟩ := mem_nhds_iff.mp nearPoint
  have nearU : Ω ∩ row ⁻¹' O ∈ 𝓝 x := inter_mem (op.mem_nhds (inside hx))
    ((regRow.continuousOn.continuousAt (op.mem_nhds (inside hx))).preimage_mem_nhds (openO.mem_nhds pointO))
  obtain ⟨U,hU,openU,pointU⟩ := mem_nhds_iff.mp nearU
  have smoothU : ContDiffOn ℝ (k : ℕ∞ω) row U := (regRow.mono (fun _ hz ↦ (hU hz).1)).of_le (by simp)
  have maps : MapsTo row U O := fun _ hy ↦ (hU hy).2
  have chain := norm_iteratedFDerivWithin_comp_le (reg.mono hO) smoothU (n := k) le_rfl
    openO.uniqueDiffOn openU.uniqueDiffOn maps pointU (C := A) («D» := m₀/(b:ℝ))
    (fun i hi ↦ by rw [iteratedFDerivWithin_of_isOpen i openO pointO]; exact outer i (hi.trans hk))
    (fun i hi hik ↦ by
      rw [iteratedFDerivWithin_of_isOpen i openU pointU,div_pow]
      apply (le_div_iff₀ (pow_pos b.property i)).2
      rw [mul_comm]
      have power : m₀ ≤ m₀^i := by simpa only [pow_one] using pow_le_pow_right₀ one hi
      exact (inner i hi (hik.trans hk) x hx).trans ((le_max_right 1 Mrow).trans power))
  rw [iteratedFDerivWithin_of_isOpen k openU pointU] at chain
  calc
    _ ≤ (b:ℝ)^k*((k.factorial:ℝ)*A*(m₀/(b:ℝ))^k) := mul_le_mul_of_nonneg_left chain (pow_nonneg b.property.le _)
    _ = cost k := by dsimp only [cost]; rw [div_pow]; field_simp [b.property.ne'] <;> ring
    _ ≤ _ := Finset.single_le_sum (fun l _ ↦ nonneg l) (Finset.mem_range.mpr (by omega))

#print axioms CriticalEmbedding.Endpoint.exists_physical_projection_positive_jet_price

/-- The early constant is shared by both unmodulated normal envelopes of the
actual folded word. The price of the selected source enters linearly; the
zeroth material row comes from the divided full second form of the same map. -/
theorem _root_.CriticalEmbedding.Endpoint.exists_folded_normal_envelope_price
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ u : S, u ≠ 0 → 0 < met u u) (N : ℕ)
    (H₀ R₀ R_B F₀ E₀ : ℝ) (hH : 0 ≤ H₀) (hR : 0 ≤ R₀) (hinv : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ {F «ι» : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype «ι»]
      (site : MixedPhysicalSite Key «ι» n M) («D» : MixedIntegerWord Key «ι» S F n q)
      (U V Z : MixedPhysicalWeight Key n M) (grade : Fin 3) (mask : X → ℝ),
      let W := «D».withFoldedSource tensor site U V Z grade mask
      let e := site.chart «D».source
      let G := site.G ∘ (e.symm : X → M)
      let b : {s : ℝ // 0 < s} := ⟨Real.sqrt (site.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      let B := physicalMaterialShapeRow tensor site.slope G «D».frame «D».strength
      let source := fun im : Bool ↦ if im then W.forcing.2 else W.forcing.1
      let ν := fun (im : Bool) (y : X) ↦ «D».frame y («D».strength y
        ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm
          ((-1/2:ℝ) • metricRowCoefficient met (B y) (source im y))))
      MixedWordNativeSource tensor «D» site U V Z grade N mask →
      IsOpen «D».domain → «D».domain ⊆ e.target → «D».samples ⊆ «D».domain → site.amplitude^«D».exponent ≤ 1 →
      ∀ (cG G₀ : ℝ), PhysicalSourceRowGeometry tensor site.slope G «D».frame «D».strength «D».domain «D».samples b b N
        cG G₀ R₀ R_B F₀ E₀ →
      (∀ x ∈ «D».samples, ‖site.slope⁻¹ • nativeSecondFormArray G x‖ ≤ H₀) →
      ∀ im, ForcingJet N b «D».domain «D».samples (ν im) (fee*max 0 «D».seed) := by
  let B₀ := ‖Coefficients.ReachedShape.assembleShapeRows q tensor‖*(F₀*E₀*H₀)
  have hB : 0 ≤ B₀ := mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hF hE) hH)
  let Mrow := B₀+‖Coefficients.ReachedShape.assembleShapeRows q tensor‖*R₀
  obtain ⟨liftFee,liftNonneg,buyLift⟩ :=
    PhysicalSourceRowGeometry.normalSynthesisMap_jet (k:=q) tensor N B₀ R₀ R_B F₀ E₀ hB hR hinv hF hE
  obtain ⟨projectionFee,hProj,buyProjection⟩ := Endpoint.exists_physical_projection_positive_jet_price
    (n:=n) (q:=q) met positive Mrow R_B N
  let price := (2:ℝ)^N*liftFee*(1/2*(1+(2:ℝ)^N*projectionFee))
  have priceNonneg : 0 ≤ price := by dsimp only [price]; positivity
  refine ⟨price,priceNonneg,?_⟩
  intro F «ι» _ _ _ site «D» U V Z grade mask W e G b B source ν native op inside sample small cG G₀ geo full im
  have narrow : (b:ℝ) ≤ 1 := by simpa only [b,Real.sqrt_one] using Real.sqrt_le_sqrt small
  have zero (x : X) (hx : x ∈ «D».samples) : ‖B x‖ ≤ B₀ :=
    PhysicalSourceRowGeometry.material_row_norm_of_full_normal tensor geo hF hE hH x hx (full x hx)
  have rows : ForcingJet N b «D».domain «D».samples B Mrow :=
    primary_material_row_jet tensor geo op sample narrow hR hB zero
  have lift := buyLift b narrow site.slope cG G₀ G «D».frame «D».strength «D».domain «D».samples op sample geo zero
  have projection := buyProjection b «D».domain «D».samples B op sample geo.onto geo.rowSmooth
    (fun k _ hk x hx ↦ rows.budget.2.2 k hk x hx) geo.inverse
  have input := native.folded_input op inside sample small
  change IntegerReturnInput «D».domain «D».samples «D».outerBody b N «D».seed W.forcing at input
  have cov : ForcingJet N b «D».domain «D».samples (source im) (max 0 «D».seed) := by
    cases im
    · exact ⟨input.1,input.1.of_le (by simp),le_max_left _ _,
        fun k hk x hx ↦ ((input.2.2.2 k hk x hx).1).trans (le_max_right _ _)⟩
    · exact ⟨input.2.1,input.2.1.of_le (by simp),le_max_left _ _,
        fun k hk x hx ↦ ((input.2.2.2 k hk x hx).2).trans (le_max_right _ _)⟩
  have result := normal_position_jet_from_synthesis tensor met site.slope G «D».frame «D».strength
    (source im) op sample geo.onto projection lift cov
  convert result using 1 <;> dsimp only [price] <;> ring

#print axioms CriticalEmbedding.Endpoint.exists_folded_normal_envelope_price


private theorem folded_normal_trig_jet (im : Bool) (N : ℕ) (Ω Z : Set X)
    (op : IsOpen Ω) (sample : Z ⊆ Ω) (w b : {s : ℝ // 0 < s}) (wb : (w:ℝ) ≤ b) (b1 : (b:ℝ) ≤ 1)
    (ψ : X → ℝ) (R : X → Y) (reg : ContDiffOn ℝ ∞ ψ Ω) {M K : ℝ}
    (phase : ∀ k < N, ∀ x ∈ Z, (b:ℝ)^k*‖iteratedFDeriv ℝ (k+1) ψ x‖ ≤ M)
    (paid : ForcingJet N b Ω Z R K) :
    let C := GlobalEmbedding.Continuation.euclideanTargetCoordinateCost (criticalDim n)*
      GlobalEmbedding.Paper.incrementsFastMultiplierConstant N M
    ForcingJet N w Ω Z (GlobalEmbedding.Continuation.actualTrigModulation im ψ w R) (max 0 C*K) := by
  intro C
  have smooth := GlobalEmbedding.Continuation.actualTrigModulation_contDiffOn im ψ w R Ω reg paid.smooth
  refine ⟨smooth,smooth.of_le (by simp),mul_nonneg (le_max_left _ _) paid.budget.2.1,?_⟩
  intro k hk x hx
  exact (GlobalEmbedding.Continuation.actualTrigModulation_weighted_jet_bound im N k hk Ω op
    ψ R reg paid.smooth x (sample hx) w b M K w.property wb b1 paid.budget.2.1
    (fun l hl ↦ phase l hl x hx) (fun l hl ↦ paid.budget.2.2 l hl x hx)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ C) paid.budget.2.1)


/-- The doubled charged primary has a placed normal component at its true
wavelength. The carrier and its transition price are read on the closed
folded body of the same registered material. The remaining principal is
exactly the projection tested by the ordinary tangential inverse. -/
theorem _root_.CriticalEmbedding.Endpoint.exists_priced_charged_double_normal_mode
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ u : S, u ≠ 0 → 0 < met u u) (m : ℕ)
    (H₀ R₀ R_B F₀ E₀ V T : ℝ) (hH : 0 ≤ H₀) (hR : 0 ≤ R₀) (hinv : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) (hV : 0 ≤ V) (hT : 1 ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {F «ι» : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype «ι»]
      (site : MixedPhysicalSite Key «ι» n M) (owner : M → «ι») {H : «ι» → Type*}
      {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)} {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)}
      {r : ℝ} (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
      (E : ReachedGaussianPartition R) (i : ↥E.labels) («D» : MixedIntegerWord Key «ι» S F n q)
      (U : MixedPhysicalWeight Key n M) (src : Fin U.weight.count → FixedGaussianMaterial site)
      (other : Key → M → ℝ) (later : Key → ℝ) (mask : X → ℝ) (slot : Fin U.weight.count),
      let e := site.chart «D».source
      let w : {s : ℝ // 0 < s} := ⟨site.amplitude^«D».exponent,Real.rpow_pos_of_pos site.positive _⟩
      let b : {s : ℝ // 0 < s} := ⟨Real.sqrt (w:ℝ),Real.sqrt_pos.2 w.property⟩
      let phase := chargedPhaseRegister src other
      let wave := chargedWaveRegister U.weight.count b later
      let L := site.withMaterialPhases phase wave
      let W := «D».withFoldedSource tensor L U U U 0 mask
      let G := site.G ∘ (e.symm : X → M)
      let B := physicalMaterialShapeRow tensor site.slope G «D».frame «D».strength
      let P := fun x ↦ metricKernelProjection met (B x)
      let a := materialIntegerPhase «D».label (L.phase «D».source) (L.wavelength «D».source)
      let rhs := fun (im : Bool) (y : X) ↦ if im then
        (a y).im • W.forcing.1 y+(a y).re • W.forcing.2 y else
        (a y).re • W.forcing.1 y-(a y).im • W.forcing.2 y
      let ν := fun (im : Bool) (y : X) ↦ «D».frame y («D».strength y
        ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm ((-1/2:ℝ) • metricRowCoefficient met (B y) (rhs im y))))
      let principal := fun u v x ↦
        let t := tensor.symm (symmetricSquareProduct X u v)
        (W.forcing.1 x t : ℂ)+Complex.I*(W.forcing.2 x t:ℂ)-
          ((W.forcing.1 x (P x t):ℂ)+Complex.I*(W.forcing.2 x (P x t):ℂ))
      let value := K*max 0 «D».seed
      «D».label = Finsupp.single (.inl slot.val : Key) (2:ℤ) →
      (∀ l, U.label l=Finsupp.single (.inl l.val : Key) 1) →
      ∀ (cover : MixedPrimaryCover L U) (geometry : Fin U.weight.count → «ι» × X × StrongDual ℝ X),
      ChargedPhaseLayout cover src geometry → ‖(geometry slot).2.2‖ ≤ V → site.transition (m+1) ≤ T →
      MixedWordNativeSource tensor «D» L U U U 0 (m+1) mask → IsOpen «D».domain → «D».domain ⊆ e.target →
      «D».samples ⊆ «D».domain → IsCompact «D».outerBody → «D».outerBody ⊆ «D».domain →
      «D».samples ∩ W.body ⊆ site.obs «D».source → (w:ℝ) ≤ 1 → ∀ cG G₀ : ℝ,
      PhysicalSourceRowGeometry tensor site.slope G «D».frame «D».strength «D».domain «D».samples b b (m+1) cG G₀ R₀ R_B F₀ E₀ →
      (∀ x ∈ «D».samples, ‖site.slope⁻¹ • nativeSecondFormArray G x‖ ≤ H₀) →
      Nonempty (PlacedIntegerMode site.G e «D».domain «D».samples W.body site.slope w m value (value/(w:ℝ)) 0
        a principal (fun _ _ _ ↦ 0) (ν false) (ν true)) := by
  classical
  obtain ⟨slowFee,hs,buy⟩ := Endpoint.exists_folded_normal_envelope_price (n:=n) (q:=q) (M:=M)
    tensor met positive (m+1) H₀ R₀ R_B F₀ E₀ hH hR hinv hF hE
  let Mφ := 2*(V*T^(m+2))
  let C := GlobalEmbedding.Continuation.euclideanTargetCoordinateCost (criticalDim n)*
    GlobalEmbedding.Paper.incrementsFastMultiplierConstant (m+1) Mφ
  let fee := 2*(max 0 C*slowFee)
  have nn : 0 ≤ fee := mul_nonneg (by norm_num) (mul_nonneg (le_max_left _ _) hs)
  refine ⟨fee,nn,?_⟩
  intro F «ι» _ _ _ site owner H law body r R E i «D» U src other later mask slot e w b phase wave
    L W G B P a rhs ν principal value label named cover geometry layout bounded transition native op inside sample
    compact buffer seen small cG G₀ geo full
  let key := (Sum.inl slot.val : Key)
  let φ := L.phase «D».source key
  let ψ := fun y : X ↦ (2:ℝ) • φ y
  let live := «D».samples ∩ W.body
  have liveIn : live ⊆ «D».domain := fun _ hx ↦ sample hx.1
  have sq : (b:ℝ)^2 = w := Real.sq_sqrt w.property.le
  have wb : (w:ℝ) ≤ b := by nlinarith [b.property,w.property,small,mul_nonneg w.property.le (sub_nonneg.mpr small)]
  have b1 : (b:ℝ) ≤ 1 := by simpa only [b,Real.sqrt_one] using Real.sqrt_le_sqrt small
  have atlas : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) (site.center _) site.scale
  have fReg : ContDiffOn ℝ ∞ φ «D».domain := by
    intro y hy
    change ContDiffWithinAt ℝ ∞ (chargedPhaseRegister src other (.inl slot.val) ∘ (e.symm : X → M)) «D».domain y
    simp only [chargedPhaseRegister,dif_pos slot.isLt]
    exact ((((src slot).extension.smooth _).comp y (contMDiffAt_symm_of_mem_maximalAtlas atlas (inside hy))).contDiffAt).contDiffWithinAt
  have ψreg : ContDiffOn ℝ ∞ ψ «D».domain := fReg.const_smul 2
  have mark : key ∈ «D».label.support := by simp [label,key]
  have phasePrice (k : ℕ) (hk : k < m+1) (x : X) (hx : x ∈ live) :
      (b:ℝ)^k*‖iteratedFDeriv ℝ (k+1) ψ x‖ ≤ Mφ := by
    have actual := (Endpoint.folded_primary_phase_on_body tensor site «D» U src other wave mask named inside
      cover geometry layout slot mark x hx.2 (seen hx)).2 (m+1) (k+1) (by omega) (by omega)
    have ζ : 0 ≤ site.transition (m+1) := zero_le_one.trans
      (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside (m+1)).1
    have scale : site.transition (m+1)^(k+1) ≤ T^(m+2) :=
      (pow_le_pow_left₀ ζ transition _).trans (pow_le_pow_right₀ hT (by omega))
    have read : ‖iteratedFDeriv ℝ (k+1) φ x‖ ≤ V*T^(m+2) :=
      actual.trans (mul_le_mul bounded scale (pow_nonneg ζ _) hV)
    have atX : ContDiffAt ℝ (k+1) φ x := (fReg.contDiffAt (op.mem_nhds (liveIn hx))).of_le (by simp)
    change (b:ℝ)^k*‖iteratedFDeriv ℝ (k+1) ((2:ℝ) • φ) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply atX,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ b.property.le b1) (mul_nonneg (by norm_num) (norm_nonneg _))).trans
      (by simpa only [one_mul,Mφ] using mul_le_mul_of_nonneg_left read (by norm_num : (0:ℝ) ≤ 2))
  have angle (y : X) : a y = Complex.exp (((ψ y/(w:ℝ):ℝ):ℂ)*Complex.I) := by
    have atKey : L.wavelength «D».source (.inl slot.val) = (w:ℝ) := by
      change chargedWaveRegister U.weight.count (b:ℝ) later (.inl slot.val) = (w:ℝ)
      simpa only [chargedWaveRegister,if_pos slot.isLt] using sq
    have addAngles : (∑ l ∈ «D».label.support, («D».label l:ℝ)*L.phase «D».source l y/L.wavelength «D».source l) =
        ψ y/(w:ℝ) := by
      rw [label]
      simp [atKey,ψ,φ,key,smul_eq_mul]
    rw [mul_comm _ Complex.I,←addAngles]
    exact congrFun (integer_carrier_product_eq_exp «D».label (L.phase «D».source) (L.wavelength «D».source)) y
  have areg : ContDiffOn ℝ ∞ a «D».domain := by
    have f : a = fun y ↦ Complex.exp (((ψ y/(w:ℝ):ℝ):ℂ)*Complex.I) := funext angle
    rw [f]
    exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn (ψreg.div_const _)).mul contDiffOn_const).cexp
  have unit (x : X) (_ : x ∈ «D».domain) : a x ≠ 0 := by rw [angle]; exact Complex.exp_ne_zero _
  let slow := fun (im : Bool) (y : X) ↦ «D».frame y («D».strength y
    ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm ((-1/2:ℝ) •
      metricRowCoefficient met (B y) ((if im then W.forcing.2 else W.forcing.1) y))))
  have paid (im : Bool) : ForcingJet (m+1) b «D».domain «D».samples (slow im) (slowFee*max 0 «D».seed) :=
    buy L «D» U U U 0 mask native op inside sample small cG G₀ geo full im
  have localPaid (im : Bool) : ForcingJet (m+1) b «D».domain live (slow im) (slowFee*max 0 «D».seed) :=
    ⟨(paid im).smooth,(paid im).budget.1,(paid im).budget.2.1,fun k hk y hy ↦ (paid im).budget.2.2 k hk y hy.1⟩
  let trig := fun (s im : Bool) ↦ GlobalEmbedding.Continuation.actualTrigModulation s ψ w (slow im)
  have priced (s im : Bool) : ForcingJet (m+1) w «D».domain live (trig s im) (max 0 C*(slowFee*max 0 «D».seed)) :=
    folded_normal_trig_jet s (m+1) «D».domain live op liveIn w b wb b1 ψ (slow im) ψreg phasePrice (localPaid im)
  have realPart (y : X) : ν false y = (trig false false-trig true true) y := by
    rw [(folded_position_modulation met (B y) («D».frame y) («D».strength y) (W.forcing.1 y) (W.forcing.2 y) (a y)).1]
    ext k
    change (a y*(((slow false y k:ℝ):ℂ)+Complex.I*((slow true y k:ℝ):ℂ))).re = _
    simp [trig,GlobalEmbedding.Continuation.actualTrigModulation,angle,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im,Complex.mul_re,Complex.mul_im]
  have imagPart (y : X) : ν true y = (trig true false+trig false true) y := by
    rw [(folded_position_modulation met (B y) («D».frame y) («D».strength y) (W.forcing.1 y) (W.forcing.2 y) (a y)).2]
    ext k
    change (a y*(((slow false y k:ℝ):ℂ)+Complex.I*((slow true y k:ℝ):ℂ))).im = _
    simp [trig,GlobalEmbedding.Continuation.actualTrigModulation,angle,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im,Complex.mul_re,Complex.mul_im,add_comm]
  have jetsLive (im : Bool) : ForcingJet (m+1) w «D».domain live (ν im) value := by
    have cost : max 0 C*(slowFee*max 0 «D».seed) + max 0 C*(slowFee*max 0 «D».seed) = value := by
      dsimp only [value,fee]; ring
    cases im
    · rw [←cost,funext realPart]
      exact ForcingJet.sub op liveIn (priced false false) (priced true true)
    · rw [←cost,funext imagPart]
      exact ForcingJet.add op liveIn (priced true false) (priced false true)
  have jets (im : Bool) : ForcingJet (m+1) w «D».domain «D».samples (ν im) value := by
    refine ⟨(jetsLive im).smooth,(jetsLive im).budget.1,(jetsLive im).budget.2.1,?_⟩
    intro k hk y hy
    by_cases h : y ∈ W.body
    · exact (jetsLive im).budget.2.2 k hk y ⟨hy,h⟩
    · have closed : IsClosed W.body := isClosed_closure
      have zero : ν im =ᶠ[𝓝 y] (fun _ ↦ (0 : Y)) := by
        filter_upwards [op.mem_nhds (sample hy),closed.compl_mem_nhds h] with z hz out
        obtain ⟨re,imag⟩ := mixedWordBody_exterior W.forcing hz out
        cases im <;> simp [ν,rhs,re,imag,metricRowCoefficient]
      rw [(zero.iteratedFDeriv ℝ k).eq_of_nhds]
      simpa using (jetsLive im).budget.2.1
  obtain ⟨mode,smoo,rs,isupp,germs,reading⟩ := Endpoint.charged_folded_normal_positions R E i «D»
    phase wave U U U 0 mask (m+1) native op inside sample compact buffer small geo areg
  have raw := native.folded_input op inside sample small
  have sub : W.body ⊆ «D».outerBody := mixedWordBody_subset W.forcing compact.isClosed raw.2.2.1
  exact placed_normal_component site e «D».domain «D».samples W.body op inside sample (sub.trans buffer) w m value
    a unit principal ν mode smoo rs isupp germs jets reading

#print axioms CriticalEmbedding.Endpoint.exists_priced_charged_double_normal_mode

end SampledPureReturn

section RegisteredMixedCenterPlacement

open MeasureTheory Metric GaussianPrimary IsManifold CriticalEmbedding.NewBatch09
open scoped Classical MeasureTheory BigOperators

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ}
  (Rᵣ : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
    (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
    (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x)
  (Eᵣ : ReachedGaussianPartition Rᵣ)

section CenterTube
open CriticalEmbedding.Phase1 Correction.IntegerCarriers Endpoint.PrimaryGaussianTransport
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

/-- Both physical bands fit in one material flight once the sampling
parameters have been chosen. The bound includes the growing cutoff. -/
theorem registered_center_tube_cap {stage : ℕ} (par : PhysicalFeedbackParameters n stage) :
    ∃ cap > (0 : ℝ), cap ≤ 1 ∧ ∀ a : ℝ, 0 < a → a ≤ cap →
      ∀ x : ℝ, x = blockExponent stage ∨ x = blockExponent stage + 2*par.β →
        Real.sqrt (a^x)*(2/a^par.β) ≤ 33*a^(blockExponent stage/2-blockExponent stage/640)/128 := by
  let e := blockExponent stage
  have gain : 0 < e/640-par.β := by
    dsimp only [e]
    linarith only [par.fine_width,blockExponent_pos stage]
  have paid := fixedSourceThreshold_spec (by norm_num : (0:ℝ) ≤ 256) gain (by norm_num : (0:ℝ) < 33)
  refine ⟨min 1 (fixedSourceThreshold 256 (e/640-par.β) 33),
    lt_min zero_lt_one paid.1,min_le_left _ _,?_⟩
  intro a ha small x band
  have one := small.trans (min_le_left _ _)
  have first := paid.2.2 a 1 ha (small.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl
    256 (by norm_num) le_rfl
  have absorb : a^(e/640-par.β)*256 ≤ 33 := by
    simpa only [mul_one,one_mul,pow_one] using first
  have split : a^(e/2-par.β) = a^(e/640-par.β)*a^(e/2-e/640) := by
    rw [← Real.rpow_add ha]
    congr 1
    ring
  have lower : e ≤ x := by
    rcases band with eq | eq <;> rw [eq] <;> dsimp only [e] <;> linarith only [par.beta_pos]
  calc
    _ ≤ Real.sqrt (a^e)*(2/a^par.β) := mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge ha one lower)) (by positivity)
    _ = 2*a^(e/2-par.β) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul ha.le,show e*(1/2:ℝ)=e/2 by ring,Real.rpow_sub ha]
      ring
    _ ≤ 33*a^(e/2-e/640)/128 := by
      rw [split]
      nlinarith only [mul_le_mul_of_nonneg_right absorb (Real.rpow_nonneg ha.le (e/2-e/640))]

/-- With a constant sampled at the center the physical tube is the whole
cutoff body, including the part outside the original amplitude support. -/
theorem registered_center_tube (χ : X → ℝ) (c : X) (d : {t : ℝ // 0 < t}) {t : ℝ}
    (ht : 0 < t) (cut : tsupport χ ⊆ Metric.closedBall 0 2) :
    primaryCutoffBody (fun y : X ↦ χ (t • y)) c d ⊆ Metric.closedBall c ((d:ℝ)*(2/t)) := by
  have sub : tsupport (fun y : X ↦ χ (t • y)) ⊆ (fun y : X ↦ t • y) ⁻¹' Metric.closedBall 0 2 := by
    apply closure_minimal _ (Metric.isClosed_closedBall.preimage (continuous_const.smul continuous_id))
    intro y hy
    exact cut (subset_tsupport χ (show χ (t • y) ≠ 0 from hy))
  rintro z ⟨y,hy,rfl⟩
  have raw : t*‖y‖ ≤ 2 := by
    have here : t • y ∈ Metric.closedBall (0:X) 2 := sub hy
    simpa only [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg ht.le] using here
  rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg d.2.le]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ ht).2 ((mul_comm _ _).le.trans raw)) d.2.le

/-- Multiplication by a constant preserves the cutoff bound for both fields. -/
theorem _root_.CriticalEmbedding.Convergence.FixedGaussianMaterial.center_weight_support
    {idx : Type*} [Fintype idx] {site : MixedPhysicalSite Key idx n M}
    (D₀ : FixedGaussianMaterial site) (c : ℝ) :
    tsupport (c • D₀.onManifold D₀.nativeReal) ∪ tsupport (c • D₀.onManifold D₀.nativeImag) ⊆
      D₀.chart.symm '' D₀.body := by
  have keep (f : M → Y) : tsupport (c • f) ⊆ tsupport f := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    change c • f x ≠ 0 at hx
    exact subset_tsupport _ (show f x ≠ 0 from fun eq ↦ hx (by rw [eq,smul_zero]))
  exact union_subset ((keep _).trans D₀.real_spec.2.1) ((keep _).trans D₀.imag_spec.2.1)

/-- The source label of each active mode is a distinct member of the
enlarged cluster around the actual observation. This also counts waves
whose center is in a live room but whose value is outside its support. -/
theorem ReachedGaussianPartition.center_weight_cover [DecidableEq L]
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (d step w : {s : ℝ // 0 < s})
    (spacing : (step:ℝ) = (d:ℝ)*site.amplitude^par.β)
    (flight : (d:ℝ)*(2/site.amplitude^par.β) ≤ (w:ℝ))
    (bumps : Eᵣ.PhysicalBumps Rᵣ w) (widths : ∀ x, Eᵣ.width x ≤ 16*(w:ℝ))
    (sheets slots : ℕ) (sheetBound : ∀ i : ↥Eᵣ.labels, (Rᵣ i.val).packet.count ≤ sheets)
    (W : QuarticWeight n M)
    (addr : Fin W.count → Σ i : ↥Eᵣ.labels, Eᵣ.chargedGridIndex Rᵣ i step × Fin slots)
    (unique : Function.Injective addr)
    (src : Fin W.count → FixedGaussianMaterial site)
    (same : ∀ a, (src a).source = owner (addr a).1.val)
    (center : ∀ a, (src a).center = physicalLatticeSite (step:ℝ) (addr a).2.1.2.val)
    (width : ∀ a, (src a).width = d)
    (cut : ∀ a, ∃ χ : X → ℝ, tsupport χ ⊆ Metric.closedBall 0 2 ∧
      (src a).cutoff = fun y : X ↦ χ (site.amplitude^par.β • y))
    (coeff : Fin W.count → ℝ)
    (real : ∀ a, W.realField a = coeff a • (src a).onManifold (src a).nativeReal)
    (imag : ∀ a, W.imagField a = coeff a • (src a).onManifold (src a).nativeImag)
    (ph : Key → M → ℝ) (wv : Key → ℝ) :
    let rate := primaryGridCountRate n (materialClusterRoomPrice (n:=n) M L * sheets * slots) 2 2
    ∃ cover : MixedPrimaryCover (site.withMaterialPhases ph wv)
        (⟨W,sampledPrimaryLabel⟩ : MixedPhysicalWeight Key n M),
      cover.countRate = rate.coefficient ∧ cover.loss = rate.loss*⟨par.β,par.beta_pos.le⟩ ∧
      cover.source = (fun a ↦ (src a).source) ∧ cover.body = (fun a ↦ (src a).body) := by
  classical
  intro rate
  let source := fun a ↦ (src a).source
  let body := fun a ↦ (src a).body
  let tags := materialClusterRoomPrice (n:=n) M L * sheets * slots
  let tau : ℝ≥0 := ⟨par.β,par.beta_pos.le⟩
  let halo := (d:ℝ)*(2/site.amplitude^par.β)
  have hp := Real.rpow_pos_of_pos site.positive par.β
  have positive : 0 ≤ halo := mul_nonneg d.2.le (div_nonneg (by norm_num) hp.le)
  have small (a : Fin W.count) : body a ⊆ Metric.closedBall (src a).center halo := by
    obtain ⟨χ,supp,eq⟩ := cut a
    change primaryCutoffBody (src a).cutoff (src a).center (src a).width ⊆ _
    rw [eq,width a]
    exact registered_center_tube χ _ d hp supp
  have held (a : Fin W.count) : tsupport (W.realField a) ∪ tsupport (W.imagField a) ⊆
      (site.chart (source a)).symm '' body a := by
    rw [real a,imag a]
    exact (src a).center_weight_support (coeff a)
  have ratio : halo/(step:ℝ) = 2*site.amplitude^(-(2:ℝ)*par.β) := by
    dsimp only [halo]
    rw [spacing,show -(2:ℝ)*par.β=(-par.β)+(-par.β) by ring,
      Real.rpow_add site.positive,Real.rpow_neg site.positive.le]
    field_simp [hp.ne',d.2.ne'] <;> ring
  let cover : MixedPrimaryCover (site.withMaterialPhases ph wv)
      (⟨W,sampledPrimaryLabel⟩ : MixedPhysicalWeight Key n M) := {
    source := source, body := body, primary := fun a ↦ Sum.inl a.val
    closed := fun a ↦ (src a).closedBody
    realBody := fun a ↦ subset_union_left.trans (held a)
    imagBody := fun a ↦ subset_union_right.trans (held a)
    label := fun a ↦ Or.inl rfl
    countRate := rate.coefficient, loss := rate.loss*tau
    count := by
      intro o z _
      let p := (site.chart o).symm z
      let origin := fun i ↦ (site.chart i) p
      let modes := activeIntegerPacketModes site.chart source body o z
      let layout := Σ i : ↥Eᵣ.labels, Eᵣ.chargedGridIndex Rᵣ i step × Fin slots
      let cluster : Finset layout := Finset.univ.filter (fun a ↦
        dist (physicalLatticeSite (step:ℝ) a.2.1.2.val) (origin (owner a.1.val)) ≤ halo)
      have included : modes.image addr ⊆ cluster := by
        intro v hv
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨y,hy,back⟩ : p ∈ (site.chart (source a)).symm '' body a := (Finset.mem_filter.mp ha).2
        have atY : origin (owner (addr a).1.val) = y := by
          change (site.chart (owner (addr a).1.val)) p = y
          rw [←same a,←back]
          exact (src a).chart.right_inv ((src a).target hy)
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        rw [←center a,atY,dist_comm]
        exact Metric.mem_closedBall.mp (small a hy)
      have card : modes.card ≤ cluster.card := by
        rw [← Finset.card_image_of_injective modes unique]
        exact Finset.card_le_card included
      have grid : (cluster.card:ℝ) ≤ (tags:ℝ)*(2*(halo/(step:ℝ))+5)^n :=
        Eᵣ.enlarged_cluster_grid_count Rᵣ w bumps widths sheets slots sheetBound step origin halo positive flight
      rw [ratio] at grid
      have raw := (Nat.cast_le.mpr card : (modes.card:ℝ) ≤ cluster.card).trans grid
      have paid := primaryGridCountRate_pays modes tags (2:ℝ≥0) 2 (δ:=site.δ)
        site.positive site.small par.beta_pos.le raw
      change (modes.card:ℝ) ≤ (rate.coefficient:ℝ)*site.amplitude^(-((rate.loss*tau:ℝ≥0):ℝ))
      simpa only [ForcingSeedRate.value,NNReal.coe_mul,Nat.cast_zero,mul_zero,zero_div,
        Real.rpow_zero,mul_one,neg_mul,neg_zero] using! paid.bound }
  exact ⟨cover,rfl,rfl,rfl,rfl⟩

private theorem center_slot_injective {Room : Type*} (Grid : Room → Type*)
    [∀ i, Fintype (Grid i)] (arity : ∀ i, Fin (Fintype.card (Grid i)) → ℕ)
    (slots : ℕ) (bound : ∀ i l, arity i l ≤ slots) :
    let layout := Σ j : (Σ i : Room, Fin (Fintype.card (Grid i))), Fin 1 × Fin (arity j.1 j.2)
    Function.Injective (fun a : layout ↦
      (⟨a.1.1,(Fintype.equivFin (Grid a.1.1)).symm a.1.2,
        ⟨a.2.2.val,a.2.2.isLt.trans_le (bound _ _)⟩⟩ : Σ i : Room, Grid i × Fin slots)) := by
  intro layout
  rintro ⟨⟨i,l⟩,u,j⟩ ⟨⟨i',l'⟩,u',j'⟩ eq
  have hi : i = i' := congrArg Sigma.fst eq
  subst i'
  have hl : (Fintype.equivFin (Grid i)).symm l = (Fintype.equivFin (Grid i)).symm l' :=
    congrArg Prod.fst (eq_of_heq (Sigma.mk.inj eq).2)
  have index := (Fintype.equivFin (Grid i)).symm.injective hl
  subst l'
  have hj : j.val = j'.val := congrArg (fun p : Σ a : Room, Grid a × Fin slots ↦ p.2.2.val) eq
  have angle : j = j' := Fin.ext hj
  have singleton : u = u' := Subsingleton.elim _ _
  subst j'
  subst u'
  rfl

/-- The center multiplier is applied once, inside the intensity. The two
quadratures are identical up to the same square-root factor. Their Hermitian
diagonal uses the square of the original chart amplitude at that center. -/
theorem ReachedGaussianPartition.center_grid_packet [DecidableEq L]
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (d step w : {s : ℝ // 0 < s})
    (spacing : (step:ℝ) = (d:ℝ)*site.amplitude^par.β)
    (flight : (d:ℝ)*(2/site.amplitude^par.β) ≤ (w:ℝ))
    (bumps : Eᵣ.PhysicalBumps Rᵣ w) (widths : ∀ x, Eᵣ.width x ≤ 16*(w:ℝ))
    (order sheets slots : ℕ) (sheetBound : ∀ i : ↥Eᵣ.labels, (Rᵣ i.val).packet.count ≤ sheets)
    (atoms : ∀ i : ↥Eᵣ.labels, Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i step)) →
      OriginalAngularAtoms (Eᵣ.gaussian Rᵣ order i).law₀)
    (slotBound : ∀ i l, (atoms i l).count ≤ slots)
    (source : ∀ i : ↥Eᵣ.labels, Eᵣ.chargedGridIndex Rᵣ i step →
      (Rᵣ i.val).packet.commonBody → FixedGaussianMaterial site)
    (ownerEq : ∀ i b θ, (source i b θ).source = owner i.val)
    (centerEq : ∀ i b θ, (source i b θ).center = physicalLatticeSite (step:ℝ) b.2.val)
    (widthEq : ∀ i b θ, (source i b θ).width = d)
    (cut : ∀ i b θ, ∃ χ : X → ℝ, tsupport χ ⊆ Metric.closedBall 0 2 ∧
      (source i b θ).cutoff = fun y : X ↦ χ (site.amplitude^par.β • y))
    (strength : ∀ i : ↥Eᵣ.labels, Fin (Rᵣ i.val).packet.count → X → ℝ) :
    let Grid := fun i : ↥Eᵣ.labels ↦ Eᵣ.chargedGridIndex Rᵣ i step
    let pick := fun i ↦ (Fintype.equivFin (Grid i)).symm
    let ctr := fun i l ↦ physicalLatticeSite (step:ℝ) (pick i l).2.val
    let amp := fun (i : ↥Eᵣ.labels) l ↦ materialChartPart (site.chart (owner i.val)) (Eᵣ.amplitude Rᵣ i) (ctr i l)
    let mass := fun (i : ↥Eᵣ.labels) l ↦ ((step:ℝ)/(d:ℝ))^n*((Rᵣ i.val).packet.density (pick i l).1:ℝ)*
      max 0 (strength i (pick i l).1 (ctr i l))*(amp i l)^2
    let family := fun i l ↦ FixedGaussianMaterial.family (source i (pick i l))
    let prim := fun i l ↦ (family i l).reweight (fun _ ↦ mass i l)
    let W := originalSiteLatticeWeight atoms prim (fun _ ↦ (d:ℝ)^2)
    let layout := Σ j : (Σ i : ↥Eᵣ.labels, Fin (Fintype.card (Grid i))), Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin W.count ≃ layout := (Fintype.equivFin layout).symm
    let src := fun a : Fin W.count ↦ source (enum a).1.1 (pick (enum a).1.1 (enum a).1.2)
      ((atoms (enum a).1.1 (enum a).1.2).point (enum a).2.2)
    let mag := fun a : Fin W.count ↦ Real.sqrt ((atoms (enum a).1.1 (enum a).1.2).weight (enum a).2.2) *
      Real.sqrt (mass (enum a).1.1 (enum a).1.2)
    let rate := primaryGridCountRate n (materialClusterRoomPrice (n:=n) M L * sheets * slots) 2 2
    W.mean = 0 ∧
    (∀ i l θ (e : OpenPartialHomeomorph M X) z u v,
      (prim i l).chartMean e θ z u v = mass i l * (family i l).chartMean e θ z u v) ∧
    (∀ a, 0 ≤ mag a ∧ W.wavelength a = ((src a).width:ℝ)^2 ∧
      W.realField a = mag a • (src a).onManifold (src a).nativeReal ∧
      W.imagField a = mag a • (src a).onManifold (src a).nativeImag) ∧
    ∀ (ph : Key → M → ℝ) (wv : Key → ℝ),
    ∃ cover : MixedPrimaryCover (site.withMaterialPhases ph wv)
        (⟨W,sampledPrimaryLabel⟩ : MixedPhysicalWeight Key n M),
      cover.countRate = rate.coefficient ∧ cover.loss = rate.loss*⟨par.β,par.beta_pos.le⟩ ∧
      cover.source = (fun a ↦ (src a).source) ∧ cover.body = (fun a ↦ (src a).body) := by
  classical
  intro Grid pick ctr amp mass family prim W layout enum src mag rate
  have nn (i : ↥Eᵣ.labels) (l : Fin (Fintype.card (Grid i))) : 0 ≤ mass i l :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg step.2.le d.2.le) _)
      ((Rᵣ i.val).packet.density (pick i l).1).2) (le_max_left _ _)) (sq_nonneg _)
  have fields (a : Fin W.count) : 0 ≤ mag a ∧ W.wavelength a = ((src a).width:ℝ)^2 ∧
      W.realField a = mag a • (src a).onManifold (src a).nativeReal ∧
      W.imagField a = mag a • (src a).onManifold (src a).nativeImag := by
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),?_,?_,?_⟩
    · dsimp only [src]
      rw [widthEq] <;> rfl
    · funext y
      change _ • (_ • _) = (_*_) • _
      rw [smul_smul]
    · funext y
      change _ • (_ • _) = (_*_) • _
      rw [smul_smul]
  refine ⟨rfl,?_,fields,?_⟩
  · intro i l θ e z u v
    change ((family i l).reweight (fun _ ↦ mass i l)).chartMean e θ z u v = _
    rw [(family i l).chartMean_reweight (fun _ ↦ mass i l) (fun _ ↦ nn i l) e θ z] <;> rfl
  intro ph wv
  let addr : Fin W.count → Σ i : ↥Eᵣ.labels, Grid i × Fin slots :=
    fun a ↦ ⟨(enum a).1.1,pick (enum a).1.1 (enum a).1.2,
      ⟨(enum a).2.2.val,(enum a).2.2.isLt.trans_le (slotBound _ _)⟩⟩
  have unique : Function.Injective addr :=
    (center_slot_injective Grid (fun i l ↦ (atoms i l).count) slots slotBound).comp enum.injective
  exact Eᵣ.center_weight_cover Rᵣ par d step w spacing flight bumps widths sheets slots sheetBound W
    addr unique src (fun _ ↦ ownerEq _ _ _) (fun _ ↦ centerEq _ _ _) (fun _ ↦ widthEq _ _ _)
    (fun _ ↦ cut _ _ _) mag (fun a ↦ (fields a).2.2.1) (fun a ↦ (fields a).2.2.2) ph wv

/-- A menu with the same physical plan can be sampled on the old
admission cap. The global family, the placed positions and the address
in the original angular law use the very same center. -/
theorem ReachedGaussianPartition.center_grid_sources
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (order : ℕ) (step : {s : ℝ // 0 < s})
    (B : ∀ i : ↥Eᵣ.labels, SpatialGaussianFamily (site:=site) (i:=owner i.val)
      (Eᵣ.cover Rᵣ i) (Fin (Rᵣ i.val).packet.count))
    (cap : ∀ i a, ((B i).plan a).tube.cap = ((Eᵣ.gaussian Rᵣ order i).plan a).tube.cap)
    (centers : ∀ i a, (B i).centers a = closure (Eᵣ.equation Rᵣ i).domain)
    (cut : ∀ i a, ((B i).menu a).cutoff = (Rᵣ i.val).ground.cut)
    (admitted : ∀ i a, Eᵣ.admitsBand Rᵣ order par x site.amplitude i a) :
    let d : {s : ℝ // 0 < s} := ⟨Real.sqrt (site.amplitude^x),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let Q := fun i ↦ powerGaussianFamily (B i) (2*par.β/x) (physical_band_radius par band).1
      (physical_band_radius par band).2.1
    let ctr := fun (i : ↥Eᵣ.labels) (b : Eᵣ.chargedGridIndex Rᵣ i step) ↦
      physicalLatticeSite (step:ℝ) b.2.val
    ∃ src : ∀ i : ↥Eᵣ.labels, Eᵣ.chargedGridIndex Rᵣ i step →
        (Rᵣ i.val).packet.commonBody → FixedGaussianMaterial site,
      (∀ i b θ, (src i b θ).source = owner i.val) ∧
      (∀ i b θ, (src i b θ).center = ctr i b) ∧
      (∀ i b θ, (src i b θ).width = d) ∧
      (∀ i b θ, ∃ χ : X → ℝ, tsupport χ ⊆ Metric.closedBall 0 2 ∧
        (src i b θ).cutoff = fun y : X ↦ χ (site.amplitude^par.β • y)) ∧
      (∀ i (b : Eᵣ.chargedGridIndex Rᵣ i step), ((Q i).plan b.1).family d (ctr i b) = FixedGaussianMaterial.family (src i b)) ∧
      (∀ i b θ, (src i b θ).frequency = (((B i).menu b.1).mark θ ((d:ℝ),ctr i b)).frequency) := by
  intro d Q ctr
  have good (i : ↥Eᵣ.labels) (a : Fin (Rᵣ i.val).packet.count) :
      (d:ℝ) ∈ Ioc (0:ℝ) ((Q i).plan a).cap := by
    refine ⟨d.2,?_⟩
    change (d:ℝ) ≤ powerPlanCap ((B i).plan a).tube.cap (2*par.β/x)
    rw [cap]
    exact ((Eᵣ.admitsBand_iff Rᵣ order par band site.positive i a).mp (admitted i a)).2
  have placed (i : ↥Eᵣ.labels) (b : Eᵣ.chargedGridIndex Rᵣ i step) :
      ctr i b ∈ ((Q i).plan b.1).tube.centerWindow := by
    apply ((Q i).plan b.1).tube.centers
    change ctr i b ∈ (B i).centers b.1
    rw [centers]
    apply subset_closure
    apply ((Eᵣ.buffer i.val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp b.2.property
  let src := fun (i : ↥Eᵣ.labels) (b : Eᵣ.chargedGridIndex Rᵣ i step) ↦
    ((Q i).plan b.1).selected (d:ℝ) (good i b.1) (ctr i b) (placed i b)
  refine ⟨src,fun _ _ _ ↦ rfl,fun _ _ _ ↦ rfl,fun _ _ _ ↦ rfl,?_,?_,fun _ _ _ ↦ rfl⟩
  · intro i b θ
    refine ⟨(Rᵣ i.val).ground.cut,(Rᵣ i.val).ground.cutSupport,?_⟩
    change (fun y : X ↦ ((B i).menu b.1).cutoff ((Q i).radius b.1 d • y)) = _
    have rad : (Q i).radius b.1 d = site.amplitude^par.β :=
      ((physical_band_radius par band).2.2 _ site.positive).1
    rw [rad,cut]
  · exact fun i b ↦ ((Q i).plan b.1).family_at (d:ℝ) (good i b.1) (ctr i b) (placed i b)

/-- One old signed row controls the center Hessian both on its closed
extension and at every point of the original chart. The angle supplied
to the transport is the whole material key. Only its own sheet is read. -/
theorem ReachedGaussianTarget.transport_damping
    (H₁ : ReachedGaussianTarget Rᵣ Eᵣ) (order j : ℕ) (C : ℝ)
    (i : ↥Eᵣ.labels) (a : Fin (Rᵣ i.val).packet.count) :
    let pack := (Rᵣ i.val).packet
    let row := H₁.coefficient Rᵣ Eᵣ order j C i a
    let Param := (v : Fin pack.count) → NativeMarkSource 96 (pack.arity v)
    let hess := fun p : Param × X ↦ (pack.original a).angular.hessian
      (p.2,(pack.original a).offset p.2 + pack.samplingRadius • p.1 a)
    ∀ {J : Type} [Fintype J] {K Ω : Set (Param × X)}
      (T : NativeMaterialBuffer K Ω) (_ : pack.commonBody ×ˢ row.compactCenters ⊆ K)
      (degree depth : ℕ)
      (table : J → Fin (criticalDim n) → (Param × X) × X → MvPolynomial (Fin n) ℂ)
      (grade : J → ℕ) (b weight : Param × X → ℝ) (ξ : Param × X → StrongDual ℝ X)
      (A : GrowingPrimaryMenu (Fin (Fintype.card (NativeFrozenSlot J n degree depth))) (ℝ × (Param × X)) n),
      A.mark = globalNativeTaylorMark depth degree T table Prod.snd grade b weight ξ hess →
      (∀ θ : Param, θ ∈ pack.commonBody → ∀ z ∈ row.compactCenters,
        (angularNativeMark T b A (θ,(0,z))).damping = (row.raw (θ,(0,z))).damping) ∧
      (∀ z ∈ (Eᵣ.equation Rᵣ i).domain, ∀ θ : pack.commonBody,
        (angularNativeMark T b A (θ.val,(0,z))).damping =
          (((Eᵣ.gaussian Rᵣ order i).menu a).mark θ (0,z)).damping) := by
  intro pack row Param hess J inst K Ω T within degree depth table grade b weight ξ A mark
  have read (θ : Param) (hθ : θ ∈ pack.commonBody) (z : X) (hz : z ∈ row.compactCenters) :
      (angularNativeMark T b A (θ,(0,z))).damping = (row.raw (θ,(0,z))).damping := by
    have hp : (θ,z) ∈ T.body := T.includes (within ⟨hθ,hz⟩)
    have raw := ((H₁.coefficient_original_parameters Rᵣ Eᵣ order j C i a).1 ⟨θ,hθ⟩ z hz 0).self_of_nhds
    change (A.mark (physicalMaterialKey T b (θ,(0,z)))).damping = _
    have eq := congrArg PolynomialMark.damping raw
    refine Eq.trans ?_ eq.symm
    rw [mark]
    simpa only [globalNativeTaylorMark,physicalMaterialKey,repeatGroundCoefficient,
      MaterialHaarRoom.sheetPolynomial,one_smul,materialHessianPart,hess,pack]
      using (T.extend_germ (materialHessianPart hess Complex.imCLM) hp).self_of_nhds
  refine ⟨read,?_⟩
  intro z hz θ
  exact (read θ.val θ.property z (row.contains hz)).trans
    (congrArg PolynomialMark.damping (row.marks (0,z) (row.centers z hz) θ))

open CriticalEmbedding.NewBatch06 in
open scoped Matrix MatrixOrder ComplexOrder in
/-- A single open set for all angles in the original material body and
all centers retained by the coefficient. The projection to a sheet is
taken only after fixing that full product of parameters. -/
theorem ReachedGaussianTarget.transport_angle_domain
    (H₁ : ReachedGaussianTarget Rᵣ Eᵣ) (order j : ℕ) (C : ℝ)
    (i : ↥Eᵣ.labels) (a : Fin (Rᵣ i.val).packet.count) :
    let P := (Rᵣ i.val).packet
    let row := H₁.coefficient Rᵣ Eᵣ order j C i a
    let Θ := (v : Fin P.count) → NativeMarkSource 96 (P.arity v)
    let sh := P.original a
    let key := fun p : Θ × X ↦ (p.2, sh.offset p.2 + P.samplingRadius • p.1 a)
    let K := P.commonBody ×ˢ row.compactCenters
    let V : Set (Θ × X) := Prod.snd ⁻¹' P.window
    let Ω := V ∩ key ⁻¹' sh.angular.guard
    let H := fun p ↦ sh.angular.hessian (key p)
    IsCompact K ∧ K ⊆ Ω ∧ IsOpen Ω ∧
      (∀ c l : Fin n, ContDiffOn ℝ ∞ (fun p ↦ H p c l) Ω) ∧
      ContDiffOn ℝ ∞ (fun p ↦ sh.frequency (key p)) Ω ∧
      (∀ p ∈ Ω, (H p).transpose = H p) ∧
      ∀ p ∈ Ω, (phaseImaginaryWeight (H p)).PosDef := by
  intro P row Θ sh key K V Ω H
  let pr : Θ →L[ℝ] NativeMarkSource 96 (P.arity a) := ContinuousLinearMap.proj a
  have sk : ContDiffOn ℝ ∞ key V :=
    contDiffOn_snd.prodMk ((sh.offsetSmooth.comp contDiffOn_snd (fun _ hp ↦ hp)).add
      ((pr.contDiff.comp contDiff_fst).contDiffOn.const_smul P.samplingRadius))
  have oV : IsOpen V := P.openWindow.preimage continuous_snd
  have sub : K ⊆ Ω := by
    rintro ⟨θ,z⟩ ⟨ht,hz⟩
    have zw := H₁.coefficient_compact_centers Rᵣ Eᵣ order j C i a hz
    exact ⟨zw,sh.inside z zw (P.key a ⟨θ,ht⟩)⟩
  have maps : MapsTo key Ω sh.angular.guard := fun _ hp ↦ hp.2
  have skl : ContDiffOn ℝ ∞ key Ω := sk.mono inter_subset_left
  have sH : ContDiffOn ℝ ∞ H Ω := sh.angular.smoothHessian.comp skl maps
  exact ⟨(Eᵣ.gaussian Rᵣ order i).compactAngle.prod row.compact, sub,
    sk.continuousOn.isOpen_inter_preimage oV sh.angular.isOpen_guard,
    fun c l ↦ contDiffOn_pi.mp (contDiffOn_pi.mp sH c) l,
    sh.angular.face.comp skl maps,
    fun p hp ↦ (sh.angular.physical _ hp.2).2.2.1,
    fun p hp ↦ (sh.angular.physical _ hp.2).2.2.2.2.1⟩

end CenterTube

/-- The two positive Gaussian moment tables serve every occupied solving cell.
Each mixed word reads its determinant on the same nodes that built the two
charged phase registers and their buffered covers. -/
theorem ReachedGaussianPartition.exists_registered_mixed_cell_draws [DecidableEq L] {I : Type*} [Fintype I] [DecidableEq I]
    (order p N sheets degree slots:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (x:Fin 2→ℝ) (band:∀t,x t=blockExponent stage ∨ x t=blockExponent stage+2*par.β)
    (step:Fin 2→{s:ℝ//0<s})
    (spacing:∀t,(step t:ℝ)=Real.sqrt (site.amplitude^(x t))*site.amplitude^par.β)
    (w:{s:ℝ//0<s})
    (widthEq:(w:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (within:∀t,Real.sqrt (site.amplitude^(x t))≤(w:ℝ))
    (bumps:Eᵣ.PhysicalBumps Rᵣ w) (wide:∀i:↥Eᵣ.labels,8*(w:ℝ)≤Eᵣ.width i.val)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.count≤sheets)
    (cut:∀i:↥Eᵣ.labels,(Rᵣ i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀t i a,Eᵣ.admitsBand Rᵣ order par (x t) site.amplitude i a)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1)
    (A δ fee tolerance:ℝ) (hA:1≤A) (hδ:0<δ) (feeNN:0≤fee) (tol:0<tolerance)
    (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o)
    (widths : ∀ i, Eᵣ.width i ≤ 16*(w:ℝ)) (reserve : ℝ≥0) (hr : 0 < reserve)
    (strata : ∀ i : ↥Eᵣ.labels, RadialMomentStrata (arity i) degree slots reserve) :
    let entry:=(exists_charged_lattice_reference_entry_with_span par A δ fee tolerance hA hδ feeNN tol).choose
    let e:=blockExponent stage
    let h₀:=site.amplitude
    let span:=(A+1)*(A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
    let halo:=span*h₀^(e/2-par.β)
    let b:{s:ℝ//0<s}:=⟨Real.sqrt (h₀^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d:=fun t:Fin 2=>(⟨Real.sqrt (h₀^(x t)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩:{s:ℝ//0<s})
    let Sites:=fun t:Fin 2=>Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)
    let Node:=Σt:Fin 2,Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)×Fin slots
    let center:=fun a:Node=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
    let zone:=chargedVisibleClusterZone site.chart (fun a:Node=>owner a.2.1.val) center
      (fun a:Node=>(Rᵣ a.2.1.val).packet.window) halo
    h₀ ≤ entry →
    let Θ:=fun a:Node=>radialMomentBody (arity a.2.1)
    let μ:=fun a:Node=>radialMomentHaar (arity a.2.1)
    let roomCap:=materialClusterRoomPrice (n:=n) M L
    let cap:=⌈∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/(step t:ℝ))+5)^n⌉₊
    ∀(basis:QuarticStratumTest Node→I→StrongDual ℝ X) (rows:QuarticStratumTest Node→I→S)
      (ratio:∀a,Θ a→ℝ) (freq:∀e:QuarticStratumTest Node,∀a,Θ a→StrongDual ℝ X)
      (wave:Node→ℝ) (fast:QuarticStratumTest Node→ℝ) (ordinary mixed:ℝ) (one two:ℝ≥0),
      (∀e a,Measurable (freq e a)) →
      (∀a,(μ a).real (spectralFailure (ratio a) ordinary)≤one) →
      (∀(s:Fin 4→Fin 3)(l:Fin 4→Node),(some s,l)∈registeredClusterTests zone→
        let e:QuarticStratumTest Node:=(some s,l)
        let m:=quarticOccurrenceWord s l
        let c:=fun i=>(m i:ℝ)*(fast e/wave i)
        ∃a∈m.support,∃b∈m.support,a≠b ∧ ∀shift:StrongDual ℝ X,
          ((μ a).prod (μ b)).real {x:Θ a×Θ b | |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (shift+c a • freq e a x.1+c b • freq e b x.2)).det|≤mixed}≤two) →
      Real.exp 1*((one:ℝ)/reserve+(two:ℝ)/(reserve:ℝ)^2)*
        ((4*(Fintype.card (Option (Fin 4→Fin 3))*cap^4):ℕ)+1:ℝ)<1 →
      ∃packets:∀t:Fin 2,∀v:Sites t,RadialFixedMomentPacket (arity v.1) degree slots,
        let draw:=fun a:Node=>(packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
        (∀a,a∈zone a→draw a∉spectralFailure (ratio a) ordinary) ∧
        ∀(other:Fin 2→(ℕ⊕ℕ)→M→ℝ) (later:Fin 2→(ℕ⊕ℕ)→ℝ),
      let index:=fun (t:Fin 2) (i:↥Eᵣ.labels)=>(Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i (step t))).symm
      let atoms:=fun t i l=>Eᵣ.radialSiteMomentAtoms Rᵣ order i (arity i) (selected i) (packets t ⟨i,index t i l⟩)
      let prim:=fun t i=>Eᵣ.chargedGridPrimary Rᵣ order p C par (band t) i (d t) (step t)
      let U:=fun t:Fin 2=>(⟨originalSiteLatticeWeight (atoms t) (prim t) (fun _=>(d t:ℝ)^2),
        sampledPrimaryLabel⟩:MixedPhysicalWeight (ℕ⊕ℕ) n M)
      let lay:=fun t:Fin 2=>Σp:(Σi:↥Eᵣ.labels,Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i (step t)))),
        Fin 1×Fin slots
      let room:=fun (t:Fin 2) (l:Fin (U t).weight.count)=>((Fintype.equivFin (lay t)).symm l).1.1
      let ticket:=fun a:Node=>Fintype.equivFin (lay a.1)
        ⟨⟨a.2.1,Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ a.2.1 (step a.1)) a.2.2.1⟩,0,a.2.2.2⟩
      ∃(src:∀t:Fin 2,Fin (U t).weight.count→FixedGaussianMaterial site)
        (cover:∀t:Fin 2,MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister (src t) (other t))
          (chargedWaveRegister (U t).weight.count (d t) (later t))) (U t)),
        (∀t,(cover t).countRate=(primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*slots) 2 2).coefficient ∧
          (cover t).loss=(primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*slots) 2 2).loss*
            ⟨par.β,par.beta_pos.le⟩ ∧ Eᵣ.ChargedBufferedLayout Rᵣ (cover t) (src t)
              (Eᵣ.chargedGridPhaseData Rᵣ order (step t) (d t) (atoms t)) (room t)) ∧
        ∀(origins:L→X) (o:L) (idx:Fin n→ℤ),
          (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
          2*materialGridRadius n b≤site.atlas.radius →
          let occupied:=Finset.univ.filter fun a:Node=>∃z∈nativeGridPaletteWindow site origins b o idx,
            (site.chart o).symm z∈(site.chart ((cover a.1).source (ticket a))).symm '' (cover a.1).body (ticket a)
          ∀m:Node→₀ℤ,m∈integerPrimaryWords occupied 4 → 2≤m.support.card →
            ∃sign:Fin 4→Fin 3,∃ℓ:Fin 4→Node,
              (some sign,ℓ)∈registeredClusterTests zone ∧ quarticOccurrenceWord sign ℓ=m ∧
              (∀j,ℓ j∈m.support) ∧
              let test : QuarticStratumTest Node := (some sign,ℓ)
              mixed < |(nativeRegisteredPencilMatrix tensor (basis test) (rows test)
                (∑ a∈m.support,((m a:ℝ)*(fast test/wave a)) • freq test a (draw a))).det| := by
  classical
  intro entry e h₀ span halo b d Sites Node center zone low Θ μ roomCap cap
    basis rows ratio freq wave fast ordinary mixed one two measurable singlePrice pairPrice dependency
  obtain ⟨hn,hw,layouts⟩ := Eᵣ.charged_visible_radial_cell_words Rᵣ order p N sheets degree slots C par
    x band step spacing w widthEq within bumps wide siteSmall sheetBound cut rate value positive early admitted
    arity selected A δ fee tolerance hA hδ feeNN tol compare carried low
  obtain ⟨packets,single,passed,_⟩ := Eᵣ.registered_visible_radial_moment_grids Rᵣ w bumps widths
    step degree slots sheets reserve sheetBound arity selected hr strata halo hn hw basis rows ratio freq
    wave fast ordinary mixed one two measurable singlePrice pairPrice dependency
  refine ⟨packets,single,?_⟩
  intro other later index atoms prim U lay room ticket
  obtain ⟨src,cover,layout,visible⟩ := layouts packets other later
  refine ⟨src,cover,layout,?_⟩
  intro origins o idx active observed occupied m hm multiple
  obtain ⟨sg,letters,tested,word,retained⟩ := (visible origins o idx active observed m hm).2 multiple
  refine ⟨sg,letters,tested,word,retained,?_⟩
  simpa only [word] using passed sg letters tested

#print axioms ReachedGaussianPartition.exists_registered_mixed_cell_draws

open Filter
private theorem registered_chart_reverse_comp
    (ob own : OpenPartialHomeomorph M X)
    (hb : ob ∈ IsManifold.maximalAtlas IM ∞ M) (ho : own ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ ob.target) (hx : ob.symm z ∈ own.source) :
    let f : X → X := (own : M → X) ∘ (ob.symm : X → M)
    let g : X → X := (ob : M → X) ∘ (own.symm : X → M)
    (fderiv ℝ f z).comp (fderiv ℝ g (f z)) = ContinuousLinearMap.id ℝ X := by
  intro f g
  let U := ob.target ∩ (ob.symm : X → M) ⁻¹' own.source
  let V := own.target ∩ (own.symm : X → M) ⁻¹' ob.source
  have hU : IsOpen U := ob.isOpen_inter_preimage_symm own.open_source
  have hV : IsOpen V := own.isOpen_inter_preimage_symm ob.open_source
  have inside : f z ∈ V := by
    refine ⟨own.map_source hx,?_⟩
    change own.symm (own (ob.symm z)) ∈ ob.source
    rw [own.left_inv hx]
    exact ob.map_target hz
  have gf : g (f z) = z := by
    change ob (own.symm (own (ob.symm z))) = z
    rw [own.left_inv hx,ob.right_inv hz]
  have smoothF : ContDiffOn ℝ ∞ f U := maximalTransition_contDiffOn ho hb
  have smoothG : ContDiffOn ℝ ∞ g V := maximalTransition_contDiffOn hb ho
  have df := (smoothF.contDiffAt (hU.mem_nhds (show z ∈ U from ⟨hz,hx⟩))).differentiableAt (by simp)
  have dg := (smoothG.contDiffAt (hV.mem_nhds inside)).differentiableAt (by simp)
  have pair : f ∘ g =ᶠ[𝓝 (f z)] id := by
    filter_upwards [hV.mem_nhds inside] with b h
    change own (ob.symm (ob (own.symm b))) = b
    rw [ob.left_inv h.2,own.right_inv h.1]
  have chain := fderiv_comp (f z) (show DifferentiableAt ℝ f (g (f z)) by simpa only [gf] using df) dg
  rw [gf] at chain
  exact chain.symm.trans (pair.fderiv_eq.trans (by simp only [fderiv_id]))

/-- Choose the chart constants before the packet centers. On every actual
overlap the bounded chart reading used by the mixed test is the full
cotangent pullback, including on the diagonal. -/
theorem exists_registered_mixed_chart_readings (atlas : BufferedScalarAtlas L n M)
    (windows : MixedPriceGeometry atlas) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (c : L → X) (s : {v : ℝ // 0 < v}), (s:ℝ) ≤ 1 →
      ∀ {Node : Type*} [DecidableEq Node] (label : Node → L) (center : Node → X),
      let chart := fun a ↦ atlas.nativeCharts c s (label a)
      ∃ coord : Node → Node → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X,
        let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
        let chartRead := fun a b ↦ if a=b then idv else
          if ‖(coord a b).symm.toContinuousLinearMap‖ ≤ B then coord a b else idv
        ∀ a b, center a ∈ (chart a).target →
          (chart a).symm (center a) ∈ windows.window (label b) ∩ windows.window (label a) →
          ‖(coord a b).symm.toContinuousLinearMap‖ ≤ B ∧
          ∀ ξ, chartRead a b ξ =
            ξ.comp (fderiv ℝ ((chart b : M → X) ∘ ((chart a).symm : X → M)) (center a)) := by
  classical
  obtain ⟨B,one,jets⟩ := compact_material_native_transition_price atlas.chart atlas.smoothChart
    windows.window (fun i ↦ (windows.closed i).isCompact) windows.inside 1
  refine ⟨B,one,?_⟩
  intro c s small Node dec label center chart
  let valid := fun a b ↦ center a ∈ (chart a).target ∧
    (chart a).symm (center a) ∈ windows.window (label b) ∩ windows.window (label a)
  let f := fun a b ↦ (chart b : M → X) ∘ ((chart a).symm : X → M)
  have maximal (a : Node) : chart a ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (atlas.smoothChart (label a)) (c (label a)) s
  have each (a b : Node) :
      ∃ e : StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X, valid a b →
        ‖e.symm.toContinuousLinearMap‖ ≤ B ∧ ∀ ξ, e ξ = ξ.comp (fderiv ℝ (f a b) (center a)) := by
    by_cases ok : valid a b
    · let z := center a
      let D₁ := fderiv ℝ (f a b) z
      let D₂ := fderiv ℝ (f b a) (f a b z)
      have visit : (chart a).symm z ∈ (chart b).source := windows.inside (label b) ok.2.1
      have target := (chart b).map_source visit
      have rootEq : (chart b).symm (f a b z) = (chart a).symm z := (chart b).left_inv visit
      have returnEq : f b a (f a b z) = z := by
        change chart a ((chart b).symm (f a b z)) = z
        rw [rootEq,(chart a).right_inv ok.1]
      have right : D₁.comp D₂ = ContinuousLinearMap.id ℝ X :=
        registered_chart_reverse_comp (chart a) (chart b) (maximal a) (maximal b) z ok.1 visit
      have left : D₂.comp D₁ = ContinuousLinearMap.id ℝ X := by
        have inside : (chart b).symm (f a b z) ∈ (chart a).source := by
          rw [rootEq]
          exact (chart a).map_target ok.1
        have ret := registered_chart_reverse_comp (chart b) (chart a) (maximal b) (maximal a)
          (f a b z) target inside
        change D₂.comp (fderiv ℝ (f a b) (f b a (f a b z))) = _ at ret
        rw [returnEq] at ret
        exact ret
      let push : StrongDual ℝ X →L[ℝ] StrongDual ℝ X := (ContinuousLinearMap.compL ℝ X X ℝ).flip D₁
      let pull : StrongDual ℝ X →L[ℝ] StrongDual ℝ X := (ContinuousLinearMap.compL ℝ X X ℝ).flip D₂
      let e : StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X :=
        { toLinearEquiv :=
            { toFun := push
              invFun := pull
              map_add' := map_add push
              map_smul' := map_smul push
              left_inv := fun ξ ↦ by
                ext v
                change ξ ((D₁.comp D₂) v) = ξ v
                rw [right]
                all_goals rfl
              right_inv := fun ξ ↦ by
                ext v
                change ξ ((D₂.comp D₁) v) = ξ v
                rw [left]
                all_goals rfl }
          continuous_toFun := push.continuous
          continuous_invFun := pull.continuous }
      have reverse := jets (label a) (label b) (c (label a)) (c (label b)) s small
        1 le_rfl le_rfl (f a b z) target
        (show (chart b).symm (f a b z) ∈ windows.window (label a) ∩ windows.window (label b) by
          rw [rootEq]
          exact ⟨ok.2.2,ok.2.1⟩)
      have hb : ‖D₂‖ ≤ B := by simpa only [norm_iteratedFDeriv_one,pow_one] using reverse
      refine ⟨e,fun _ ↦ ⟨?_,fun _ ↦ rfl⟩⟩
      apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans one)
      intro ξ
      exact (ξ.opNorm_comp_le D₂).trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg ξ)).trans_eq (mul_comm _ _))
    · exact ⟨ContinuousLinearEquiv.refl ℝ _,fun h ↦ (ok h).elim⟩
  choose coord works using each
  refine ⟨coord,?_⟩
  intro idv chartRead a b hz overlap
  obtain ⟨paid,read⟩ := works a b ⟨hz,overlap⟩
  refine ⟨paid,?_⟩
  intro ξ
  by_cases same : a=b
  · subst b
    have germ : f a a =ᶠ[𝓝 (center a)] id := by
      filter_upwards [(chart a).open_target.mem_nhds hz] with x hx
      exact (chart a).right_inv hx
    change chartRead a a ξ = ξ.comp (fderiv ℝ (f a a) (center a))
    rw [germ.fderiv_eq,fderiv_id]
    simp [chartRead,idv] <;> rfl
  · simpa only [chartRead,if_neg same,if_pos paid] using read ξ

#print axioms exists_registered_mixed_chart_readings

/-- At an observed grid center the actual signed word can be read in the
first letter's chart.  Only individual covector errors are pulled back.
The equality holds at *every* wavelength, including the coarse one. -/
theorem registered_observed_word_at_owner (atlas : BufferedScalarAtlas L n M)
    (windows : MixedPriceGeometry atlas) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (c : L → X) (s : {v : ℝ // 0 < v}), (s:ℝ) ≤ 1 →
      ∀ (o i : L) (z : X), z ∈ atlas.observationSet c s o →
      let obs := atlas.nativeCharts c s o
      let own := atlas.nativeCharts c s i
      let J := fderiv ℝ ((own : M → X) ∘ (obs.symm : X → M)) z
      obs.symm z ∈ windows.window i →
      ∀ {Letter : Type*} [DecidableEq Letter] (word : Letter →₀ ℤ) (waves : Letter → ℝ)
        (frozen actual : Letter → StrongDual ℝ X) (ε cap : ℝ), ε ≤ 1 →
        (∀ k ∈ word.support, ‖frozen k‖ ≤ cap) →
        (∀ k ∈ word.support, ‖actual k - (frozen k).comp J‖ ≤ ε/B) →
        ∃ nearby : Letter → StrongDual ℝ X,
          (∀ k ∈ word.support, ‖nearby k‖ ≤ cap+1) ∧
          (∀ k ∈ word.support, dist (frozen k) (nearby k) ≤ ε) ∧
          ∀ v : ℝ, (materialSignedReading word v waves nearby).comp J =
            materialSignedReading word v waves actual := by
  classical
  let cores : MixedPriceGeometry atlas :=
    ⟨fun i ↦ atlas.observationBody i ∪ windows.window i,
      fun i ↦ (atlas.compact_observationBody i).isClosed.union (windows.closed i),
      fun i ↦ union_subset (atlas.observationBody_subset_source i) (windows.inside i)⟩
  obtain ⟨B,one,ready⟩ := exists_registered_mixed_chart_readings atlas cores
  refine ⟨B,one,?_⟩
  intro c s small o i z seen obs own J visit Letter dec word waves frozen actual ε cap tiny bounded error
  have pos : 0 < B := zero_lt_one.trans_le one
  have target : z ∈ obs.target :=
    nativeOuterCutoff_support_in_chart (atlas.supportCutoff o) _ _ seen
  have nativeCut : c o+(s:ℝ) • z ∈ tsupport (atlas.cutoff o) := by
    change z ∈ tsupport (atlas.nativeCutoffs c s o) at seen
    rwa [nativeOuterCutoff_tsupport] at seen
  have observed : obs.symm z ∈ atlas.observationBody o := ⟨_,nativeCut,rfl⟩
  obtain ⟨coord,agree⟩ := ready c s small (fun a : L ↦ a) (fun _ ↦ z)
  obtain ⟨paid,reads⟩ := agree o i target ⟨Or.inr visit,Or.inl observed⟩
  let T := if o=i then ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X) else coord o i
  have read (ξ : StrongDual ℝ X) : T ξ = ξ.comp J := by
    have readsξ := reads ξ
    change (if o=i then ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X) else
      if ‖(coord o i).symm.toContinuousLinearMap‖ ≤ B then coord o i else
        ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)) ξ = ξ.comp J at readsξ
    rw [if_pos paid] at readsξ
    exact readsξ
  have inverse : ‖T.symm.toContinuousLinearMap‖ ≤ B := by
    dsimp only [T]
    split
    · exact (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=StrongDual ℝ X)).trans one
    · exact paid
  let nearby := fun k ↦ T.symm (actual k)
  have drift (k) (hk : k ∈ word.support) : dist (frozen k) (nearby k) ≤ ε := by
    rw [dist_comm,dist_eq_norm]
    have paidError : ‖actual k - T (frozen k)‖ ≤ ε/B := by
      rw [read]
      exact error k hk
    have difference : T.symm (actual k - T (frozen k)) = nearby k - frozen k := by
      rw [map_sub,T.symm_apply_apply]
    rw [← difference]
    apply (T.symm.toContinuousLinearMap.le_opNorm _).trans
    exact (mul_le_mul inverse paidError (norm_nonneg _) pos.le).trans_eq (by field_simp)
  refine ⟨nearby,?_,drift,?_⟩
  · intro k hk
    calc
      ‖nearby k‖ = ‖frozen k + (nearby k - frozen k)‖ := by rw [add_comm,sub_add_cancel]
      _ ≤ ‖frozen k‖ + ‖nearby k - frozen k‖ := norm_add_le (frozen k) (nearby k - frozen k)
      _ ≤ cap+1 := add_le_add (bounded k hk) (by
        rw [← dist_eq_norm,dist_comm]
        exact (drift k hk).trans tiny)
  · intro v
    rw [← read]
    simp only [materialSignedReading,map_sum,map_smul,nearby,T.apply_symm_apply]

#print axioms registered_observed_word_at_owner

/-- Passing to a common wavelength scales all rows of the same installed
matrix. No bound on the unscaled coarse covector is needed. -/
private theorem registered_grid_det_smul
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X) (B : S →L[ℝ] CriticalEmbedding.E h)
    (frame : B.ker ≃ₗᵢ[ℝ] X) (ξ : StrongDual ℝ X) {t : ℝ} (ht : 0 < t) :
    |(materialGridCenterMatrix j dual basis B frame (t • ξ)).det| =
      t^n * |(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  have scale : materialGridCenterMatrix j dual basis B frame (t • ξ) =
      t • materialGridCenterMatrix j dual basis B frame ξ := by
    rw [materialGridCenterMatrix_registered,materialGridCenterMatrix_registered]
    ext i k
    rfl
  rw [scale,Matrix.det_smul,Fintype.card_fin,smul_eq_mul,abs_mul,abs_of_pos (pow_pos ht n)]

/-- The atlas and the covector cap alone fix both determinant fees.
The owner, partition, scale and state may be chosen afterwards. -/
theorem purchased_grid_det_before_partition [DecidableEq L]
    (atlas:BufferedScalarAtlas L n M) (windows:MixedPriceGeometry atlas)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X) (cap:ℝ) :
    ∃ chartFee:ℝ, 1≤chartFee ∧ ∃ rowFee:ℝ, 1≤rowFee ∧
    ∀ {site : MixedPhysicalSite Key L n M}, site.atlas = atlas → site.window = windows.window →
    ∀ {h : ℕ} {owner : M → L} {H : L → Type*} {r : ℝ} {metric : S ≃L[ℝ] StrongDual ℝ S}
      (Rᵣ : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
        (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x)
      (Eᵣ : ReachedGaussianPartition Rᵣ),
    ∀ {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (ph:(ℕ⊕ℕ)→M→ℝ) (wv:(ℕ⊕ℕ)→ℝ)
      (cover:MixedPrimaryCover (site.withMaterialPhases ph wv) U) (src:Fin U.weight.count→FixedGaussianMaterial site)
      (geometry:Fin U.weight.count→L×X×StrongDual ℝ X) (room:Fin U.weight.count→↥Eᵣ.labels),
      Eᵣ.ChargedBufferedLayout Rᵣ cover src geometry room →
    ∀ (w:{s:ℝ//0<s}), Eᵣ.PhysicalBumps Rᵣ w → (∀i:↥Eᵣ.labels,8*(w:ℝ)≤Eᵣ.width i.val) →
    ∀ (δ A:ℝ), 1≤A → ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A →
      (∀o:L,tsupport (site.atlas.part o)⊆site.window o) →
    ∀ (origins:L→X) (b:{s:ℝ//0<s}) (o:L) (idx:Fin n→ℤ),
      let diameter:=(2*(n+1:ℝ))*(b:ℝ)
      (site.scale:ℝ)*diameter≤δ → A*diameter≤4*(w:ℝ) →
    ∀ (a:Fin U.weight.count), (∃z∈nativeGridPaletteWindow site origins b o idx,
      (site.chart o).symm z∈(site.chart (cover.source a)).symm '' cover.body a) →
      (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
      2*materialGridRadius n b≤site.atlas.radius →
      let i:=room a
      let own:=site.chart (owner i.val)
      let obs:=site.chart o
      let back:X→X:=(own:M→X) ∘ (obs.symm:X→M)
      let N:=(Rᵣ i.val).normal
      let y:=(src a).center
      let z:=nativeGridCenter (origins o) b idx
      let row:=physicalMaterialShapeRow tensor site.slope (site.G ∘ (obs.symm:X→M)) (N.frame ∘ back)
        (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) z
      y∈Metric.closedBall (Rᵣ i.val).center (Eᵣ.width i.val) →
    ∀ (cut t R₀ K:ℝ) (J:ℕ), cover.body a⊆Metric.closedBall y cut → 0<t →
      PurchasedNormalRowBounds N metric J (Rᵣ i.val).packet.window t R₀ K →
      let motion:=K*(R₀*(A*diameter+cut))
      motion≤1 → ∀ (oldBasis:(N.row y).ker ≃ₗᵢ[ℝ] X) (gridBasis:row.ker ≃ₗᵢ[ℝ] X)
        (ξ η:StrongDual ℝ X), ‖ξ‖≤cap → ‖η‖≤cap → ∀ Δ:ℝ,
      rowFee*(chartFee*(2*Δ)+motion+‖ξ-η‖) ≤
        |(materialGridCenterMatrix tensor dual basis (N.row y) oldBasis ξ).det| →
      2*Δ ≤ |(materialGridCenterMatrix tensor dual basis row gridBasis (η.comp (fderiv ℝ back z))).det| := by
  let cores (i:L) := atlas.observationBody i ∪ windows.window i
  have compact (i:L) : IsCompact (cores i) :=
    (atlas.compact_observationBody i).union (windows.closed i).isCompact
  have inside (i:L) : cores i ⊆ (atlas.chart i).source :=
    union_subset (atlas.observationBody_subset_source i) (windows.inside i)
  obtain ⟨A₀,_,jets⟩ := compact_material_native_transition_price atlas.chart atlas.smoothChart
    cores compact inside 1
  obtain ⟨U₀,hU,V₀,hV,transfer⟩:=purchased_grid_det_from_owner_reference (M:=M) tensor dual basis A₀ cap
  refine ⟨U₀,hU,V₀,hV,?_⟩
  intro site hatlas hw h owner H r metric R E₀
  subst atlas
  obtain ⟨win,closed,sourceWin⟩ := windows
  change site.window = win at hw
  subst win
  intro U ph wv cover src geometry room layout w bumps wide δ A hA compare carried origins b o idx diameter
    collar mesh a hit occupied seen i own obs back N y z row start cut t R₀ K J body ht prices motion small
    oldBasis gridBasis ξ η cap₁ cap₂ Δ gap
  have resident:z∈Metric.closedBall z (materialGridRadius n b):=Metric.mem_closedBall_self (materialGridRadius_pos n b).le
  obtain ⟨source,srcBody,_⟩:=E₀.charged_buffered_closed_ball_letter R ph wv cover src geometry room layout
    w bumps wide δ A hA compare carried origins b o idx collar mesh a hit occupied seen z resident
  obtain ⟨sourceEq,bodyEq,_⟩:=layout.2 a
  have inChart:obs.symm z∈own.source:=by simpa only [FixedGaussianMaterial.chart,sourceEq,own,i] using source
  have finish:back z∈Metric.closedBall (R i.val).center (E₀.width i.val):=by
    simpa only [bodyEq,FixedGaussianMaterial.chart,sourceEq,back,own,i,Function.comp_apply] using srcBody
  let interior:=(R i.val).packet.window
  have roomIn:Metric.closedBall (R i.val).center (E₀.width i.val)⊆interior:=fun q hq ↦
    (R i.val).subset (((E₀.buffer i.val).2 hq).1)
  have domain:interior⊆N.domain:=(R i.val).packet.inDomain
  have distance:=E₀.charged_buffered_closed_ball_lattice_distance R ph wv cover src geometry room layout
    w bumps wide δ A hA compare carried origins b o idx collar mesh a hit occupied seen z resident cut body
  have bounded:‖back z-y‖≤A*diameter+cut:=by
    simpa only [FixedGaussianMaterial.chart,sourceEq,back,own,i,y,dist_eq_norm,Function.comp_apply] using distance
  have visit:obs.symm z∈site.window (owner i.val):=by
    have temp:= (interior_subset ((R i.val).source (subset_closure (((E₀.buffer i.val).2 finish).1)))).2
    simpa only [back,own,Function.comp_apply,own.left_inv inChart] using temp
  have visible:z∈site.obs o:=physicalGrid_closedBall_observed site origins b o idx occupied seen resident
  have target:z∈obs.target:=nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ visible
  have nativeCut : site.center o+(site.scale:ℝ) • z ∈ tsupport (site.atlas.cutoff o) := by
    change z ∈ tsupport (site.atlas.nativeCutoffs site.center site.scale o) at visible
    rwa [nativeOuterCutoff_tsupport] at visible
  have observed : obs.symm z ∈ site.atlas.observationBody o := ⟨_,nativeCut,rfl⟩
  have commonO : obs.symm z ∈ cores o := Or.inl observed
  have commonI : obs.symm z ∈ cores (owner i.val) := Or.inr visit
  have forward : ‖fderiv ℝ back z‖ ≤ A₀ := by
    simpa only [norm_iteratedFDeriv_one,pow_one] using
      jets (owner i.val) o (site.center (owner i.val)) (site.center o) site.scale site.smallScale
        1 le_rfl le_rfl z target ⟨commonI,commonO⟩
  have reverse := jets o (owner i.val) (site.center o) (site.center (owner i.val)) site.scale
    site.smallScale 1 le_rfl le_rfl (back z) (own.map_source inChart)
    (show own.symm (back z) ∈ cores o ∩ cores (owner i.val) by
      change own.symm (own (obs.symm z)) ∈ _
      rw [own.left_inv inChart]
      exact ⟨commonO,commonI⟩)
  have inverse : ‖fderiv ℝ ((obs:M→X) ∘ (own.symm:X→M)) (back z)‖ ≤ A₀ := by
    simpa only [norm_iteratedFDeriv_one,pow_one] using reverse
  have maximal (l:L) : site.chart l ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart l) (site.center l) site.scale
  have smooth:ContMDiff IM 𝓘(ℝ,Y) ∞ site.G:=
    (show ContDiff ℝ ∞ (fun u:Y=>(site.scale:ℝ)⁻¹ • u) from contDiff_id.const_smul _).contMDiff.comp site.smooth
  let Nd:=E₀.collarEquation R i
  have lower:0≤R₀:=(prices.unweighted_first ht roomIn).1
  have kNN:0≤K:=(norm_nonneg _).trans (prices.section_at (roomIn finish)).2
  have move:K*(R₀*‖back z-y‖)≤motion:=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bounded lower) kNN
  have read:=transfer site.G smooth obs own (maximal o)
    (maximal (owner i.val)) h site.slope Nd (R i.val).tensor_eq metric
    J _ t R₀ K ht prices (R i.val).center (E₀.width i.val) roomIn (roomIn.trans domain)
    y start z target inChart finish forward inverse (move.trans small) oldBasis gridBasis ξ η cap₁ cap₂ Δ
  apply read
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl move) le_rfl) (zero_le_one.trans hV)).trans gap

#print axioms purchased_grid_det_before_partition

#print axioms purchased_grid_det_before_partition

/-- Prepay the uniform coarse determinant gain while the partition and the
material amplitude are still free. -/
theorem registered_coarse_grid_det_before_partition [DecidableEq L]
    (atlas : BufferedScalarAtlas L n M) (windows : MixedPriceGeometry atlas)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    (cap : ℝ) (hcap : 0 ≤ cap) :
    ∃ gain : ℝ, 1 ≤ gain ∧
    ∀ {site : MixedPhysicalSite Key L n M}, site.atlas = atlas → site.window = windows.window →
    ∀ {h : ℕ} {owner : M → L} {H : L → Type*} {r : ℝ} {metric : S ≃L[ℝ] StrongDual ℝ S}
      (Rᵣ : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
        (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x)
      (Eᵣ : ReachedGaussianPartition Rᵣ),
    ∀ {stage : ℕ} (par : PhysicalFeedbackParameters n stage),
    ∀ {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (ph:(ℕ⊕ℕ)→M→ℝ) (wv:(ℕ⊕ℕ)→ℝ)
      (cover:MixedPrimaryCover (site.withMaterialPhases ph wv) U) (src:Fin U.weight.count→FixedGaussianMaterial site)
      (geometry:Fin U.weight.count→L×X×StrongDual ℝ X) (room:Fin U.weight.count→↥Eᵣ.labels),
      Eᵣ.ChargedBufferedLayout Rᵣ cover src geometry room →
    ∀ (w:{s:ℝ//0<s}), Eᵣ.PhysicalBumps Rᵣ w → (∀i:↥Eᵣ.labels,8*(w:ℝ)≤Eᵣ.width i.val) →
    ∀ (δ A:ℝ), 1≤A → ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A →
      (∀o:L,tsupport (site.atlas.part o)⊆site.window o) →
    ∀ (origins:L→X) (b:{s:ℝ//0<s}) (o:L) (idx:Fin n→ℤ),
      let diameter:=(2*(n+1:ℝ))*(b:ℝ)
      (site.scale:ℝ)*diameter≤δ → A*diameter≤4*(w:ℝ) →
    ∀ (a:Fin U.weight.count), (∃z∈nativeGridPaletteWindow site origins b o idx,
      (site.chart o).symm z∈(site.chart (cover.source a)).symm '' cover.body a) →
      (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
      2*materialGridRadius n b≤site.atlas.radius →
      let i:=room a
      let own:=site.chart (owner i.val)
      let obs:=site.chart o
      let back:X→X:=(own:M→X) ∘ (obs.symm:X→M)
      let N:=(Rᵣ i.val).normal
      let y:=(src a).center
      let z:=nativeGridCenter (origins o) b idx
      let row:=physicalMaterialShapeRow tensor site.slope (site.G ∘ (obs.symm:X→M)) (N.frame ∘ back)
        (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) z
      y∈Metric.closedBall (Rᵣ i.val).center (Eᵣ.width i.val) →
    ∀ (cut t R₀ K:ℝ) (J:ℕ), cover.body a⊆Metric.closedBall y cut → 0<t →
      PurchasedNormalRowBounds N metric J (Rᵣ i.val).packet.window t R₀ K →
      let motion:=K*(R₀*(A*diameter+cut))
      motion ≤ site.amplitude^par.detLoss → ∀ (oldBasis:(N.row y).ker ≃ₗᵢ[ℝ] X) (gridBasis:row.ker ≃ₗᵢ[ℝ] X)
        {Letter : Type*} [DecidableEq Letter] (word : Letter →₀ ℤ) (waves : Letter → ℝ)
        (frozen nearby : Letter → StrongDual ℝ X),
      let coarse := site.amplitude^(blockExponent stage)
      let fine := site.amplitude^(blockExponent stage+2*par.β)
      (∑ k ∈ word.support, |(word k:ℝ)|) ≤ 4 →
      (∀ k ∈ word.support, fine ≤ waves k) →
      (∀ k ∈ word.support, ‖frozen k‖ ≤ cap) →
      (∀ k ∈ word.support, ‖nearby k‖ ≤ cap) →
      (∀ k ∈ word.support, dist (frozen k) (nearby k) ≤ site.amplitude^par.detLoss/4) →
      gain*site.amplitude^par.η ≤ |(materialGridCenterMatrix tensor dual basis (N.row y) oldBasis
        (materialSignedReading word coarse waves frozen)).det| →
      site.amplitude^par.η ≤ |(materialGridCenterMatrix tensor dual basis row gridBasis
        ((materialSignedReading word coarse waves nearby).comp (fderiv ℝ back z))).det| := by
  obtain ⟨chartFee,hc,rowFee,hr,transfer⟩ :=
    purchased_grid_det_before_partition atlas windows tensor dual basis (4*cap)
  have hr₀ := zero_le_one.trans hr
  refine ⟨rowFee*(chartFee+2),hr.trans (le_mul_of_one_le_right hr₀ (by linarith only [hc])),?_⟩
  intro site hatlas hw h owner H r metric Rᵣ Eᵣ
  intro stage par U ph wv cover src geometry room layout w bumps wide δ A hA compare carried
    origins b o idx diameter collar mesh a hit occupied seen i own obs back N y z row start cut t R₀ K J
    body ht prices motion move oldBasis gridBasis Letter dec word waves frozen nearby coarse fine mass
    fastest cap₁ cap₂ variation old
  let reserve := site.amplitude^par.detLoss
  let ratio := site.amplitude^(2*par.β)
  have cp : 0 < coarse := Real.rpow_pos_of_pos site.positive _
  have fp : 0 < fine := Real.rpow_pos_of_pos site.positive _
  have rp : 0 < ratio := Real.rpow_pos_of_pos site.positive _
  have pos : 0 < reserve := Real.rpow_pos_of_pos site.positive _
  have small : reserve ≤ 1 :=
    Real.rpow_le_one site.positive.le site.small
      (add_nonneg par.eta_pos.le (mul_nonneg (by positivity) par.beta_pos.le))
  have scale : fine/coarse = ratio := by
    dsimp only [fine,coarse,ratio]
    rw [Real.rpow_add site.positive]
    field_simp [(Real.rpow_pos_of_pos site.positive (blockExponent stage)).ne']
  have power : reserve = ratio^n*site.amplitude^par.η := by
    dsimp only [reserve,ratio,PhysicalFeedbackParameters.detLoss]
    rw [← Real.rpow_mul_natCast site.positive.le,← Real.rpow_add site.positive]
    congr 1 <;> ring
  let ξ := materialSignedReading word fine waves frozen
  let η := materialSignedReading word fine waves nearby
  have drift : ‖ξ-η‖ ≤ reserve := by
    rw [← dist_eq_norm]
    exact (materialSignedReading_dist word fine fp waves frozen nearby (ε:=reserve/4) (div_nonneg pos.le (by norm_num))
      variation fastest mass).trans_eq (by change 4*(reserve/4) = reserve; ring)
  have source : rowFee*(chartFee*(2*(reserve/2))+motion+‖ξ-η‖) ≤
      |(materialGridCenterMatrix tensor dual basis (N.row y) oldBasis ξ).det| := by
    have changeUnit : ξ = ratio • materialSignedReading word coarse waves frozen := by
      rw [← scale]
      exact materialSignedReading_change_units word cp.ne' fine waves frozen
    calc
      _ ≤ rowFee*(chartFee*(2*(reserve/2))+reserve+reserve) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl move) drift) hr₀
      _ = ratio^n * (rowFee*(chartFee+2)*site.amplitude^par.η) := by rw [power]; ring
      _ ≤ ratio^n * |(materialGridCenterMatrix tensor dual basis (N.row y) oldBasis
          (materialSignedReading word coarse waves frozen)).det| :=
        mul_le_mul_of_nonneg_left old (pow_nonneg rp.le _)
      _ = _ := by rw [changeUnit,registered_grid_det_smul _ _ _ _ _ _ rp]
  have result := transfer (site:=site) hatlas hw Rᵣ Eᵣ ph wv cover src geometry room layout w bumps wide δ A hA compare carried
    origins b o idx collar mesh a hit occupied seen start cut t R₀ K J body ht prices (move.trans small)
    oldBasis gridBasis ξ η
    (materialSignedReading_norm word fine fp waves frozen hcap cap₁ fastest mass)
    (materialSignedReading_norm word fine fp waves nearby hcap cap₂ fastest mass) (reserve/2) source
  have pull : η.comp (fderiv ℝ back z) =
      ratio • ((materialSignedReading word coarse waves nearby).comp (fderiv ℝ back z)) := by
    dsimp only [η]
    rw [materialSignedReading_change_units word cp.ne' fine waves nearby,scale]
    all_goals rfl
  have finalBound : reserve ≤ |(materialGridCenterMatrix tensor dual basis row gridBasis
      (η.comp (fderiv ℝ back z))).det| := by
    exact (show reserve = 2*(reserve/2) by ring).le.trans result
  rw [power,pull,registered_grid_det_smul _ _ _ _ _ _ rp] at finalBound
  exact le_of_not_gt fun bad ↦ (not_lt_of_ge finalBound) (mul_lt_mul_of_pos_left bad (pow_pos rp n))

#print axioms registered_coarse_grid_det_before_partition

/-- Choose the gain before the cells and draws. Compare both signed sums
at the fine wavelength, even when this particular word has no fine letter.
The exact determinant factor then cancels on the receiving chart. -/
theorem ReachedGaussianPartition.registered_coarse_grid_det [DecidableEq L]
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    (cap : ℝ) (hcap : 0 ≤ cap) :
    ∃ gain : ℝ, 1 ≤ gain ∧ ∀ {stage : ℕ} (par : PhysicalFeedbackParameters n stage),
    ∀ {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (ph:(ℕ⊕ℕ)→M→ℝ) (wv:(ℕ⊕ℕ)→ℝ)
      (cover:MixedPrimaryCover (site.withMaterialPhases ph wv) U) (src:Fin U.weight.count→FixedGaussianMaterial site)
      (geometry:Fin U.weight.count→L×X×StrongDual ℝ X) (room:Fin U.weight.count→↥Eᵣ.labels),
      Eᵣ.ChargedBufferedLayout Rᵣ cover src geometry room →
    ∀ (w:{s:ℝ//0<s}), Eᵣ.PhysicalBumps Rᵣ w → (∀i:↥Eᵣ.labels,8*(w:ℝ)≤Eᵣ.width i.val) →
    ∀ (δ A:ℝ), 1≤A → ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A →
      (∀o:L,tsupport (site.atlas.part o)⊆site.window o) →
    ∀ (origins:L→X) (b:{s:ℝ//0<s}) (o:L) (idx:Fin n→ℤ),
      let diameter:=(2*(n+1:ℝ))*(b:ℝ)
      (site.scale:ℝ)*diameter≤δ → A*diameter≤4*(w:ℝ) →
    ∀ (a:Fin U.weight.count), (∃z∈nativeGridPaletteWindow site origins b o idx,
      (site.chart o).symm z∈(site.chart (cover.source a)).symm '' cover.body a) →
      (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
      2*materialGridRadius n b≤site.atlas.radius →
      let i:=room a
      let own:=site.chart (owner i.val)
      let obs:=site.chart o
      let back:X→X:=(own:M→X) ∘ (obs.symm:X→M)
      let N:=(Rᵣ i.val).normal
      let y:=(src a).center
      let z:=nativeGridCenter (origins o) b idx
      let row:=physicalMaterialShapeRow tensor site.slope (site.G ∘ (obs.symm:X→M)) (N.frame ∘ back)
        (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) z
      y∈Metric.closedBall (Rᵣ i.val).center (Eᵣ.width i.val) →
    ∀ (cut t R₀ K:ℝ) (J:ℕ), cover.body a⊆Metric.closedBall y cut → 0<t →
      PurchasedNormalRowBounds N metric J (Rᵣ i.val).packet.window t R₀ K →
      let motion:=K*(R₀*(A*diameter+cut))
      motion ≤ site.amplitude^par.detLoss → ∀ (oldBasis:(N.row y).ker ≃ₗᵢ[ℝ] X) (gridBasis:row.ker ≃ₗᵢ[ℝ] X)
        {Letter : Type*} [DecidableEq Letter] (word : Letter →₀ ℤ) (waves : Letter → ℝ)
        (frozen nearby : Letter → StrongDual ℝ X),
      let coarse := site.amplitude^(blockExponent stage)
      let fine := site.amplitude^(blockExponent stage+2*par.β)
      (∑ k ∈ word.support, |(word k:ℝ)|) ≤ 4 →
      (∀ k ∈ word.support, fine ≤ waves k) →
      (∀ k ∈ word.support, ‖frozen k‖ ≤ cap) →
      (∀ k ∈ word.support, ‖nearby k‖ ≤ cap) →
      (∀ k ∈ word.support, dist (frozen k) (nearby k) ≤ site.amplitude^par.detLoss/4) →
      gain*site.amplitude^par.η ≤ |(materialGridCenterMatrix tensor dual basis (N.row y) oldBasis
        (materialSignedReading word coarse waves frozen)).det| →
      site.amplitude^par.η ≤ |(materialGridCenterMatrix tensor dual basis row gridBasis
        ((materialSignedReading word coarse waves nearby).comp (fderiv ℝ back z))).det| := by
  obtain ⟨gain,hg,paid⟩ := registered_coarse_grid_det_before_partition site.atlas
    ⟨site.window,site.closed,site.inside⟩ tensor dual basis cap hcap
  exact ⟨gain,hg,paid (site:=site) rfl rfl Rᵣ Eᵣ⟩

#print axioms ReachedGaussianPartition.registered_coarse_grid_det

open Module GlobalEmbedding.Upgrade CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01
  CriticalEmbedding.NewBatch06 in
/-- Split the actual receiving row into the held coordinates and the
remaining normal coordinates. Both maps are computed from that same
row. The choice is local to this observation, whereas the cotangent
basis is fixed before the grid is generated. -/
theorem registered_cell_pencil_rows (hn : fixedDimensionThreshold ≤ n)
    (b : Module.Basis (Fin n) ℝ X) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (C : S →L[ℝ] CriticalEmbedding.E h) (onto : Function.Surjective C)
    (coordinates : C.ker ≃ₗᵢ[ℝ] X) :
    ∃ (held : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
      (residual : PencilStressCoordinates n →ₗ[ℝ] CriticalEmbedding.E (n-1)),
      ∃ rows : InstalledPencilRows j C (terminalCovectorBasis b) held residual,
        rows.source = registeredStressCoordinates b j ∧ rows.heldTensorEntries := by
  classical
  let src := registeredStressCoordinates b j
  have count := C.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at count
  have hk : finrank ℝ (LinearMap.ker C.toLinearMap) = n :=
    coordinates.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin
  have hs := src.finrank_eq
  simp only [PencilStressCoordinates,Module.finrank_fin_fun,stressCoordinateCount] at hs
  have targetRank : finrank ℝ (CriticalEmbedding.E h) =
      finrank ℝ ((Fin (verticalSlotCount n) → ℝ) × CriticalEmbedding.E (n-1)) := by
    rw [Module.finrank_prod,Module.finrank_fin_fun]
    have rem : finrank ℝ (CriticalEmbedding.E (n-1)) = n-1 := finrank_euclideanSpace_fin
    have total := (fixedDimensionNumerics hn).exactTarget
    have rank := (fixedDimensionNumerics hn).sourceDimension
    omega
  let out : CriticalEmbedding.E h ≃ₗ[ℝ]
      ((Fin (verticalSlotCount n) → ℝ) × CriticalEmbedding.E (n-1)) :=
    LinearEquiv.ofFinrankEq targetRank
  let stack := out.toLinearMap.comp (C.toLinearMap.comp src.symm.toLinearMap)
  let held := (LinearMap.fst ℝ (Fin (verticalSlotCount n) → ℝ) (CriticalEmbedding.E (n-1))).comp stack
  let residual := (LinearMap.snd ℝ (Fin (verticalSlotCount n) → ℝ) (CriticalEmbedding.E (n-1))).comp stack
  obtain ⟨rows,original,_,entries⟩ := exists_registered_installed_pencil_rows b j C held residual out
    (fun _ ↦ rfl)
  exact ⟨held,residual,rows,original,entries⟩

#print axioms registered_cell_pencil_rows

open Module GlobalEmbedding.Upgrade CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01
  CriticalEmbedding.NewBatch06 in
/-- At a live grid center the purchased row is onto. It has exactly the
nullity of the source row, so only the source coordinates need to be
given. Both the receiving basis and the held maps can be chosen here. -/
theorem registered_cell_pencil_from_donor (hn : fixedDimensionThreshold ≤ n)
    (b : Module.Basis (Fin n) ℝ X) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (donor C : S →L[ℝ] CriticalEmbedding.E h)
    (paid : Function.Surjective donor) (old : donor.ker ≃ₗᵢ[ℝ] X)
    (onto : Function.Surjective C) :
    ∃ (coordinates : C.ker ≃ₗᵢ[ℝ] X)
      (held : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
      (residual : PencilStressCoordinates n →ₗ[ℝ] CriticalEmbedding.E (n-1)),
      ∃ rows : InstalledPencilRows j C (terminalCovectorBasis b) held residual,
        rows.source = registeredStressCoordinates b j ∧ rows.heldTensorEntries := by
  classical
  have first := donor.toLinearMap.finrank_range_add_finrank_ker
  have second := C.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr paid,finrank_top] at first
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at second
  have dim : finrank ℝ C.ker = n := by
    have same : finrank ℝ (LinearMap.ker C.toLinearMap) =
        finrank ℝ (LinearMap.ker donor.toLinearMap) :=
      Nat.add_left_cancel (second.trans first.symm)
    exact same.trans (old.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin)
  let coordinates : C.ker ≃ₗᵢ[ℝ] X :=
    ((stdOrthonormalBasis ℝ C.ker).reindex (finCongr dim)).repr
  exact ⟨coordinates,registered_cell_pencil_rows hn b j C onto coordinates⟩

#print axioms registered_cell_pencil_from_donor

/-- The drift and determinant rates are chosen together on the original
atlas. They work for every subsequent installation using those windows. -/
theorem registered_measured_grid_det_before_partition [DecidableEq L]
    (atlas : BufferedScalarAtlas L n M) (windows : MixedPriceGeometry atlas)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    (cap : ℝ) (hcap : 0 ≤ cap) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ gain : ℝ, 1 ≤ gain ∧
    ∀ {site : MixedPhysicalSite Key L n M}, site.atlas = atlas → site.window = windows.window →
    ∀ {h : ℕ} {owner : M → L} {H : L → Type*} {r : ℝ} {metric : S ≃L[ℝ] StrongDual ℝ S}
      (Rᵣ : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
        (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x)
      (Eᵣ : ReachedGaussianPartition Rᵣ),
    ∀ {stage : ℕ} (par : PhysicalFeedbackParameters n stage),
    ∀ {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (ph:(ℕ⊕ℕ)→M→ℝ) (wv:(ℕ⊕ℕ)→ℝ)
      (cover:MixedPrimaryCover (site.withMaterialPhases ph wv) U) (src:Fin U.weight.count→FixedGaussianMaterial site)
      (geometry:Fin U.weight.count→L×X×StrongDual ℝ X) (room:Fin U.weight.count→↥Eᵣ.labels),
      Eᵣ.ChargedBufferedLayout Rᵣ cover src geometry room →
    ∀ (w:{s:ℝ//0<s}), Eᵣ.PhysicalBumps Rᵣ w → (∀i:↥Eᵣ.labels,8*(w:ℝ)≤Eᵣ.width i.val) →
    ∀ (δ A:ℝ), 1≤A → ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A →
      (∀o:L,tsupport (site.atlas.part o)⊆site.window o) →
    ∀ (origins:L→X) (b:{s:ℝ//0<s}) (o:L) (idx:Fin n→ℤ),
      let diameter:=(2*(n+1:ℝ))*(b:ℝ)
      (site.scale:ℝ)*diameter≤δ → A*diameter≤4*(w:ℝ) →
    ∀ (a:Fin U.weight.count), (∃z∈nativeGridPaletteWindow site origins b o idx,
      (site.chart o).symm z∈(site.chart (cover.source a)).symm '' cover.body a) →
      (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
      2*materialGridRadius n b≤site.atlas.radius →
      let i:=room a
      let own:=site.chart (owner i.val)
      let obs:=site.chart o
      let back:X→X:=(own:M→X) ∘ (obs.symm:X→M)
      let N:=(Rᵣ i.val).normal
      let y:=(src a).center
      let z:=nativeGridCenter (origins o) b idx
      let row:=physicalMaterialShapeRow tensor site.slope (site.G ∘ (obs.symm:X→M)) (N.frame ∘ back)
        (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) z
      y∈Metric.closedBall (Rᵣ i.val).center (Eᵣ.width i.val) →
    ∀ (cut t R₀ K:ℝ) (J:ℕ), cover.body a⊆Metric.closedBall y cut → 0<t →
      PurchasedNormalRowBounds N metric J (Rᵣ i.val).packet.window t R₀ K →
      let motion:=K*(R₀*(A*diameter+cut))
      motion ≤ site.amplitude^par.detLoss → ∀ (oldBasis:(N.row y).ker ≃ₗᵢ[ℝ] X) (gridBasis:row.ker ≃ₗᵢ[ℝ] X)
        {Letter : Type*} [DecidableEq Letter] (word : Letter →₀ ℤ) (waves : Letter → ℝ)
        (frozen actual : Letter → StrongDual ℝ X),
      let coarse := site.amplitude^(blockExponent stage)
      let fine := site.amplitude^(blockExponent stage+2*par.β)
      (∑ k ∈ word.support, |(word k:ℝ)|) ≤ 4 →
      (∀ k ∈ word.support, fine ≤ waves k) →
      (∀ k ∈ word.support, ‖frozen k‖ ≤ cap) →
      (∀ k ∈ word.support, ‖actual k - (frozen k).comp (fderiv ℝ back z)‖ ≤
        (site.amplitude^par.detLoss/4)/B) →
      gain*site.amplitude^par.η ≤ |(materialGridCenterMatrix tensor dual basis (N.row y) oldBasis
        (materialSignedReading word coarse waves frozen)).det| →
      ∀ {T : Type*} [AddCommGroup T] [Module ℝ T]
        {H₀ : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
        {Q₀ : PencilStressCoordinates n →ₗ[ℝ] T}
        (rows : InstalledPencilRows tensor row dual H₀ Q₀) (fee : ℝ), 1 ≤ fee →
      site.amplitude^par.η ≤ fee * |(materialCenterCoefficientMatrix tensor dual basis row gridBasis rows
        (materialSignedReading word coarse waves actual)).det| := by
  obtain ⟨B,one,read⟩ := registered_observed_word_at_owner atlas windows
  obtain ⟨gain,hgain,send⟩ := registered_coarse_grid_det_before_partition atlas windows tensor dual basis
    (cap+1) (add_nonneg hcap zero_le_one)
  refine ⟨B,one,gain,hgain,?_⟩
  intro site hatlas hw h owner H r metric Rᵣ Eᵣ
  subst atlas
  obtain ⟨win,closed,sourceWin⟩ := windows
  change site.window = win at hw
  subst win
  intro stage par U ph wv cover src geometry room layout w bumps wide δ A hA compare carried
    origins b o idx diameter collar mesh a hit occupied seen i own obs back N y z row start cut t R₀ K J
    body ht prices motion move oldBasis gridBasis Letter dec word waves frozen actual coarse fine mass
    fastest bounded error old T instAdd instModule H₀ Q₀ rows fee hfee
  have resident : z ∈ Metric.closedBall z (materialGridRadius n b) :=
    Metric.mem_closedBall_self (materialGridRadius_pos n b).le
  obtain ⟨source,srcBody,_⟩ := Eᵣ.charged_buffered_closed_ball_letter Rᵣ ph wv cover src geometry room layout
    w bumps wide δ A hA compare carried origins b o idx collar mesh a hit occupied seen z resident
  obtain ⟨sourceEq,bodyEq,_⟩ := layout.2 a
  have inChart : obs.symm z ∈ own.source := by
    simpa only [FixedGaussianMaterial.chart,sourceEq,own,i] using source
  have finish : back z ∈ Metric.closedBall (Rᵣ i.val).center (Eᵣ.width i.val) := by
    simpa only [bodyEq,FixedGaussianMaterial.chart,sourceEq,back,own,i,Function.comp_apply] using srcBody
  have visit : obs.symm z ∈ site.window (owner i.val) := by
    have temp := (interior_subset ((Rᵣ i.val).source (subset_closure (((Eᵣ.buffer i.val).2 finish).1)))).2
    simpa only [back,own,Function.comp_apply,own.left_inv inChart] using temp
  have visible : z ∈ site.obs o :=
    physicalGrid_closedBall_observed site origins b o idx occupied seen resident
  have small : site.amplitude^par.detLoss ≤ 1 :=
    Real.rpow_le_one site.positive.le site.small
      (add_nonneg par.eta_pos.le (mul_nonneg (by positivity) par.beta_pos.le))
  obtain ⟨nearby,budget,drift,same⟩ :=
    read site.center site.scale site.smallScale o (owner i.val) z visible visit word waves frozen actual
      (site.amplitude^par.detLoss/4) cap (by linarith only [small]) bounded error
  have paid := send (site:=site) rfl rfl Rᵣ Eᵣ par ph wv cover src geometry room layout w bumps wide δ A hA compare carried
    origins b o idx collar mesh a hit occupied seen start cut t R₀ K J body ht prices move
    oldBasis gridBasis word waves frozen nearby mass fastest
    (fun k hk ↦ (bounded k hk).trans (le_add_of_nonneg_right zero_le_one)) budget drift old
  have measured : site.amplitude^par.η ≤ |(materialGridCenterMatrix tensor dual basis row gridBasis
      ((materialSignedReading word coarse waves nearby).comp (fderiv ℝ back z))).det| := paid
  have tested : (materialSignedReading word coarse waves nearby).comp (fderiv ℝ back z) =
      materialSignedReading word coarse waves actual := same coarse
  rw [tested,materialGridCenterMatrix_eq_measured tensor dual basis row gridBasis rows] at measured
  exact measured.trans (le_mul_of_one_le_left (abs_nonneg _) hfee)

#print axioms registered_measured_grid_det_before_partition

/-- The two purchases use the same first room. Its buffered layout puts
the grid center inside the chart, so the comparison is with the measured
receiver matrix itself, for any installed coordinates and stress rows. -/
theorem ReachedGaussianPartition.registered_measured_grid_det [DecidableEq L]
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    (cap : ℝ) (hcap : 0 ≤ cap) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ gain : ℝ, 1 ≤ gain ∧ ∀ {stage : ℕ} (par : PhysicalFeedbackParameters n stage),
    ∀ {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (ph:(ℕ⊕ℕ)→M→ℝ) (wv:(ℕ⊕ℕ)→ℝ)
      (cover:MixedPrimaryCover (site.withMaterialPhases ph wv) U) (src:Fin U.weight.count→FixedGaussianMaterial site)
      (geometry:Fin U.weight.count→L×X×StrongDual ℝ X) (room:Fin U.weight.count→↥Eᵣ.labels),
      Eᵣ.ChargedBufferedLayout Rᵣ cover src geometry room →
    ∀ (w:{s:ℝ//0<s}), Eᵣ.PhysicalBumps Rᵣ w → (∀i:↥Eᵣ.labels,8*(w:ℝ)≤Eᵣ.width i.val) →
    ∀ (δ A:ℝ), 1≤A → ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A →
      (∀o:L,tsupport (site.atlas.part o)⊆site.window o) →
    ∀ (origins:L→X) (b:{s:ℝ//0<s}) (o:L) (idx:Fin n→ℤ),
      let diameter:=(2*(n+1:ℝ))*(b:ℝ)
      (site.scale:ℝ)*diameter≤δ → A*diameter≤4*(w:ℝ) →
    ∀ (a:Fin U.weight.count), (∃z∈nativeGridPaletteWindow site origins b o idx,
      (site.chart o).symm z∈(site.chart (cover.source a)).symm '' cover.body a) →
      (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
      2*materialGridRadius n b≤site.atlas.radius →
      let i:=room a
      let own:=site.chart (owner i.val)
      let obs:=site.chart o
      let back:X→X:=(own:M→X) ∘ (obs.symm:X→M)
      let N:=(Rᵣ i.val).normal
      let y:=(src a).center
      let z:=nativeGridCenter (origins o) b idx
      let row:=physicalMaterialShapeRow tensor site.slope (site.G ∘ (obs.symm:X→M)) (N.frame ∘ back)
        (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) z
      y∈Metric.closedBall (Rᵣ i.val).center (Eᵣ.width i.val) →
    ∀ (cut t R₀ K:ℝ) (J:ℕ), cover.body a⊆Metric.closedBall y cut → 0<t →
      PurchasedNormalRowBounds N metric J (Rᵣ i.val).packet.window t R₀ K →
      let motion:=K*(R₀*(A*diameter+cut))
      motion ≤ site.amplitude^par.detLoss → ∀ (oldBasis:(N.row y).ker ≃ₗᵢ[ℝ] X) (gridBasis:row.ker ≃ₗᵢ[ℝ] X)
        {Letter : Type*} [DecidableEq Letter] (word : Letter →₀ ℤ) (waves : Letter → ℝ)
        (frozen actual : Letter → StrongDual ℝ X),
      let coarse := site.amplitude^(blockExponent stage)
      let fine := site.amplitude^(blockExponent stage+2*par.β)
      (∑ k ∈ word.support, |(word k:ℝ)|) ≤ 4 →
      (∀ k ∈ word.support, fine ≤ waves k) →
      (∀ k ∈ word.support, ‖frozen k‖ ≤ cap) →
      (∀ k ∈ word.support, ‖actual k - (frozen k).comp (fderiv ℝ back z)‖ ≤
        (site.amplitude^par.detLoss/4)/B) →
      gain*site.amplitude^par.η ≤ |(materialGridCenterMatrix tensor dual basis (N.row y) oldBasis
        (materialSignedReading word coarse waves frozen)).det| →
      ∀ {T : Type*} [AddCommGroup T] [Module ℝ T]
        {H₀ : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
        {Q₀ : PencilStressCoordinates n →ₗ[ℝ] T}
        (rows : InstalledPencilRows tensor row dual H₀ Q₀) (fee : ℝ), 1 ≤ fee →
      site.amplitude^par.η ≤ fee * |(materialCenterCoefficientMatrix tensor dual basis row gridBasis rows
        (materialSignedReading word coarse waves actual)).det| := by
  obtain ⟨B,one,gain,hg,paid⟩ := registered_measured_grid_det_before_partition site.atlas
    ⟨site.window,site.closed,site.inside⟩ tensor dual basis cap hcap
  exact ⟨B,one,gain,hg,paid (site:=site) rfl rfl Rᵣ Eᵣ⟩

#print axioms ReachedGaussianPartition.registered_measured_grid_det

/-- Use a single lattice entry for both perturbations.  The Jacobian
price is charged before the sites are selected.  The normal row price
allows the inverse flight width from the first derivative estimate. -/
theorem registered_measured_grid_entry {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (A δ B frequency rowPrice : ℝ) (hA : 1 ≤ A) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hfreq : 0 ≤ frequency) (hrow : 0 ≤ rowPrice) :
    let fee := max (4*B*frequency) rowPrice
    let nn : 0 ≤ fee := hrow.trans (le_max_right _ _)
    let entry := (exists_charged_lattice_reference_entry_with_span par A δ fee 1 hA hδ nn one_pos).choose
    ∀ h : ℝ, 0 < h → h ≤ entry →
      let e := blockExponent stage
      let w := 33*h^(e/2-e/640)/128
      let diameter := (2*(n+1:ℝ))*Real.sqrt (h^e)
      let step := A*diameter
      let cut := fun x : ℝ ↦ Real.sqrt (n:ℝ)*(Real.sqrt (h^x)*(2/h^par.β))
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ x y : ℝ,
        (x=e ∨ x=e+2*par.β) → (y=e ∨ y=e+2*par.β) →
        s*diameter ≤ δ ∧ step ≤ 4*w ∧ s*(step+cut x) ≤ δ ∧ A*(step+cut x)+step ≤ 4*w ∧
        frequency*((A*(step+cut x)+step+cut y)/w) ≤ (h^par.detLoss/4)/B ∧
        ∀ K R₀ : ℝ, 0 ≤ K → 0 ≤ R₀ → K*R₀*w ≤ rowPrice →
          K*(R₀*(step+cut x)) ≤ h^par.detLoss := by
  intro fee nn entry h hp low e w diameter step cut s hs small x y xb yb
  have paid := (exists_charged_lattice_reference_entry_with_span par A δ fee 1 hA hδ nn one_pos).choose_spec
  obtain ⟨_,_,collar,mesh,travel,fit,estimate⟩ := paid.2.2 h hp low s hs small x y xb yb
  refine ⟨collar,mesh,travel,fit,?_⟩
  let reach := A*(step+cut x)+step+cut y
  have positive : 0 < w := by dsimp only [w]; positivity
  have ann : 0 ≤ A := zero_le_one.trans hA
  have bpos : 0 < B := zero_lt_one.trans_le hB
  have sn : 0 ≤ step := mul_nonneg ann (by dsimp only [diameter]; positivity)
  have cn (t : ℝ) : 0 ≤ cut t := by dsimp only [cut]; positivity
  have first : step+cut x ≤ reach := by
    have bound := le_mul_of_one_le_left (add_nonneg sn (cn x)) hA
    dsimp only [reach]
    linarith only [bound,sn,cn y]
  have rn := (add_nonneg sn (cn x)).trans first
  have ratio := div_nonneg rn positive.le
  have power : (h^(2*par.β))^n*h^par.η = h^par.detLoss := by
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    unfold PhysicalFeedbackParameters.detLoss
    congr 1 <;> ring
  have both : fee*(reach/w) ≤ h^par.detLoss := by
    rw [one_mul,power] at estimate
    exact estimate
  constructor
  · change frequency*(reach/w) ≤ (h^par.detLoss/4)/B
    apply (le_div_iff₀ bpos).mpr
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
    calc
      _ = (4*B*frequency)*(reach/w) := by ring
      _ ≤ fee*(reach/w) := mul_le_mul_of_nonneg_right (le_max_left _ _) ratio
      _ ≤ _ := both
  · intro K R₀ hk hr price
    calc
      _ ≤ K*(R₀*reach) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left first hr) hk
      _ = (K*R₀*w)*(reach/w) := by field_simp
      _ ≤ fee*(reach/w) := mul_le_mul_of_nonneg_right (price.trans (le_max_right _ _)) ratio
      _ ≤ _ := both

#print axioms registered_measured_grid_entry

/-- A carrier returned by the registered-band purchase gives the two physical
positions on the grid cutoff. The lower weights enter through their measured
velocity windows. The scalar inverse fees are fixed before the cell is chosen. -/
theorem _root_.CriticalEmbedding.Convergence.MaterialGridCarrierSource.exists_prepaid_placed_grid_word
    {Idx F : Type*} [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis Idx ℝ (StrongDual ℝ X))
    (basis : Module.Basis Idx ℝ F) (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (R : MixedInverseRates) (cost : MaterialGridKernelCosts) (m depth : ℕ)
    (origins : L → X) (b : {s:ℝ // 0<s}) (o : L) (idx : Fin n → ℤ)
    (label : (ℕ⊕ℕ) →₀ ℤ) (x Δ : ℝ) (hd : 0 < Δ) (h1 : Δ ≤ 1)
    (mass : (∑ l∈label.support, |(label l:ℝ)|) ≤ 4)
    (size : materialGridRadius n b ≤ (cost.spectralFraction j dual basis R:ℝ)*Δ)
    (small : (b:ℝ) ≤ 1) (fit : Real.sqrt (site.amplitude^x) ≤ b)
    (source : MaterialGridCarrierSource (q:=q) site j dual basis R cost (m+3+depth) o label
      (nativeGridCenter (origins o) b idx) (materialGridRadius n b) x Δ) :
    let N := m+3+depth
    let rates := (MaterialGridKernelCosts.rates basis R).buffered
    let fees := mixedUnitFees (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M) j dual basis rates m depth
    let cut := ForcingSeedRate.fixed (carrierObservationCutoffPrice site.atlas N)
    let mask := physicalGridMask site.atlas site.center site.scale origins b o idx ∘
      ((site.chart o).symm : X → M)
    let ell : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr
      (Real.rpow_pos_of_pos site.positive _)⟩
    ∃ word : MixedIntegerWord (ℕ⊕ℕ) L S F n q,
      MaterialGridWordReceipt site j dual basis R cost N origins b o idx label x Δ source word ∧
      ∀ (U V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M) (grade : Fin 3)
        (primary second third : ForcingSeedRate) (τ : ℝ), 0 ≤ τ →
        (∀ z ∈ site.obs o, site.observedVelocityWindow U o N ell primary τ 0 z) →
        (1 ≤ grade.val → ∀ z ∈ site.obs o, site.observedVelocityWindow V o N ell second τ 1 z) →
        (2 ≤ grade.val → ∀ z ∈ site.obs o, site.observedVelocityWindow Z o N ell third τ 2 z) →
        let actual := word.prepaidMaterialCell j site U V Z grade mask N cut primary second third τ
        actual.sourcePlaced j (site.chart o) site.G m depth site.slope site.amplitude fees.1 fees.2 ∧
          (site.chart o).symm '' actual.body ⊆ tsupport (physicalGridMask site.atlas site.center site.scale
            origins b o idx) := by
  classical
  intro N rates fees cut mask ell
  obtain ⟨word,receipt⟩ := exists_materialGridWordReceipt site j dual basis R cost N origins b o idx label
    x Δ hd h1 mass size source
  refine ⟨word,receipt,?_⟩
  intro U V Z grade primary second third τ nonnegative first priorSecond priorThird actual
  have raw := receipt.raw
  have whereRead := receipt.origin
  subst o
  have narrow : site.amplitude^word.exponent ≤ 1 := by
    rw [receipt.exponent,←Real.sq_sqrt (Real.rpow_nonneg site.positive.le x)]
    simpa using pow_le_pow_left₀ (Real.sqrt_nonneg _) (fit.trans small) 2
  have outside (y : X) (hy : y ∈ word.domain) (off : y ∉ word.outerBody) : mask y = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ off (receipt.maskSupport ⟨hy,h⟩))).eq_of_nhds
  have tables (z : X) (hz : z ∈ word.samples ∩ tsupport mask) :
      MixedCellPointTables word site U V Z grade N mask cut primary second third τ z := by
    have inBody : z ∈ physicalGridSourceBody site.atlas site.center site.scale origins b word.source idx := by
      rw [←receipt.samples]
      exact hz.1
    have obs := receipt.observed hz.1
    apply Nonempty.some
    apply word.observedGridPointTable site origins b idx N small (by rwa [receipt.exponent])
      raw.openDomain raw.inChart z (receipt.solving hz.1) inBody U V Z grade primary second third τ
    · simpa only [receipt.exponent] using first z obs
    · exact fun h ↦ by simpa only [receipt.exponent] using priorSecond h z obs
    · exact fun h ↦ by simpa only [receipt.exponent] using priorThird h z obs
  have paid := word.prepaid_geometry_of_mask_samples j dual basis site rates U V Z grade N mask
    cut primary second third τ nonnegative raw outside narrow tables
  have placed := (mixedUnitFees_spec (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M) j dual basis rates m depth).2.2 actual
    (site.chart word.source) (nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) _ _) site.G
    (contMDiff_const_rescale site.reference site.smooth (site.scale:ℝ)⁻¹) site.slope site.amplitude
    site.slope_ne site.positive (show 0 < word.determinant by rw [receipt.determinant]; exact half_pos hd) narrow paid
  refine ⟨placed,?_⟩
  have support : actual.body ⊆ word.outerBody :=
    mixedWordBody_subset actual.forcing paid.compact.isClosed paid.input.2.2.1
  rw [←receipt.physicalSupport]
  exact Set.image_mono support

#print axioms CriticalEmbedding.Convergence.MaterialGridCarrierSource.exists_prepaid_placed_grid_word

/-- A compact family of registered graph rows has one determinant conversion price.
The two registered bases, the fixed receiver bases and the pivot window set the
price before the receiver chooses an isometry of its actual kernel. -/
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
theorem registered_graph_to_material_grid_det_price
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual registeredDual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F)
    (base : S →L[ℝ] CriticalEmbedding.E q) (onto : Function.Surjective base)
    (registeredRows : Module.Basis Idx ℝ base.ker) (window : Set (S →L[ℝ] CriticalEmbedding.E q))
    (compact : IsCompact window) (pivots : ∀ B ∈ window, (rankQBlockA base B).IsInvertible) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ B ∈ window, ∀ frame : B.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
      |(nativeRegisteredPencilMatrix j registeredDual
          (fun l ↦ rankQKernelGraph base B (registeredRows l)) ξ).det| ≤
        fee*|(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  classical
  let rows := fun (B : S →L[ℝ] CriticalEmbedding.E q) (i : Idx) ↦
    rankQKernelGraph base B (registeredRows i)
  have reg : ContinuousOn (fun B ↦ ‖rows B‖) window := by
    apply ContinuousOn.norm
    apply continuousOn_pi.mpr
    intro l B hB
    have inv := (pivots B hB).contDiffAt_map_inverse.comp B (rankQBlockA_contDiff base).contDiffAt
    have smooth : ContDiffAt ℝ ∞ (rankQKernelGraph base) B := by
      unfold rankQKernelGraph
      exact contDiffAt_const.sub (contDiffAt_const.clm_comp (inv.clm_comp (rankQBlockN_contDiff base).contDiffAt))
    exact (smooth.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨bound,hbound⟩ := compact.bddAbove_image reg
  let bound₊ := max 0 bound
  let A := fun (v : Idx → F) ↦ (fun i k ↦ (basis.coord k).toContinuousLinearMap (v i) : Matrix Idx Idx ℝ)
  let T : Matrix Idx Idx ℝ := fun k l ↦ dual.repr (registeredDual l) k
  have continuousPrice : Continuous (fun v : Idx → F ↦ |(A v).det*T.det|) := by
    apply Continuous.abs
    apply Continuous.mul _ continuous_const
    simp only [A,Matrix.det_apply']
    fun_prop
  obtain ⟨price,cap⟩ := (isCompact_closedBall (0 : Idx → F) bound₊).bddAbove_image
    continuousPrice.continuousOn
  refine ⟨max 1 price,le_max_left _ _,?_⟩
  intro B hB frame ξ
  have orth : base.rangeᗮ = ⊥ := by simp [show base.range=⊤ from LinearMap.range_eq_top.mpr onto]
  have inKernel (l : Idx) : rows B l ∈ B.ker := by
    apply (rankQKernelGraph_mem_ker_iff base B (pivots B hB) (registeredRows l)).mpr
    apply Subtype.ext
    have vanishes := orth.le (rankQSchur base B (registeredRows l)).property
    simpa using vanishes
  let coords := fun l ↦ frame ⟨rows B l,inKernel l⟩
  have actualNorm : ‖rows B‖ ≤ bound₊ := (hbound ⟨B,hB,rfl⟩).trans (le_max_right _ _)
  have close : coords ∈ Metric.closedBall (0 : Idx → F) bound₊ := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (le_max_left 0 bound)]
    intro l
    change ‖frame ⟨rows B l,inKernel l⟩‖ ≤ _
    rw [frame.norm_map]
    exact (norm_le_pi_norm (rows B) l).trans actualNorm
  let cols := B.ker.subtypeL.comp frame.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have repr (l : Idx) : rows B l = ∑ k, A coords l k • (frame.symm (basis k) : S) := by
    have exp := congrArg cols (basis.sum_repr (coords l)).symm
    have ret : cols (coords l) = rows B l :=
      congrArg (fun x : B.ker ↦ (x:S)) (frame.symm_apply_apply ⟨rows B l,inKernel l⟩)
    rw [ret,map_sum] at exp
    simpa only [A,map_smul] using exp
  have dualRepr (l : Idx) : registeredDual l = ∑ k, T k l • dual k := (dual.sum_repr _).symm
  have det := nativeRegisteredPencilMatrix_change j dual registeredDual (fun l ↦ (frame.symm (basis l):S))
    (rows B) (A coords) T repr dualRepr ξ
  rw [materialGridCenterMatrix_registered]
  change |(nativeRegisteredPencilMatrix j registeredDual (rows B) ξ).det| ≤ _
  rw [det,abs_mul]
  exact mul_le_mul_of_nonneg_right ((cap ⟨coords,close,rfl⟩).trans (le_max_right _ _)) (abs_nonneg _)

#print axioms registered_graph_to_material_grid_det_price

/-- A finite cover of the bounded nominal shapes pays for every live row
in the half-radius tube. The pivot is tested on the original full-radius
tube, so the constant precedes the live sheet, the mesh and the draw. -/
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
theorem registered_graph_tube_det_price
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual registeredDual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F)
    (base : S →L[ℝ] CriticalEmbedding.E q) (onto : Function.Surjective base)
    (registeredRows : Module.Basis Idx ℝ base.ker)
    (nominal shell : Set (S →L[ℝ] CriticalEmbedding.E q)) (small : nominal ⊆ shell)
    (compact : IsCompact shell) (radius : ℝ) (positive : 0 < radius)
    (pivots : ∀ a ∈ nominal, ∀ B ∈ Metric.closedBall a radius, (rankQBlockA base B).IsInvertible) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ a ∈ nominal, ∀ B ∈ Metric.closedBall a (radius/2),
      ∀ frame : B.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
      |(nativeRegisteredPencilMatrix j registeredDual
          (fun l ↦ rankQKernelGraph base B (registeredRows l)) ξ).det| ≤
        fee*|(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  classical
  have compactNominal : IsCompact (closure nominal) :=
    compact.of_isClosed_subset isClosed_closure (closure_minimal small compact.isClosed)
  let balls := fun a : nominal ↦ Metric.ball a.val (radius/2)
  have covers : closure nominal ⊆ ⋃ a : nominal, balls a := by
    intro y hy
    obtain ⟨a,ha,nearby⟩ := Metric.mem_closure_iff.mp hy (radius/2) (half_pos positive)
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,by simpa only [balls,Metric.mem_ball,dist_comm] using nearby⟩
  obtain ⟨centers,covered⟩ := compactNominal.elim_finite_subcover balls (fun _ ↦ Metric.isOpen_ball) covers
  have pay (a : nominal) := registered_graph_to_material_grid_det_price j dual registeredDual basis
    base onto registeredRows (Metric.closedBall a.val radius) (isCompact_closedBall _ _)
    (pivots a.val a.property)
  choose cost one convertRows using pay
  let fee := 1+∑ a∈centers,cost a
  have nonnegative : 0 ≤ ∑ a∈centers,cost a := Finset.sum_nonneg fun a _ ↦ zero_le_one.trans (one a)
  refine ⟨fee,by dsimp only [fee]; linarith only [nonnegative],?_⟩
  intro a ha B hB frame ξ
  obtain ⟨c,hc,ac⟩ := mem_iUnion₂.mp (covered (subset_closure ha))
  have full : B ∈ Metric.closedBall c.val radius := by
    change dist B c.val ≤ radius
    have d₁ : dist B a ≤ radius/2 := hB
    have d₂ : dist a c.val < radius/2 := ac
    linarith only [dist_triangle B a c.val,d₁,d₂]
  have cap : cost c ≤ fee := by
    have sub := Finset.single_le_sum (s:=centers) (f:=cost) (fun p _ ↦ zero_le_one.trans (one p)) hc
    dsimp only [fee]
    linarith only [sub]
  exact (convertRows c B full frame ξ).trans (mul_le_mul_of_nonneg_right cap (abs_nonneg _))

#print axioms registered_graph_tube_det_price

/-- On a nominated Gaussian cell, its purchased quadratic windows guarantee the
pivot on an entire closed tube. Every independently registered row basis has
one price against the receiver's isometric kernel coordinates. -/
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
theorem ReferenceOutputRoom.SamplingTemplate.registered_material_center_price
    {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k h p : ℕ} {f : M → CriticalEmbedding.E p} {body : Set A} {mat : A → M}
    {names : Fin h ≃ Fin k ⊕ (Unit ⊕ Fin (p-n))}
    {i : ReferenceOutputRoom f body mat names} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {e : Module.Basis (Fin n) ℝ X}
    {packet : A → S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {angular : A → X →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {σ : A → S} {sg : A → ℝ} {μ : body → ∀ d, Measure (NativeMarkSource 96 d)}
    {marks : body → ∀ d, Set (NativeMarkSource 96 d)} {r : ℝ}
    (T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ marks r)
    (windows : T.QuadraticWindows) (cell : T.centers)
    (onto : Function.Surjective (T.nominatedShape cell))
    (boundedNominals : ContinuousOn (outputOrbitShape (i.shape packet))
      (i.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E h)))
    (dual registeredDual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ F)
    (registeredRows : Module.Basis (Fin n) ℝ (T.nominatedShape cell).ker) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ z ∈ T.window cell, ∀ (B : S →L[ℝ] CriticalEmbedding.E h),
      ‖B-outputOrbitShape (i.shape packet) z‖ ≤ r/2 →
      ∀ frame : B.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
      |(nativeRegisteredPencilMatrix j registeredDual
          (fun l ↦ rankQKernelGraph (T.nominatedShape cell) B (registeredRows l)) ξ).det| ≤
        fee*|(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  classical
  let Z := i.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E h)
  let C := outputOrbitShape (i.shape packet)
  let jet := outputOrbitJet (i.jet angular)
  let image := (fun z : Z ↦ C z.val) '' T.window cell
  let shell := C '' Z
  have contains : image ⊆ shell := by
    rintro _ ⟨z,_,rfl⟩
    exact ⟨z.val,z.property,rfl⟩
  have compact : IsCompact shell :=
    (i.compact.prod (isCompact_orthogonalOutputActions (N:=CriticalEmbedding.E h))).image_of_continuousOn
      boundedNominals
  have guards (a : S →L[ℝ] CriticalEmbedding.E h) (ha : a ∈ image)
      (B : S →L[ℝ] CriticalEmbedding.E h) (close : B ∈ Metric.closedBall a r) :
      (rankQBlockA (T.nominatedShape cell) B).IsInvertible := by
    obtain ⟨z,hz,rfl⟩ := ha
    obtain ⟨_,_,_,_,_,_,pivot⟩ := windows cell
    exact (pivot (z.val,(B,jet z.val)) ⟨z,hz,by simp [T.positive.le],
      by simpa only [Metric.mem_closedBall,dist_eq_norm,C] using close,by simp [T.positive.le]⟩).1
  obtain ⟨fee,one,bound⟩ := registered_graph_tube_det_price j dual registeredDual basis
    (T.nominatedShape cell) onto registeredRows image shell contains compact r T.positive guards
  exact ⟨fee,one,fun z hz B close ↦ bound (C z.val) ⟨z,hz,rfl⟩ B
    (by simpa only [Metric.mem_closedBall,dist_eq_norm,C] using close)⟩

#print axioms ReferenceOutputRoom.SamplingTemplate.registered_material_center_price

section OriginalMixedMomentCost

open Module MeasureTheory GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget Incidence.ActualCopies
open scoped AtlasParameterInstances

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

variable {pos : 0<n} {inv : NativeInventory IM M n pos} {Nmin : Fin 2 → ℕ}
  {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
  {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n (inv.beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((inv.beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f:=f)
    (materialPulseInterval 4).2.1.le (fun (_:OldLine n) (_:M×ℝ) ↦ (1:ℝ)) B}
  {parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare X} {basis₀ : Basis (Fin n) ℝ X}
  {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ X} {chart : L → M} {r δ₁ : ℝ}
  {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}

local notation "momentCore" idx:arg =>
  nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ ↦ 1)
    B parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx:arg => (fun (_ : momentCore idx) k ↦ (volume : Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx:arg => (fun (_ : momentCore idx) k ↦ nativeSamplingUnitBall k)
local notation "packetAt" idx:arg => (fun p ↦ nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ (Prod.fst p))

/-- The first derivative table is already defined on the chart target.
Read its shape component on the original compact core of unit stresses. -/
theorem original_material_packet_continuous
    (charts : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i))
    (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (solved : ContMDiff IM 𝓘(ℝ,Fin (inv.beforePulse+1)→ℝ) ∞
      (terminalSolvedScalars inv raw z m ρ θ ds ε)) :
    ∀ i : L, ContinuousOn (packetAt i) (momentCore i) := by
  intro i
  have inside := originalCutoffBody_source atlas chart i
    (by simpa only [←charts i] using atlas.supportCutoff i)
  have hit := nominalUnitChartCore_in_target basis₀ inv raw z m ρ sf θ d ds ε δ C code
    weight (fun _ _ ↦ 1) B parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) j₀ g inside
  have dif := nominalPacket_smooth basis₀ inv raw z m ρ sf θ d ds ε δ C code
    weight (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2)
    (chart i) j₀ fields.1 hf hd hsf hds solved
  exact dif.1.continuousOn.comp continuous_fst.continuousOn
    (fun w hw ↦ ⟨hit w hw, Set.mem_univ _⟩)

#print axioms original_material_packet_continuous

variable {cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
  (fields:=fields) j₀ basis₀ chart met eb (fun i ↦ ordinaryLaw i) (fun i ↦ ordinaryBody i) r}
/-- Restrict the perturbation radius of the elected sheets. Their centers,
addresses, laws, angular coordinates and original room windows are shared. -/
def OriginalTerminalTemplates.halfRadius
    (book : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) j₀ basis₀ chart met eb (fun i ↦ ordinaryLaw i) (fun i ↦ ordinaryBody i) r)
    (positive : 0 < r) :
    OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) j₀ basis₀ chart met eb (fun i ↦ ordinaryLaw i) (fun i ↦ ordinaryBody i) (r/2) where
  rooms := book.rooms
  cover := book.cover
  margin := fun i side room ↦ (half_le_self positive.le).trans (book.margin i side room)
  template := fun i side room ↦ (book.template i side room).smaller (r/2) (half_pos positive) (half_le_self positive.le)

section HalfRadiusPurchase

open Function CriticalEmbedding.Phase1
set_option quotPrecheck false
open scoped Classical MeasureTheory
variable {seed : UnitReferenceSeed (E := X) f}

/-- Keep the larger pivot domain as data of the very same measured quote.
The recovery tolerance is purchased at the inner radius, before the anchored
Gaussian estimates and independently of the installed amplitude. -/
def OriginalTerminalTemplates.HalfRadiusQuotes
    (outer : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) j₀ basis₀ chart met eb (fun i ↦ ordinaryLaw i) (fun i ↦ ordinaryBody i) r)
    (hr : 0 < r) (tol : ℝ) : Prop :=
  let book := outer.halfRadius hr
  (∀ i side room,(outer.template i side room).QuadraticWindows) ∧
  originalNominalKernelAllowance (qFrame:=qFrame) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart (r/2) tol ∧
  originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart tol ∧
  ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r/2,∃ A:book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ A.PrepaidGaussianBounds 3 ∧
    (∀ J:ℕ,∃ p>0,∀ a∈Icc 0 (r/2),book.AngularHaarJets δ₁ 3 a J p) ∧
    ∃ physical>0,∃ γ>0,∃ scalar>0,A.FixedMomentQuoteFamily tol physical γ scalar

theorem FiniteGaussianChartRooms.exists_half_radius_quotes
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,(ReferenceAmbient n)) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,(ReferenceAmbient n)) f x)) (old:(Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ))
    (regular:OriginalRegularSignedGroupRotation basis₀ inv raw z m ρ sf θ d ds ε δ C code
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M×ℝ) ↦ (1:ℝ)) B imm parameter)
    (order:ℕ) (rawRadius κ jets total geometry:ℝ) (rawPos:0≤rawRadius) (hk:0≤κ)
    (menus:∀ sg:ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ inv raw z m ρ sf θ d ds ε δ C code g j₀ chart
        (originalCutoffBody atlas chart)
        (fun i=>originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M×ℝ) ↦ (1:ℝ)) B imm old parameter sg order rawRadius κ jets total geometry)
    {rad:ℝ} (geom:ElectedPulseGeometry inv raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved:ContMDiff IM 𝓘(ℝ,Fin (inv.beforePulse+1)→ℝ) ∞ (terminalSolvedScalars inv raw z m ρ θ ds ε))
    (positive : ∀ w:S, w ≠ 0 → 0 < met w w) :
    ∃ R : ℝ, ∃ hR : 0 < R,
    ∃ outer : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) j₀ basis₀ chart met eb (fun i ↦ ordinaryLaw i) (fun i ↦ ordinaryBody i) R,
    ∃ tolerance > 0, tolerance ≤ R/2 ∧ outer.HalfRadiusQuotes hR tolerance := by
  classical
  let laws := fun i : L ↦ ordinaryLaw i
  let bodies := fun i : L ↦ ordinaryBody i
  have haar : ∀ i l k, (laws i l k).IsAddHaarMeasure := fun _ _ _ ↦ inferInstance
  have compact : ∀ i l k, IsCompact (bodies i l k) := fun _ _ k ↦ nativeSamplingUnitBall_compact k
  have mass : ∀ i l k, 0 < laws i l k (bodies i l k) := fun _ _ k ↦ nativeSamplingUnitBall_pos k volume
  obtain ⟨R,hR,chooseBook⟩ := FiniteGaussianChartRooms.original_preferred_weak_quadratic_templates
    (tensor:=j₀) (names:=names) (spray:=spray) (q:=parameter) (seed:=seed) (fields:=fields)
    basis₀ href imm old regular order rawRadius κ jets total geometry rawPos hk chart charts
    menus geom smooth hf hd hsf hds solved met positive eb laws haar bodies compact
  obtain ⟨outer,weakOuter,quadratics⟩ := chooseBook R hR le_rfl
  let book := outer.halfRadius hR
  let r := R/2
  have hr : 0 < r := half_pos hR
  have weak : ∀ i side room, (book.template i side room).WeakFloor (nativeWeakOutputRead names) :=
    fun i side room ↦ (outer.template i side room).weakFloor_smaller (nativeWeakOutputRead names)
      (weakOuter i side room) r hr (half_le_self hR.le)
  let cut (i : L) : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←charts i] using atlas.supportCutoff i
  obtain ⟨recovery,recPos,keep⟩ := FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery
    (b:=basis₀) («D»:=inv) (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight)
    (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=parameter)
    (bounded:=fun h x => (fields.2.1 h x).2) (j:=j₀) g imm old href regular order rawRadius κ
    jets total geometry rawPos hk chart (originalCutoffBody atlas chart)
    (fun i => originalCutoffBody_compact atlas chart i (cut i))
    (fun i => originalCutoffBody_source atlas chart i (cut i)) menus geom smooth hf hd hsf hds solved
    names met positive eb r hr
  obtain ⟨δ₁,hδ,small,A,paid,uniform⟩:=
    book.original_prepaid_gaussian_bounds_uniform hr charts href imm old regular order rawRadius κ jets
      total geometry rawPos hk menus geom smooth hf hd hsf hds solved positive haar compact mass 3
  obtain ⟨M₀,hM₀,_,_,_,floorValue,hλ,amplitude,_,gaussian,_⟩:=paid.2
  obtain ⟨physical,hphys,first⟩:=book.tested_angular_haar_floor_of_gaussian positive haar compact mass
    small hr hλ (show 0<r^2 by positivity) gaussian
  obtain ⟨γ,hγ,coord⟩:=A.coordinate_margin charts physical hphys
  let tolerance := min (min r recovery) (δ₁/8)
  have early : tolerance ≤ min r recovery := min_le_left _ _
  have ht : 0 < tolerance := lt_min (lt_min hr recPos) (div_pos hδ (by norm_num))
  obtain ⟨scalar,hs,quotes⟩:=A.initial_fixed_moment_quotes (rawSmooth:=hf)
    charts smooth hd hsf hds solved compact hr paid uniform weak physical γ tolerance hγ ht
    (min_le_right _ _) first coord
  refine ⟨R,hR,outer,tolerance,ht,early.trans (min_le_left _ _),quadratics,?_,?_,
    δ₁,hδ,small,A,min_le_right _ _,paid,uniform,physical,hphys,γ,hγ,scalar,hs,quotes⟩
  · intro i w hwin late frame F «near» v null unit
    exact (keep i).2 w hwin late frame F («near».trans (early.trans (min_le_right _ _))) v null unit
  · intro i w hwin late frame F «near»
    exact (keep i).1 w hwin late frame F («near».trans (early.trans (min_le_right _ _)))

#print axioms FiniteGaussianChartRooms.exists_half_radius_quotes
end HalfRadiusPurchase

variable (rp : 0 < r) {δhalf : δ₁ ≤ r/2} (bank : (cbk.halfRadius rp).Anchors δ₁ δpos δhalf)


/-- Isometric coordinates of a live kernel determine the nominal rank as
soon as both kernels have the registered number of coordinates. -/
private theorem registered_nominal_onto_of_live_kernel
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {base B : S →L[ℝ] CriticalEmbedding.E h} {Idx : Type*} [Fintype Idx]
    (nominal : Basis Idx ℝ base.ker) (fixed : Basis Idx ℝ F) (frame : B.ker ≃ₗᵢ[ℝ] F)
    (onto : Function.Surjective B) : Function.Surjective base := by
  have nullity : Module.finrank ℝ base.ker = Module.finrank ℝ B.ker :=
    (Module.finrank_eq_card_basis nominal).trans
      ((Module.finrank_eq_card_basis fixed).symm.trans frame.toLinearEquiv.finrank_eq.symm)
  have nominalRank := base.toLinearMap.finrank_range_add_finrank_ker
  have liveRank := B.toLinearMap.finrank_range_add_finrank_ker
  have full : B.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr onto
  rw [full,finrank_top] at liveRank
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  omega

/-- In coarse units every active integer coefficient has absolute value
at least one, including a fine letter. In the fastest units the uniform
lower bound is the ratio of the fine width to the coarse width. -/
private theorem registered_word_unit_lower {Letter : Type*} [DecidableEq Letter]
    (word : Letter →₀ ℤ) (fine : Letter → Bool) (coarseUnits : Bool)
    {h e β₀ : ℝ} (hp : 0 < h) (hs : h ≤ 1) (hb : 0 ≤ β₀)
    (mass : (∑ k ∈ word.support, |(word k:ℝ)|) ≤ 4) :
    let fast := if coarseUnits then false else decide (∃ k ∈ word.support, fine k = true)
    let wave := fun t : Bool ↦ if t then h^(e+2*β₀) else h^e
    ∀ k ∈ word.support, (if coarseUnits then (1:ℝ) else h^(2*β₀)) ≤
      |(word k:ℝ)*(wave fast/wave (fine k))| := by
  classical
  cases coarseUnits with
  | false =>
    intro fast wave k hk
    exact (quartic_fastest_coefficients (e:=e) word fine hp hs hb mass k hk).1
  | true =>
    intro fast wave k hk
    have lower : 1 ≤ |(word k:ℝ)| := by
      have nz := Finsupp.mem_support_iff.mp hk
      rcases lt_or_gt_of_ne nz with neg | pos
      · rw [abs_of_neg (by exact_mod_cast neg)]
        exact_mod_cast (show 1 ≤ -(word k) by omega)
      · rw [abs_of_pos (by exact_mod_cast pos)]
        exact_mod_cast (show 1 ≤ word k by omega)
    have ratio : 1 ≤ wave fast / wave (fine k) := by
      change 1 ≤ h^e / wave (fine k)
      cases direction : fine k with
      | false => exact (div_self (Real.rpow_pos_of_pos hp e).ne').symm.le
      | true =>
        apply (le_div_iff₀ (Real.rpow_pos_of_pos hp (e+2*β₀))).mpr
        rw [one_mul]
        exact Real.rpow_le_rpow_of_exponent_ge hp hs (le_add_of_nonneg_right (by positivity))
    rw [abs_mul,abs_of_pos (zero_lt_one.trans_le ratio)]
    exact lower.trans (le_mul_of_one_le_right (abs_nonneg _) ratio)

/-- The original two Haar sheets price the sublevel event of the receiver's
physical matrix. Its arbitrary isometric kernel coordinates can be chosen
after the cubature laws and both inverse prices have been fixed. -/
theorem OriginalTerminalTemplates.Anchors.registered_material_moment_word_cost
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ F)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i))
    (spatial : 2 ≤ n) (coarseUnits : Bool := false) :
    let Idx := Σ i:L,Σ side:Bool,Σ room:cbk.rooms i side,(cbk.template i side room).centers
    let templ := fun u : Idx ↦ cbk.template u.1 u.2.1 u.2.2.1
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧
      ∀inverseBound gain:ℝ,0≤ inverseBound→0≤gain→∃ fee>0,
      ∀stage:ℕ,∀par:PhysicalFeedbackParameters n stage,∀h:ℝ,0<h→h≤1→h^(par.η/2)<ε₀→
      let radius:=(r/2)*h^par.β
      ∀{site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {i₁ i₂:L} {xm₁ xm₂:M}
        (R₁:OriginalSpatialSiteRoom (h:=qFrame) site i₁ j₀ met (nativeRadialLaws (ordinaryLaw i₁))
          (nativeRadialBodies (ordinaryBody i₁)) radius xm₁)
        (R₂:OriginalSpatialSiteRoom (h:=qFrame) site i₂ j₀ met (nativeRadialLaws (ordinaryLaw i₂))
          (nativeRadialBodies (ordinaryBody i₂)) radius xm₂)
        (tr₁:OriginalRadialRoomTrace (δ₁:=δ₁) bank R₁ true)
        (tr₂:OriginalRadialRoomTrace (δ₁:=δ₁) bank R₂ true) (j:Fin R₁.packet.count) (k:Fin R₂.packet.count),
      let A:=tr₁.registered_sheet (anchors:=bank) j
      let B₂:=tr₂.registered_sheet (anchors:=bank) k
      ∀z₁∈R₁.packet.window,∀z₂∈R₂.packet.window,
      ∀(transport:StrongDual ℝ X≃L[ℝ]StrongDual ℝ X),‖transport.symm.toContinuousLinearMap‖≤ inverseBound→
      ∀(arity₁:Fin R₁.packet.count→ℕ) (arity₂:Fin R₂.packet.count→ℕ)
        (shape₁:R₁.packet.arity=fun j=>arity₁ j+1) (shape₂:R₂.packet.arity=fun j=>arity₂ j+1),
      ∀{Letter:Type*} [DecidableEq Letter] (word:Letter→₀ℤ) (fine:Letter→Bool),
        (∑l∈word.support,|(word l:ℝ)|)≤4 → ∀a∈word.support,∀b∈word.support,a≠b →
        let fast:=if coarseUnits then false else decide (∃l∈word.support,fine l=true)
        let wave:=fun t:Bool=>if t then h^(blockExponent stage+2*par.β) else h^(blockExponent stage)
        let coeff:=fun l=>(word l:ℝ)*(wave fast/wave (fine l))
        let raw₁:=frozen_mean_jet R₁.normal (A.frozen.mark,A.frozen.action) z₁
        let raw₂:=frozen_mean_jet R₂.normal (B₂.frozen.mark,B₂.frozen.action) z₂
        let idx:Idx:=⟨i₁,true,A.live.room,A.live.center⟩
        let angle₁:=radialMomentCommonRead R₁.packet.sheet R₁.packet.arity arity₁ shape₁
        let angle₂:=radialMomentCommonRead R₂.packet.sheet R₂.packet.arity arity₂ shape₂
        let f₁:=fun θ:radialMomentBody arity₁=>
          let u:=nativeRadialSourceSplit _ (A.take (R₁.packet.key j (angle₁ θ))).val
          (1+radius*(u.2+1/2)) • A.live.directionAt (book:=cbk.halfRadius rp) raw₁ radius u.1
        let f₂:=fun θ:radialMomentBody arity₂=>
          let u:=nativeRadialSourceSplit _ (B₂.take (R₂.packet.key k (angle₂ θ))).val
          (1+radius*(u.2+1/2)) • transport (B₂.live.directionAt (book:=cbk.halfRadius rp) raw₂ radius u.1)
        ∀ frame : (R₁.normal.row z₁).ker ≃ₗᵢ[ℝ] F, ∀ shift : StrongDual ℝ X,
          ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
            {x | |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame
              (shift+coeff a • f₁ x.1+coeff b • f₂ x.2)).det|≤gain*h^(if coarseUnits then par.η else par.detLoss)} ≤
            ((radialOtherSheetMass arity₁ j).toReal*(radialOtherSheetMass arity₂ k).toReal)*
              (fee*h^(exponent*par.η-2*(dᵥ:ℝ)*par.β)) := by
  classical
  intro Idx templ
  obtain ⟨ε₀,openThreshold,order,dimension,po,pd,positive,registeredDual,rows,charged⟩ :=
    OriginalTerminalTemplates.registered_room_pair_cost (book:=cbk.halfRadius rp) (anchors:=bank)
      (fun i side room ↦ (cbk.template i side room).quadraticWindows_smaller (windows i side room)
        (r/2) (half_pos rp) (half_le_self rp.le))
      (fun _ _ _ ↦ inferInstance) (fun _ _ _ ↦ nativeSamplingUnitBall_compact _) (half_pos rp) spatial
  have convertCell (u : Idx) :
      ∃ fee : ℝ, 1 ≤ fee ∧ ∀ w ∈ (templ u).window u.2.2.2,
        ∀ (B₁ : S →L[ℝ] CriticalEmbedding.E qFrame),
          ‖B₁-outputOrbitShape (u.2.2.1.val.shape (packetAt u.1)) w‖ ≤ r/2 →
          Function.Surjective B₁ → ∀ frame : B₁.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
          |(nativeRegisteredPencilMatrix j₀ (registeredDual u)
            (fun l ↦ rankQKernelGraph ((templ u).nominatedShape u.2.2.2) B₁ (rows u l)) ξ).det| ≤
            fee*|(materialGridCenterMatrix j₀ dual basis B₁ frame ξ).det| := by
    by_cases full : Function.Surjective ((templ u).nominatedShape u.2.2.2)
    · obtain ⟨fee,hfee,works⟩ := (templ u).registered_material_center_price (windows _ _ _) u.2.2.2
        full (by
          apply continuous_snd.continuousOn.clm_comp
          apply (u.2.2.1.val.continuousCarrier.clm_comp ((smoothShape u.1).mono u.2.2.1.val.subset)).comp
            continuous_fst.continuousOn
          exact fun _ hz ↦ hz.1) dual (registeredDual u) basis (rows u)
      exact ⟨fee,hfee,fun w hw B₁ close _ ↦ works w hw B₁ close⟩
    · exact ⟨1,le_rfl,fun _ _ _ _ onto frame _ ↦
        (full (registered_nominal_onto_of_live_kernel (rows u) basis frame onto)).elim⟩
  choose cost one comparison using convertCell
  let conversion := 1+∑ u : Idx,cost u
  have each (u : Idx) : cost u ≤ conversion := by
    have ub := Finset.single_le_sum (s:=Finset.univ) (f:=cost)
      (fun v _ ↦ zero_le_one.trans (one v)) (Finset.mem_univ u)
    dsimp only [conversion]
    linarith only [ub]
  have nn : 0 ≤ conversion := add_nonneg zero_le_one (Finset.sum_nonneg fun u _ ↦ zero_le_one.trans (one u))
  refine ⟨ε₀,openThreshold,order,dimension,po,pd,positive,?_⟩
  intro inverseBound gain hi hg
  obtain ⟨fee,hfee,chargedAt⟩ := charged inverseBound (conversion*gain) hi (mul_nonneg nn hg)
  refine ⟨fee,hfee,?_⟩
  intro stage par h hp hs thin radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂ z₁ hz₁ z₂ hz₂
    transport hTransport arity₁ arity₂ shape₁ shape₂ Letter decideLetter word fine mass a ha b hb distinct
    fast wave coeff raw₁ raw₂ idx angle₁ angle₂ f₁ f₂ frame shift
  -- Charge the actual lower bound for this choice of units. In particular
  -- there is no factor h^(2*n*β) in the coarse-unit determinant test.
  let floor₀ : ℝ := if coarseUnits then 1 else h^(2*par.β)
  have floorPos : 0 < floor₀ := by
    dsimp only [floor₀]
    split
    · exact zero_lt_one
    · exact Real.rpow_pos_of_pos hp _
  have magnitude := registered_word_unit_lower (e:=blockExponent stage) word fine coarseUnits hp hs par.beta_pos.le mass
  have paid := chargedAt stage par h hp hs thin R₁ R₂ tr₁ tr₂ j k z₁ hz₁ z₂ hz₂ transport hTransport
    shift (coeff a) (coeff b) floor₀ floorPos (magnitude a ha) (magnitude b hb)
  let liveRows := fun l ↦ rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rows idx l)
  let event : Set ((nativeRadialBodies (ordinaryBody i₁) (R₁.packet.sheet j) (R₁.packet.arity j)) ×
      (nativeRadialBodies (ordinaryBody i₂) (R₂.packet.sheet k) (R₂.packet.arity k))) := {y |
    let u₁ := nativeRadialSourceSplit _ (A.take y.1).val
    let u₂ := nativeRadialSourceSplit _ (B₂.take y.2).val
    |(nativeRegisteredPencilMatrix j₀ (registeredDual idx) liveRows
      (shift+((1+radius*(u₁.2+1/2))*coeff a) • A.live.directionAt (book:=cbk.halfRadius rp) raw₁ radius u₁.1+
        ((1+radius*(u₂.2+1/2))*coeff b) • transport (B₂.live.directionAt (book:=cbk.halfRadius rp) raw₂ radius u₂.1))).det| ≤
      (conversion*gain)*floor₀^n*h^par.η}
  have proj := material_radial_moment_pair_price R₁.packet.sheet R₂.packet.sheet
    R₁.packet.arity arity₁ R₂.packet.arity arity₂ shape₁ shape₂ j k event
  have power : (conversion*gain)*floor₀^n*h^par.η =
      (conversion*gain)*h^(if coarseUnits then par.η else par.detLoss) := by
    by_cases hc : coarseUnits = true
    · simp only [floor₀,if_pos hc,one_pow,mul_one]
    · simp only [floor₀,if_neg hc,PhysicalFeedbackParameters.detLoss]
      rw [← Real.rpow_mul_natCast hp.le,mul_assoc (conversion*gain),← Real.rpow_add hp]
      congr 2 <;> ring
  let key₁ := R₁.packet.key j ∘ angle₁
  let key₂ := R₂.packet.key k ∘ angle₂
  have same : {x : radialMomentBody arity₁ × radialMomentBody arity₂ |
      |(nativeRegisteredPencilMatrix j₀ (registeredDual idx) liveRows
        (shift+coeff a • f₁ x.1+coeff b • f₂ x.2)).det| ≤ (conversion*gain)*h^(if coarseUnits then par.η else par.detLoss)} =
      Prod.map key₁ key₂ ⁻¹' event := by
    ext x
    simp only [event,Set.mem_preimage,Set.mem_setOf_eq,Prod.map_apply,f₁,f₂,smul_smul,
      mul_comm (coeff a),mul_comm (coeff b),power,key₁,key₂,Function.comp_apply]
  have original := proj.trans (mul_le_mul_of_nonneg_left paid
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  change ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real (Prod.map key₁ key₂ ⁻¹' event) ≤ _ at original
  rw [← same] at original
  let stem : A.live.room.val.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E qFrame) :=
    ⟨(A.live.mark,A.live.action),A.live.inCore,A.live.orthogonal⟩
  have nearRow : ‖R₁.normal.row z₁-(A.live.nominalJetPair (cbk.halfRadius rp)).1‖ ≤ r/2 := by
    have close := (A.reference z₁ hz₁).2.1
    have bound := (max_lt_iff.mp (max_lt_iff.mp close).2).1.le
    simpa only [dist_eq_norm] using bound
  have changeFrame := comparison idx stem A.live.selected (R₁.normal.row z₁) nearRow (R₁.normal.onto z₁ (R₁.packet.inDomain hz₁)) frame
  have finite {num : ℕ} (a₀ : Fin num → ℕ) : IsFiniteMeasure (radialMomentHaar a₀) :=
    (compactMaterialHaar_spec _ _ (isCompact_univ_pi (fun i ↦
      nativeRadialBody_compact (nativeSamplingUnitBall_compact (a₀ i))))).1
  letI := finite arity₁
  letI := finite arity₂
  apply le_trans _ original
  apply measureReal_mono
  intro draw bad
  let ξ := shift+coeff a • f₁ draw.1+coeff b • f₂ draw.2
  change |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| ≤ gain*h^(if coarseUnits then par.η else par.detLoss) at bad
  calc
    _ ≤ cost idx*|(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| := changeFrame ξ
    _ ≤ conversion*(gain*h^(if coarseUnits then par.η else par.detLoss)) := mul_le_mul (each idx) bad (abs_nonneg _) nn
    _ = _ := (mul_assoc _ _ _).symm

#print axioms OriginalTerminalTemplates.Anchors.registered_material_moment_word_cost



/-- Read a physical sheet from the full cubature node. The other coordinates
of the same Gaussian product remain part of its native moment law. -/
def OriginalRadialSheetReading.momentFrequency
    {i : L} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {xm : M} {radius : ℝ}
    {R : OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (ordinaryLaw i))
      (nativeRadialBodies (ordinaryBody i)) radius xm} {j : Fin R.packet.count}
    (reading : OriginalRadialSheetReading (book:=cbk) R j) (z₀ : X)
    (arity : Fin R.packet.count → ℕ) (shape : R.packet.arity = fun k ↦ arity k+1)
    (node : radialMomentBody arity) : StrongDual ℝ X :=
  let angle := radialMomentCommonRead R.packet.sheet R.packet.arity arity shape
  let u := nativeRadialSourceSplit _ (reading.take (R.packet.key j (angle node))).val
  let jet := frozen_mean_jet R.normal (reading.frozen.mark,reading.frozen.action) z₀
  (1+radius*(u.2+1/2)) • reading.live.directionAt (book:=cbk) jet radius u.1

theorem OriginalRadialSheetReading.measurable_momentFrequency
    {i : L} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {xm : M} {radius : ℝ}
    {R : OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (ordinaryLaw i))
      (nativeRadialBodies (ordinaryBody i)) radius xm} {j : Fin R.packet.count}
    (reading : OriginalRadialSheetReading (book:=cbk) R j) (z₀ : X) (hz : z₀ ∈ R.packet.window)
    (arity : Fin R.packet.count → ℕ) (shape : R.packet.arity = fun k ↦ arity k+1) :
    Measurable (reading.momentFrequency z₀ arity shape) :=
  (reading.reference z₀ hz).2.2.1.comp ((materialSheetKey_continuous _ _ j).measurable.comp
    (radialMomentCommonRead R.packet.sheet R.packet.arity arity shape).measurable)

private theorem four_registered_occurrences_mass {Letter : Type*} [DecidableEq Letter]
    (sign : Fin 4 → Fin 3) (letters : Fin 4 → Letter) :
    let word := quarticOccurrenceWord sign letters
    (∑ a∈word.support, |(word a:ℝ)|) ≤ 4 := by
  classical
  intro word
  let term := fun (a : Letter) (i : Fin 4) ↦
    if letters i = a then (quarticOccurrenceSign (sign i):ℝ) else 0
  have evaluate (a : Letter) : (word a:ℝ) = ∑ i : Fin 4,term a i := by
    simp only [word,quarticOccurrenceWord,Finsupp.finsetSum_apply,Finsupp.single_apply,Int.cast_sum,term]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all
  have each (i : Fin 4) : ∑a∈word.support,|term a i| ≤ 1 := by
    have one : |(quarticOccurrenceSign (sign i):ℝ)| ≤ 1 := by
      generalize sign i = sg
      fin_cases sg <;> norm_num [quarticOccurrenceSign]
    have value (a : Letter) : |term a i| = if letters i=a then |(quarticOccurrenceSign (sign i):ℝ)| else 0 := by
      by_cases same : letters i=a <;> simp [term,same]
    simp_rw [value]
    by_cases present : letters i ∈ word.support
    · simpa [present] using one
    · simp [present]
  calc
    _ ≤ ∑ a∈word.support,∑ i : Fin 4,|term a i| := by
      apply Finset.sum_le_sum
      intro a _
      rw [evaluate]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin 4,∑ a∈word.support,|term a i| := Finset.sum_comm
    _ ≤ ∑ _i : Fin 4,(1:ℝ) := Finset.sum_le_sum (fun i _ ↦ each i)
    _ = 4 := by norm_num

/-- The receivers use an isometric trivialization of the actual kernel at
the donor's reference point, obtained from the dimension witnessed by the
original Gaussian menu. -/
noncomputable def MaterialHaarRoom.actualKernelCoordinates
    {F₁ : M → Y} {e : OpenPartialHomeomorph M X} {σ₁ : ℝ}
    {N₁ : NormalMeanChart S h F₁ e σ₁} {y : X}
    {K : Type*} {ν : K → ∀ k,Measure (NativeMarkSource 96 k)} {sets : K → ∀ k,Set (NativeMarkSource 96 k)}
    (P : MaterialHaarRoom ν sets N₁ y) (z₀ : X) (hz : z₀ ∈ P.window) :
    (N₁.row z₀).ker ≃ₗᵢ[ℝ] X :=
  let dim : Module.finrank ℝ (N₁.row z₀).ker = n :=
    (P.menu z₀ hz).coordinates.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin
  ((stdOrthonormalBasis ℝ (N₁.row z₀).ker).reindex (finCongr dim)).repr

#print axioms OriginalRadialSheetReading.measurable_momentFrequency
#print axioms MaterialHaarRoom.actualKernelCoordinates

/-- A pair of actual leaves of each registered mixed test is purchased on
the original node product. All other leaf frequencies use the same first
reference point. The deterministic interferer can contain all those leaves. -/
theorem OriginalTerminalTemplates.Anchors.charged_mixed_test_price
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i)) (spatial : 2 ≤ n) (coarseUnits : Bool := false) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧ ∀ inverseBound gain : ℝ, 1 ≤ inverseBound → 0 ≤ gain → ∃ fee > 0,
    ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage, ∀ h₀ : ℝ,
      0 < h₀ → h₀ ≤ 1 → h₀^(par.η/2) < ε₀ →
    ∀ {Letter : Type*} [Fintype Letter] [DecidableEq Letter]
      {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} (own : Letter → L) (anchor : Letter → M)
      (R : ∀ a,OriginalSpatialSiteRoom (h:=qFrame) site (own a) j₀ met (nativeRadialLaws (ordinaryLaw (own a)))
        (nativeRadialBodies (ordinaryBody (own a))) ((r/2)*h₀^par.β) (anchor a))
      (trace : ∀ a,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R a) true)
      (sheet : ∀ a,Fin (R a).packet.count) (arity : ∀ a,Fin (R a).packet.count → ℕ)
      (shape : ∀ a,(R a).packet.arity=fun j ↦ arity a j+1) (fine : Letter → Bool)
      (centers : Letter → X) (halo : ℝ)
      (coord : Letter → Letter → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X),
      let zone := chargedVisibleClusterZone site.chart own centers (fun a ↦ (R a).packet.window) halo
      let ref := fun a k ↦ (site.chart (own k)) ((site.chart (own a)).symm (centers a))
      let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
      let chartRead := fun a k ↦ if a=k then idv else
        if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
      let freq := fun a k ↦ if ref a k ∈ (R k).packet.window then
        fun t : radialMomentBody (arity k) ↦ chartRead a k
          (((trace k).registered_sheet (anchors:=bank) (sheet k)).momentFrequency (ref a k) (arity k) (shape k) t)
        else fun _ ↦ 0
      ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Letter), (some sg,letters) ∈ registeredClusterTests zone →
        let word := quarticOccurrenceWord sg letters
        let fast := if coarseUnits then false else decide (∃ l∈word.support,fine l=true)
        let wave := fun t : Bool ↦ if t then h₀^(blockExponent stage+2*par.β) else h₀^(blockExponent stage)
        let coeff := fun l ↦ (word l:ℝ)*(wave fast/wave (fine l))
        ∃ a∈word.support, ∃ b∈word.support, a≠b ∧
          ∃ visible : ref a a ∈ (R a).packet.window,
          let frame := (R a).packet.actualKernelCoordinates (ref a a) visible
          (∀ k, Measurable (freq a k)) ∧
          ∀ shift : StrongDual ℝ X,
            ((radialMomentHaar (arity a)).prod (radialMomentHaar (arity b))).real
              {t | |(materialGridCenterMatrix j₀ dual basis ((R a).normal.row (ref a a)) frame
                (shift+coeff a • freq a a t.1+coeff b • freq a b t.2)).det| ≤ gain*h₀^(if coarseUnits then par.η else par.detLoss)} ≤
              ((radialOtherSheetMass (arity a) (sheet a)).toReal*(radialOtherSheetMass (arity b) (sheet b)).toReal)*
                (fee*h₀^(exponent*par.η-2*(dᵥ:ℝ)*par.β)) := by
  classical
  obtain ⟨ε₀,opened,order,dimension,orderPos,dimensionPos,positive,purchase⟩ :=
    bank.registered_material_moment_word_cost rp dual basis windows smoothShape spatial coarseUnits
  refine ⟨ε₀,opened,order,dimension,orderPos,dimensionPos,positive,?_⟩
  intro inverseBound gain hbound hg
  obtain ⟨fee,costPos,paid⟩ := purchase inverseBound gain (zero_le_one.trans hbound) hg
  refine ⟨fee,costPos,?_⟩
  intro stage par h₀ pos small thin Letter fin dec site own anchor R trace sheet arity shape fine centers halo
    coord zone ref idv chartRead freq sg letters tested word fast wave coeff
  have multiple : 1 < word.support.card := (Finset.mem_filter.mp tested).2.2
  obtain ⟨a,ha,b,hb,distinct⟩ := Finset.one_lt_card.mp multiple
  have visible (l k : Letter) (hl : l ∈ word.support) (hk : k ∈ word.support) :
      ref l k ∈ (R k).packet.window := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hl)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hk)
    exact (Finset.mem_filter.mp ((Finset.mem_filter.mp tested).2.1 i j)).2.2.1
  have va := visible a a ha ha
  have vb := visible a b ha hb
  refine ⟨a,ha,b,hb,distinct,va,?_⟩
  intro frame
  refine ⟨?_,?_⟩
  · intro k
    by_cases whereRead : ref a k ∈ (R k).packet.window
    · simpa only [freq,if_pos whereRead] using
        (chartRead a k).continuous.measurable.comp
          (((trace k).registered_sheet (anchors:=bank) (sheet k)).measurable_momentFrequency
            (ref a k) whereRead (arity k) (shape k))
    · simpa only [freq,if_neg whereRead] using
        (measurable_const : Measurable (fun _ : radialMomentBody (arity k) ↦ (0 : StrongDual ℝ X)))
  · intro shift
    have capped : ‖(chartRead a b).symm.toContinuousLinearMap‖ ≤ inverseBound := by
      dsimp only [chartRead]
      rw [if_neg distinct]
      split
      · assumption
      · exact (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=StrongDual ℝ X)).trans hbound
    have raw := paid stage par h₀ pos small thin (R a) (R b) (trace a) (trace b) (sheet a) (sheet b)
      (ref a a) va (ref a b) vb (chartRead a b) capped (arity a) (arity b) (shape a) (shape b)
      word fine (four_registered_occurrences_mass sg letters) a ha b hb distinct frame shift
    simpa only [freq,if_pos va,if_pos vb,chartRead,if_pos rfl,idv,ContinuousLinearEquiv.refl_apply,
      OriginalRadialSheetReading.momentFrequency,map_smul] using raw

#print axioms OriginalTerminalTemplates.Anchors.charged_mixed_test_price

/-- With `coarseUnits := true` the determinant is tested in coarse units
at exponent η, as required for a measured center. The default tests each
word at its fastest wavelength with exponent detLoss.
One choice of the original positive Gaussian moment packets works on both
charged meshes. Its ordinary ratios and all mixed determinants are evaluated
on the same cubature nodes and original registered sheet laws. -/
theorem OriginalTerminalTemplates.Anchors.exists_charged_mixed_grid_packets [DecidableEq L]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i)) (spatial : 2 ≤ n)
    (sheets arityCap : ℕ) (inverseBound gain : ℝ) (boundOne : 1 ≤ inverseBound) (gainNN : 0 ≤ gain) (coarseUnits : Bool := false) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧ ∃ single pair : ℝ≥0, ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage,
      ∀ {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}, site.amplitude^(par.η/2)<ε₀ →
      ∀ (own : M→L) (R : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (own p) j₀ met
          (nativeRadialLaws (ordinaryLaw (own p))) (nativeRadialBodies (ordinaryBody (own p)))
          ((r/2)*site.amplitude^par.β) p) (E₀ : ReachedGaussianPartition R)
        (trace : ∀p,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R p) true)
        (w : ℝ) (bumps : E₀.PhysicalBumps R w) (widths : ∀x,E₀.width x≤16*w)
        (step : Fin 2 → {s:ℝ // 0<s}) (degree slots : ℕ) (reserve : ℝ≥0),
        0 < reserve → (∀i:↥E₀.labels,(R i.val).packet.count≤sheets) →
        ∀ (arity : ∀i:↥E₀.labels,Fin (R i.val).packet.count → ℕ)
          (shape : ∀i,(R i.val).packet.arity=fun j ↦ arity i j+1),
          (∀i j,arity i j≤arityCap) → (∀i,RadialMomentStrata (arity i) degree slots reserve) →
        ∀ halo : ℝ, 0 ≤ halo → halo ≤ w →
        let Sites := fun t:Fin 2 ↦ Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t)
        let Node := Σt:Fin 2,Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t) × Fin slots
        let centers := fun a : Node ↦ physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
        let owner := fun a : Node ↦ own a.2.1.val
        let zone := chargedVisibleClusterZone site.chart owner centers (fun a ↦ (R a.2.1.val).packet.window) halo
        let ref := fun (a k : Node) ↦ (site.chart (owner k)) ((site.chart (owner a)).symm (centers a))
        let ticket := fun a : Node ↦ a.2.2.1.1
        let mass := fun a : Node ↦ radialMomentHaar (arity a.2.1)
        let reading := fun a : Node ↦ (trace a.2.1.val).registered_sheet (anchors:=bank) (ticket a)
        let ratio := fun a : Node ↦ (R a.2.1.val).packet.fieldRatio (ticket a) (centers a) ∘
          (R a.2.1.val).packet.key (ticket a) ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
            (R a.2.1.val).packet.arity (arity a.2.1) (shape a.2.1)
        let cap := ⌈∑t:Fin 2,((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)*
          (2*(halo/(step t:ℝ))+5)^n⌉₊
        let h₀ := site.amplitude
        let cost₁ := (single:ℝ)*h₀^(par.η-par.β)
        let cost₂ := (pair:ℝ)*h₀^(exponent*par.η-2*(dᵥ:ℝ)*par.β)
        Real.exp 1*(cost₁/reserve+cost₂/(reserve:ℝ)^2)*
          ((4*(Fintype.card (Option (Fin 4→Fin 3))*cap^4):ℕ)+1:ℝ) < 1 →
        ∀ (coord : Node → Node → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X) (fine : Node → Bool),
        let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
        let chartRead := fun a k ↦ if a=k then idv else
          if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
        let rf := fun a k ↦ if ref a k ∈ (R k.2.1.val).packet.window then
          fun t : radialMomentBody (arity k.2.1) ↦ chartRead a k ((reading k).momentFrequency
            (ref a k) (arity k.2.1) (shape k.2.1) t) else fun _ ↦ 0
        let wave := fun t : Bool ↦ if t then h₀^(blockExponent stage+2*par.β) else h₀^(blockExponent stage)
        ∃ packets : ∀ t:Fin 2,∀ v:Sites t, RadialFixedMomentPacket (arity v.1) degree slots,
          let draw := fun a : Node ↦ (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
          (∀ a, a∈zone a → draw a ∉ spectralFailure (ratio a) (h₀^par.η)) ∧
          ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
            (some sg,letters) ∈ registeredClusterTests zone →
            let word := quarticOccurrenceWord sg letters
            let fast := if coarseUnits then false else decide (∃ l∈word.support,fine l=true)
            ∃ a∈word.support, ∃ visible : ref a a ∈ (R a.2.1.val).packet.window,
              let frame := (R a.2.1.val).packet.actualKernelCoordinates (ref a a) visible
              gain*h₀^(if coarseUnits then par.η else par.detLoss) < |(materialGridCenterMatrix j₀ dual basis ((R a.2.1.val).normal.row (ref a a))
                frame (∑ k∈word.support,((word k:ℝ)*(wave fast/wave (fine k))) • rf a k (draw k))).det| := by
  classical
  obtain ⟨ε₀,thinPos,order,dimension,orderPos,dimPos,positive,price⟩ :=
    bank.charged_mixed_test_price rp dual basis windows smoothShape spatial coarseUnits
  obtain ⟨fee,feePos,mixedPrice⟩ := price inverseBound gain boundOne gainNN
  obtain ⟨sheetMass,massOne,upper⟩ := finite_radial_sheet_masses sheets arityCap
  let single : ℝ≥0 := (sheetMass*(bank.ordinaryRatioBudget/(r/2))).toNNReal
  let pair : ℝ≥0 := ((sheetMass*sheetMass)*fee).toNNReal
  refine ⟨ε₀,thinPos,order,dimension,orderPos,dimPos,positive,single,pair,?_⟩
  intro stage par site thin own R E₀ trace w bumps widths step degree slots reserve reservePos count arity shape
    within strata halo nonnegative inside Sites Node centers owner zone ref ticket mass reading ratio cap h₀ cost₁ cost₂
    dependency coord fine idv chartRead rf wave
  let pow₁ := h₀^(par.η-par.β)
  let pow₂ := h₀^(min (1/(2*(order:ℝ))) (1/(4*(n:ℝ)))*par.η-2*(dimension:ℝ)*par.β)
  have p₁ : 0 ≤ pow₁ := Real.rpow_nonneg site.positive.le _
  have p₂ : 0 ≤ pow₂ := Real.rpow_nonneg site.positive.le _
  have c₁ : 0 ≤ cost₁ := mul_nonneg single.property p₁
  have c₂ : 0 ≤ cost₂ := mul_nonneg pair.property p₂
  let one : ℝ≥0 := ⟨cost₁,c₁⟩
  let two : ℝ≥0 := ⟨cost₂,c₂⟩
  have original (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node)
      (ok : (some sg,letters) ∈ registeredClusterTests zone) :=
    mixedPrice stage par h₀ site.positive site.small thin owner (fun a : Node ↦ a.2.1.val)
      (fun a ↦ R a.2.1.val) (fun a ↦ trace a.2.1.val) ticket (fun a ↦ arity a.2.1)
      (fun a ↦ shape a.2.1) fine centers halo coord sg letters ok
  let first := fun e : QuarticStratumTest Node ↦ match e.1 with
    | none => e.2 0
    | some s => if ok : (some s,e.2) ∈ registeredClusterTests zone then (original s e.2 ok).choose else e.2 0
  let stress := fun (e : QuarticStratumTest Node) (j : Fin n) ↦
    if ok : ref (first e) (first e) ∈ (R (first e).2.1.val).packet.window then
      (((R (first e).2.1.val).packet.actualKernelCoordinates (ref (first e) (first e)) ok).symm (basis j) : S)
    else 0
  let fastest := fun e : QuarticStratumTest Node ↦ match e.1 with
    | none => wave false
    | some sg => wave (if coarseUnits then false else decide (∃ k∈(quarticOccurrenceWord sg e.2).support,fine k=true))
  have measures (e : QuarticStratumTest Node) (k : Node) : Measurable (rf (first e) k) := by
    by_cases vis : ref (first e) k ∈ (R k.2.1.val).packet.window
    · simpa only [rf,if_pos vis] using (chartRead (first e) k).continuous.measurable.comp
        ((reading k).measurable_momentFrequency (ref (first e) k) vis (arity k.2.1) (shape k.2.1))
    · simp only [rf,if_neg vis]
      exact measurable_const
  have singles (a : Node) : (mass a).real (spectralFailure (ratio a) (h₀^par.η)) ≤ one := by
    have centerIn : centers a ∈ (R a.2.1.val).packet.window := by
      apply (R a.2.1.val).subset
      apply ((E₀.buffer a.2.1.val).2 ?_).1
      exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) (step a.1) _).mp a.2.2.1.2.property
    have paid := (trace a.2.1.val).ordinary_moment_word_cost (bank:=bank) par site.positive site.small
      (half_pos rp) (ticket a) (arity a.2.1) (shape a.2.1) (centers a) centerIn
    have sheetBound := (upper (arity a.2.1) (count a.2.1) (within a.2.1) (ticket a)).1
    have quota : 0 ≤ bank.ordinaryRatioBudget/(r/2) :=
      div_nonneg (zero_le_one.trans bank.ordinaryRatioBudget_spec.1) (half_pos rp).le
    exact paid.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right sheetBound quota).trans
      (Real.le_coe_toNNReal _)) p₁)
  have pairs (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node) (ok : (some sg,letters)∈registeredClusterTests zone) :
      let e : QuarticStratumTest Node := (some sg,letters)
      let word := quarticOccurrenceWord sg letters
      let coeff := fun k ↦ (word k:ℝ)*(fastest e/wave (fine k))
      ∃ a∈word.support,∃ b∈word.support,a≠b ∧ ∀ shift : StrongDual ℝ X,
        ((mass a).prod (mass b)).real {z | |(nativeRegisteredPencilMatrix j₀ dual (stress e)
          (shift+coeff a • rf (first e) a z.1+coeff b • rf (first e) b z.2)).det| ≤ gain*h₀^(if coarseUnits then par.η else par.detLoss)} ≤ two := by
    intro e word coeff
    let a := (original sg letters ok).choose
    have ha := (original sg letters ok).choose_spec
    obtain ⟨b,hb,diff,visible,_,costed⟩ := ha.2
    have fixed : first e = a := by simp only [first,e,dif_pos ok,a]
    refine ⟨a,ha.1,b,hb,diff,?_⟩
    intro shift
    have sold := costed shift
    rw [materialGridCenterMatrix_registered] at sold
    have aCap := (upper (arity a.2.1) (count a.2.1) (within a.2.1) (ticket a)).1
    have bCap := (upper (arity b.2.1) (count b.2.1) (within b.2.1) (ticket b)).1
    have less := mul_le_mul aCap bCap ENNReal.toReal_nonneg (zero_le_one.trans massOne)
    trans ((radialOtherSheetMass (arity a.2.1) (ticket a)).toReal*
      (radialOtherSheetMass (arity b.2.1) (ticket b)).toReal)*(fee*pow₂)
    · simpa only [coeff,fastest,e,stress,fixed,dif_pos visible,Prod.fst,Prod.snd] using sold
    · rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right less feePos.le).trans
        (Real.le_coe_toNNReal _)) p₂
  obtain ⟨packets,ordinaryPassed,allPassed,_⟩ := E₀.registered_visible_radial_moment_grids R w bumps widths
    step degree slots sheets reserve count arity shape reservePos strata halo nonnegative inside
    (fun _ ↦ dual) stress ratio (fun e ↦ rf (first e)) (fun a ↦ wave (fine a)) fastest
    (h₀^par.η) (gain*h₀^(if coarseUnits then par.η else par.detLoss)) one two measures singles pairs dependency
  refine ⟨packets,ordinaryPassed,?_⟩
  intro sg letters tested word fast
  let a := (original sg letters tested).choose
  have ha := (original sg letters tested).choose_spec
  obtain ⟨b,_,_,visible,_,_⟩ := ha.2
  refine ⟨a,ha.1,visible,?_⟩
  intro frame
  rw [materialGridCenterMatrix_registered]
  have fixed : first (some sg,letters) = a := by simp only [first,dif_pos tested,a]
  simpa only [first,fastest,stress,word,fast,dif_pos tested,dif_pos visible,a] using allPassed sg letters tested

#print axioms OriginalTerminalTemplates.Anchors.exists_charged_mixed_grid_packets

end OriginalMixedMomentCost

end RegisteredMixedCenterPlacement

section BufferedRadialInstallation

open Function MeasureTheory Module Filter Matrix CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01
  CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09 GlobalEmbedding.Upgrade GaussianPrimary
  GlobalEmbedding.Paper.SymmetricSquareNorms Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget Incidence.ActualCopies
  Installation.PolarGap Correction.IntegerCarriers
open scoped AtlasParameterInstances BigOperators Classical MeasureTheory InnerProductSpace TensorProduct Bundle
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option quotPrecheck false

variable {pos : 0 < n}
local notation "Model" => CriticalEmbedding.E n
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb
variable (b : Module.Basis (Fin n) ℝ Model) («D» : NativeInventory IM M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → Amb} (seed : UnitReferenceSeed (E := Model) f)
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
local notation "Label" => Fin (4*n)
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation "accel" B:arg sprayParam:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode sprayParam) y i
local notation "Site" => RetainedSite n («D».beforePulse+1)


variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → Amb) (χ : Site → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
  (fields : ReferencePulseFields (f := f) weight weak)
local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
variable (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → Arr)
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B)
  (parameter : Parameter) (u : M → Amb)
variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray parameter u}
local notation "bCount" => «D».beforePulse
variable (rawSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : Site → Set M) (copies : ClosedCopyPrograms «D».name core d ds)
variable {rawSmooth core copies}
local notation "ψ" => originalPaidCopyWeight core copies
local notation "ord" t:arg => (fun i : Fin bCount => prefixRatio t i.castSucc)
local notation "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation "termR" τ:arg t:arg => totalRatio τ t
local notation "debit" held:arg τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation "Φ" => solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε
variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}
variable {qFrame : ℕ} {names : Fin qFrame≃Fin bCount⊕(Unit⊕Fin ((2*n-1)-n))}
variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀:Vg≃ₗ[ℝ]SymmetricSquare Model} {basis₀:Basis (Fin n) ℝ Model} {met:Vg≃L[ℝ]StrongDual ℝ Vg}
  {eb:Basis (Fin n) ℝ Model} {chart:«ι»→M} {R:ℝ}
local notation "baseCore" i:arg =>
  nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B parameter (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)
local notation "unitLaws" => (fun (i:«ι») (_:baseCore i) k => (volume : Measure (NativeMarkSource 96 k)))
local notation "unitBodies" => (fun (i:«ι») (_:baseCore i) k => nativeSamplingUnitBall k)
variable {cbk:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
  (fields:=fields) j₀ basis₀ chart met eb unitLaws unitBodies R} {hR:0<R}

private theorem paidRowAtCap {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (C:{s:ℝ//0<s}) {h:ℝ} (hp:0<h) (cap:h≤originalChargedGridRowCap par C) :
    OriginalChargedRowReturnAt par C h :=
  ⟨cap,(originalChargedGridRowCap_spec par C).2.2 h hp cap⟩

/-- The outer sampling template is fixed. Its inner copy provides the
actual anchor bank in the radial windows, including the positive-stage
charge callback. The larger quadratic window therefore remains available
for the determinant conversion after all installed stages are selected. -/
def OriginalTerminalTemplates.HalfRadiusInstallation
    (outerBook:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) j₀ basis₀ chart met eb unitLaws unitBodies R)
    (positiveR : 0<R) (tol:ℝ) : Prop :=
    let r := R/2
    let book := outerBook.halfRadius positiveR
    (∀ i side room,(outerBook.template i side room).QuadraticWindows) ∧
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.sampledBookPrices true ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
      quote.AngularStageLaw (anchors:=bank) true ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>0,∀ (parAt:∀k,PhysicalFeedbackParameters n k) (degrees:ℕ→ℕ),
      let par:=parAt 0
      ∃ slots:ℕ→ℕ,∃ reserve velocity:ℕ→ℝ,
        (∀k,0<slots k ∧ 0<reserve k ∧ 0<velocity k ∧ ∀c≤∑i:«ι»,Fintype.card (bank.Label i true),
          ∀arity:Fin c→ℕ,(∀j,arity j≤bank.momentArityBound)→
            RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
            Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k)≤velocity k) ∧
      let observer:=fun k=>quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
      ∃coord:ℝ,∃angular:ℕ→ℝ,bank.RadialAngularInventory degrees observer coord angular ∧
      ∀ K tolerance:ℝ,0≤K→0<tolerance→
      ∀ costs:ℕ→NativeGridSeedCosts,
      let detPrice:=fun k=>commonMaterialDeterminantPrice (costs k).determinant
      ∀ charges : RegisteredRadialCharges,
      let entry:=fun k slow joint eps=>(charges.cap atlas geometry (parAt k) slow joint eps:ℝ)
      let accept:=fun upperBound:ℝ =>
        ∃ taylorEntry>0,taylorEntry≤min 1 upperBound ∧ taylorEntry≤originalChargedMeshCap atlas geometry 0 ∧
          taylorEntry≤originalChargedGridRowCap par (detPrice 0) ∧
          (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
            let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
            K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ)) ∧
        (((9/8:ℝ)<((degrees 0+1:ℕ):ℝ)*par.β) → ∀h:ℝ,0<h→h≤taylorEntry→
          quote.RadialPrimaryBudget geometry par p N J (degrees 0) quote.initialSlowFee quote.initialJointFee
            (angular 0) coord tolerance h) ∧
        let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J)
          (min taylorEntry (quote.initialRadialDensityEntry geometry par))
        ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
          (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
          (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
            quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
        ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
        ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
          let initial:=weightInitialAllowance request mc
          let hp:=weightInitialAllowance_pos req mcPos
          let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
          let h₀ := installedQuarticAmplitude atlas chosen initial room positive
          ((0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
            ∀ budget:ℕ→ℝ,budget 0=initial 0 →
              installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
              ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
                amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
                128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧
            (∀h:ℝ,0<h→h≤h₀→registeredReturnAt true
              (entry 0 quote.initialSlowFee quote.initialJointFee tolerance) h (OriginalChargedRowReturnAt par (detPrice 0) h)) ∧
            ((9/8:ℝ)<((degrees 0+1:ℕ):ℝ)*par.β → ∀h:ℝ,0<h→h≤h₀→
              quote.RadialPrimaryBudget geometry par p N J (degrees 0) quote.initialSlowFee
                quote.initialJointFee (angular 0) coord tolerance h)) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
            ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
            ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
            ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
              (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η
              (1+32) Λ geometricEntry H maxμ ∧
            ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
            ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
            ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
              ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
              ∃ μpos:0<A*totalRatio τ t,∃ μone:A*totalRatio τ t≤1,A*totalRatio τ t≤maxμ ∧
              quote.RadialDensityWindowsWithRowPrices (positiveCost:=some (fun k slow joint eps h=>
                 let parₖ:=parAt k
                 let depthₖ:=nativeGridFeedbackDepth n k
                 let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
                   (chosen.block (k+1)).grade) depthₖ (0:Fin 2).castSucc+3
                 registeredReturnAt true (entry k slow joint eps) h (OriginalChargedRowReturnAt parₖ (detPrice k) h) ∧
                 ((9/8:ℝ)<((degrees k+1:ℕ):ℝ)*parₖ.β →
                   quote.RadialPrimaryBudget geometry parₖ (depthₖ-520) (observer k) orders (degrees k)
                     slow joint (angular k) coord eps h))) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=parameter)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
                geometry parAt (fun k h=>r*h^(parAt k).β) μpos μone initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      ∀ upperBound>0,accept upperBound

include hh rawSmooth in
/-- Choose the radial stage and the correction history without opening a
second existential sampling book. All radii restrict the same cells. -/
theorem OriginalTerminalTemplates.HalfRadiusQuotes.installed
    {tol:ℝ} (sample:cbk.HalfRadiusQuotes hR tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (metricPos : ∀ v:Vg,v≠0→0<met v v)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm parameter)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
    cbk.HalfRadiusInstallation (g₀:=g₀) (h₇:=h₇) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
      (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) hR tol := by
  classical
  let r := R/2
  let book := cbk.halfRadius hR
  have isHaar : ∀ i l k, (unitLaws i l k).IsAddHaarMeasure := fun _ _ _ ↦ inferInstance
  have compact : ∀ i l k, IsCompact (unitBodies i l k) := fun _ _ k ↦ nativeSamplingUnitBall_compact k
  have mass : ∀ i l k, 0 < unitLaws i l k (unitBodies i l k) := fun _ _ k ↦ nativeSamplingUnitBall_pos k volume
  obtain ⟨largest,kernelOk,full,δ₁,hδ,small,bank,fit,paid,uniform,
    physical,hphys,γ,hγ,scalar,hs,quotes⟩ := sample
  have cash : bank.sampledBookPrices true :=
    ⟨paid,fun i side room ↦ (cbk.template i side room).quadraticWindows_smaller
      (largest i side room) r (half_pos hR) (half_le_self hR.le)⟩
  have sampling : OriginalGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart)
      (met:=met) (eb:=eb) (laws:=unitLaws) (bodies:=unitBodies) (names:=names) (atlas:=atlas)
      (g:=g) (spray:=spray) (q:=parameter) (fields:=fields) r tol :=
    ⟨book.orbitBook (tensor:=j₀),kernelOk,full,book,δ₁,hδ,small,bank,fit,paid⟩
  obtain ⟨geometry,cover⟩:=exists_original_mixed_price_geometry (atlas:=atlas) chart charts
  obtain ⟨cap₂,capPos,capOne,smoothing⟩:=exists_original_two_column_smoothing (q:=qFrame) g atlas j₀ tol tolPos
  refine ⟨largest,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,capPos,capOne,smoothing,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,radius,Lpos,αpos,rpos,rle,install⟩:=elect_full_quartic_polar_history_at_first_entries
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=parameter) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names) shapeOrder unitCutoff refSmooth refImm regular
    ranged hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨L,α,min radius cap₂,Lpos,αpos,lt_min rpos capPos,(min_le_left _ _).trans rle,min_le_right _ _,?_⟩
  intro guard hg fits comparison velocity
  have roomSmooth := min_le_right radius cap₂
  obtain ⟨chosen,ordinary,source,grade,collar,rooms,charge,hcharge,purchase⟩:=
    install guard hg (fits.trans (min_le_left _ _)) comparison velocity
  obtain ⟨M₀,hM₀,law,buy⟩ := quotes
  obtain ⟨quote,same,allOrders⟩ := buy ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade)
  have allStages : quote.AngularStageLaw (anchors:=bank) true := by
    refine ⟨?_,allOrders,uniform⟩
    rw [same]
    exact law
  refine ⟨chosen,ordinary,source,grade,collar,rooms,charge,hcharge,quote,allStages,?_⟩
  intro depth p N J sheetFees
  have orders:=
    (PaidMaterialGrades.fixedFlight n).orders 0 (chosen.block 1).grade
  have firstBound:1≤J:=orders.1
  have rawBound:J+514≤quarticFeedbackOrder (chosen.block 1).grade depth:=orders.2
  have roomBound:max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth:=by omega
  refine ⟨?_,roomBound,?_⟩
  · change (chosen.block 1).grade+2*(depth+1)+p+5≤
      (chosen.block 1).grade+p+3+2*(depth+1)+3
    omega
  have fullPositive:1≤fullOrder:=by
    exact (show 1≤physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1 by omega).trans (le_max_right _ _)
  obtain ⟨needed,neededOne,early,hEarly,terminal⟩:=
    original_fixed_collar_curvature_purchase (hh:=hh) (seed:=seed) (spray:=spray) (q:=parameter)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=collar) (names:=names) (rooms:=rooms)
      j₀ basis₀ refSmooth refImm solved hd hsf hds fields.1 chart charts tol tolPos tol tolPos
      fullOrder (max 1 (J+513)) fullPositive charge hcharge.le regular ranged outer layer
  refine ⟨early,hEarly,?_⟩
  intro parAt degrees par
  choose slots hslots reserves hres velocities hvel layouts using fun k:ℕ =>
    finite_radial_moment_layouts (∑i:«ι»,Fintype.card (bank.Label i true)) bank.momentArityBound (degrees k)
  refine ⟨slots,reserves,velocities,fun k=>⟨hslots k,hres k,hvel k,layouts k⟩,?_⟩
  intro observer
  obtain ⟨coord,angular,inventory⟩:=bank.radial_moment_jet_costs cash.1 degrees observer
  refine ⟨coord,angular,inventory,?_⟩
  intro K tolerance hK hTol costs detPrice
  intro charges entryAt accept cap capPos
  let sourceCap:=charges.cap atlas geometry par quote.initialSlowFee quote.initialJointFee tolerance
  let shared:=min cap (sourceCap:ℝ)
  have sharedPos:0<shared:=lt_min capPos sourceCap.property
  obtain ⟨angleCap,positive,_,spent⟩:=quote.radial_primary_moment_entry geometry par N J (degrees 0)
    quote.initialSlowFee quote.initialJointFee (angular 0) coord tolerance hTol
  let upperBound := min shared (min (originalChargedGridRowCap par (detPrice 0))
    (min angleCap (originalChargedMeshCap atlas geometry 0)))
  have upperPos : 0 < upperBound :=
    (lt_min sharedPos (lt_min (originalChargedGridRowCap_spec par (detPrice 0)).1
      (lt_min positive (originalChargedMeshCap_spec atlas geometry 0).1)))
  have returns:4<((depth:ℝ)+1)*(32*blockExponent 0/10000):=by
    have bought:=(nativeGridFeedbackDepth_spec n 0).1
    simp only [physicalFeedbackMargin,Nat.cast_add,Nat.cast_one] at bought
    dsimp only [depth]
    convert bought using 1 <;> push_cast <;> ring
  obtain ⟨rawEntry,rawPos,rawOne,remainder⟩:=
    exists_fixed_flight_taylor_entry (blockExponent_pos 0) ((blockExponent_le 0).trans (by norm_num)) depth returns
      K (128/33) tolerance hK (by norm_num) hTol
  let taylorEntry:=min rawEntry upperBound
  have taylorPos:0<taylorEntry:=lt_min rawPos upperPos
  have taylorOne:taylorEntry≤1:=(min_le_left _ _).trans rawOne
  have below : taylorEntry ≤ min 1 upperBound := le_min taylorOne (min_le_right _ _)
  have bothCap:taylorEntry≤shared:=below.trans ((min_le_right _ _).trans (min_le_left _ _))
  have referencePaid:taylorEntry≤sourceCap:=bothCap.trans (min_le_right _ _)
  have observable:taylorEntry≤min 1 cap:=le_min (below.trans (min_le_left _ _)) (bothCap.trans (min_le_left _ _))
  have combined:taylorEntry≤min (originalChargedGridRowCap par (detPrice 0))
        (min angleCap (originalChargedMeshCap atlas geometry 0)):=
    below.trans ((min_le_right _ _).trans (min_le_right _ _))
  have rowPaid:taylorEntry≤originalChargedGridRowCap par (detPrice 0):=combined.trans (min_le_left _ _)
  have both:taylorEntry≤min angleCap (originalChargedMeshCap atlas geometry 0):=combined.trans (min_le_right _ _)
  have angularPaid:taylorEntry≤angleCap:=both.trans (min_le_left _ _)
  have meshPaid:taylorEntry≤originalChargedMeshCap atlas geometry 0:=both.trans (min_le_right _ _)
  refine ⟨taylorEntry,taylorPos,observable,meshPaid,rowPaid,?_,
    fun gap h hp used=>spent gap h hp (used.trans angularPaid),?_⟩
  · intro h hh used x band w
    have lower:blockExponent 0≤x:=by
      rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
    have positiveWidth:0<w:=by dsimp only [w]; positivity
    have hz:Real.sqrt (h^x)=h^(x/2):=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
      congr 1
      ring
    have ratio:=(fixed_flight_scale_ratios (β:=par.β) hh (used.trans taylorOne) lower).1
    rw [show (blockExponent 0-2*(blockExponent 0/640))/2=
      blockExponent 0/2-blockExponent 0/640 by ring] at ratio
    apply remainder h hh (used.trans (min_le_left _ _)) (Real.sqrt (h^x)/w) (div_nonneg (Real.sqrt_nonneg _) positiveWidth.le)
    rw [hz]
    calc
      h^(x/2)/w=(128/33:ℝ)*(h^(x/2)/h^(blockExponent 0/2-blockExponent 0/640)):=by
        dsimp only [w]
        field_simp [(Real.rpow_pos_of_pos hh (blockExponent 0/2-blockExponent 0/640)).ne'] <;> ring
      _≤_:=mul_le_mul_of_nonneg_left ratio (by norm_num)
  intro pdeEntry
  let ceiling := min taylorEntry (quote.initialRadialDensityEntry geometry par)
  have ceilingPos : 0<ceiling := lt_min taylorPos (quote.initialRadialDensityEntry_pos geometry par)
  obtain ⟨Λ,hΛ,entry,hEntry,entryOne,bufferAt,fieldAt⟩:=quote.initial_entries (rooms:=rooms)
    (chosen.block 0).grade L α early guard 32 αpos hEarly.le hg.le tolPos (by norm_num)
  have density:=physicalSharedDensityEntry_spec par 32 atlas.radius sheetFees J (by norm_num) atlas.radius_pos
  obtain ⟨mc,mcPos,mcRoom,mcDensity,metric,respond⟩:=purchase entry pdeEntry hEntry (lt_min density.1 ceilingPos)
  refine ⟨Λ,hΛ,entry,hEntry,entryOne,bufferAt,fieldAt,mc,mcPos,mcRoom,mcDensity,metric,?_⟩
  intro request req initial hp G h₀
  obtain ⟨⟨firstPos,requested,geometryPaid,sourcePaid,budgets⟩,minimum,hmin,historyAt⟩:=respond request req
  have firstSmall : h₀ ≤ taylorEntry := sourcePaid.trans ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨⟨⟨firstPos,requested,geometryPaid,sourcePaid,?_⟩,fun h pos inc=>
    ⟨inc.trans (firstSmall.trans referencePaid),
      paidRowAtCap par (detPrice 0) pos (inc.trans (firstSmall.trans rowPaid))⟩,
    fun gap h pos inc=>spent gap h pos (inc.trans (firstSmall.trans angularPaid))⟩,
    max minimum needed,hmin.trans (le_max_left _ _),?_⟩
  · intro budget sameZero
    obtain ⟨fixed,state⟩:=budgets budget sameZero
    refine ⟨fixed,?_⟩
    intro amplitude ampPos reached
    have coverPrice:=state amplitude reached
    exact ⟨coverPrice.1,coverPrice.2,(density.2 amplitude ampPos (coverPrice.2.trans (min_le_left _ _))).2⟩
  intro held hheld
  have oldMin:minimum≤held:=(le_max_left _ _).trans hheld
  have newMin:needed≤held:=(le_max_right _ _).trans hheld
  obtain ⟨axis,haxis,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,hb,buy⟩:=
    historyAt held oldMin
  have gradePaid:max 1 (J+513)+1≤G:=by
    have actual:quarticFeedbackOrder (chosen.block 1).grade depth≤fullOrder:=by
      apply le_trans _ (le_max_right _ _)
      rw [(ordinary.prices 1).1]
      exact Nat.le_succ _
    exact (roomBound.trans actual).trans ((Nat.le_succ _).trans (le_max_left _ _))
  obtain ⟨H,hH,priced⟩:=terminal chosen initial hp guard hg G (le_max_left _ _) gradePaid held newMin
    L α axis initialPrice upper lower stages column bill fund haxis.le
    (by linarith only [hi]) hl hst.le hcol.le hb hist fees buy
  obtain ⟨maxμ,hμ,firstBand⟩:=fieldAt H hH.le
  refine ⟨axis,haxis,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,
    fees,bill,hb,H,hH,maxμ,hμ,firstBand,?_⟩
  intro ratioCap hr amplitudeCap ha
  obtain ⟨τ,hτ,tauCap,t,ht,maxA,hA,amax,fee,hfee,pick⟩:=
    priced ratioCap hr (min amplitudeCap (min 1 maxμ)) (lt_min ha (lt_min zero_lt_one hμ))
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,amax.trans (min_le_left _ _),fee,hfee,?_⟩
  intro amplitude ha
  obtain ⟨η,hη,u,pl,receipt⟩:=pick amplitude ha
  have ratioPos:0<totalRatio τ t:=mul_pos hτ.1 (Finset.prod_pos (fun i _=>(ht i).1))
  have ratioOne:totalRatio τ t≤1:=
    (mul_le_of_le_one_right hτ.1.le
      (Finset.prod_le_one₀ (fun j _=>(ht j).1.le) (fun j _=>(ht j).2))).trans hτ.2
  have ampCap:amplitude≤min 1 maxμ:=ha.2.le.trans (amax.trans (min_le_right _ _))
  have μpos:=mul_pos ha.1 ratioPos
  have μle:=mul_le_of_le_one_right ha.1.le ratioOne
  have μone:amplitude*totalRatio τ t≤1:=μle.trans (ampCap.trans (min_le_left _ _))
  have μmax:amplitude*totalRatio τ t≤maxμ:=μle.trans (ampCap.trans (min_le_right _ _))
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  have windows :=
    quote.windows_of_priced_history_with_row_prices (keepRows:=true) (sampleAll:=true) (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=parameter)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
      (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=amplitude)
      (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
      charts refSmooth solved (hmin.trans oldMin) ranged (fun i=>(layer i).1) refImm rad geom rot
      hd hsf hds fields.1 L α αpos metricPos isHaar compact mass paid tol tolPos fit
      initial hp guard hg axis initialPrice fullOrder G upper lower stages column bill hist fees
      comparison velocity ordinary allStages 32 early Λ entry H maxμ entryOne bufferAt firstBand
      μpos μone μmax geometryPaid sampling cap₂ (fits.trans roomSmooth) smoothing grade receipt
  have purchased:=quote.fixed_radial_density_windows_with_row_prices (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=parameter)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=amplitude)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt (fun k=>(parAt k).β) (fun k=>(parAt k).beta_pos.le)
    μpos μone initial hp guard hg L α axis initialPrice fullOrder G upper lower stages column bill
    hist fees comparison velocity ordinary (sourcePaid.trans ((min_le_right _ _).trans (min_le_right _ _))) windows
  refine quote.radial_windows_with_positive_caps_and_row_prices (anchors:=bank) (hh:=hh) (seed:=seed)
    (spray:=spray) (q:=parameter) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
    (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held)
    (τ:=τ) (A:=amplitude) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    geometry parAt (fun k h=>r*h^(parAt k).β) μpos μone initial hp guard hg L α axis initialPrice
    fullOrder G upper lower stages column bill hist fees _ ?_ purchased
  intro k slow joint eps heps
  let depthₖ:=nativeGridFeedbackDepth n k
  let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
    (chosen.block (k+1)).grade) depthₖ (0:Fin 2).castSucc+3
  obtain ⟨entryₖ,hₖ,_,angularBound⟩:=quote.radial_primary_moment_entry geometry (parAt k)
    (observer k) orders (degrees k) slow joint (angular k) coord eps heps
  have rowPos:0<originalChargedGridRowCap (parAt k) (detPrice k):=
    (originalChargedGridRowCap_spec (parAt k) (detPrice k)).1
  let sourceGate:=charges.cap atlas geometry (parAt k) slow joint eps
  let common:=min (originalChargedGridRowCap (parAt k) (detPrice k)) (sourceGate:ℝ)
  refine ⟨min entryₖ common,lt_min hₖ (lt_min rowPos sourceGate.property),?_⟩
  intro h pos used
  have paid:h≤common:=used.trans (min_le_right _ _)
  exact ⟨⟨paid.trans (min_le_right _ _),
    paidRowAtCap (parAt k) (detPrice k) pos (paid.trans (min_le_left _ _))⟩,
    fun gap=>angularBound gap h pos (used.trans (min_le_left _ _))⟩

#print axioms OriginalTerminalTemplates.HalfRadiusQuotes.installed

include hh rawSmooth in
/-- The preferred signed program supplies both radii. In particular the
observations in every radial trace will use the same inner template which
appears in the material moment price. -/
theorem PreferredMeasuredGaussianProgram.installed_half_radius_budgets
    (positive : ∀ v:Vg,v≠0→0<met v v)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (unitCutoff:∀ i y,|atlas.cutoff i y|≤1)
    (switch:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts:WholePaymentFirsts «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn:100≤n) (hz:z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices:GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      j₀ chart charts imm) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      ∃ R : ℝ, ∃ hR : 0<R,
      ∃ outerBook : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p)
        (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k=> (volume:Measure (NativeMarkSource 96 k)))
          (fun _ _ k=>nativeSamplingUnitBall k) R,
      ∃ tol>0, tol≤R/2 ∧ outerBook.HalfRadiusInstallation
        (g₀:=g₀) (h₇:=h₇) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
        (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) hR tol := by
  obtain ⟨E,V,B',opened,slab,smooth,normalized,comparison,live,old,hold,p,hp,
    regular,rotation,unit,reads,pair,stable,signs,complex,menus⟩ := program
  obtain ⟨rawRadius,κ,jets,total,geometry,hr,hκ,hjets,htotal,hgeometry,chartRooms,purchase⟩ := menus 1
  have outer:∀ i,tsupport (d i)⊆interior {x | ds i x=1}:=by
    intro i x hx
    have hχ:χ i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (χ i) (show χ i x≠0 by simpa only [hχ] using (one_ne_zero : (1:ℝ)≠0)))
  refine ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,?_⟩
  obtain ⟨R,hR,book,tol,ht,fit,sample⟩ := FiniteGaussianChartRooms.exists_half_radius_quotes
    (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
    (seed:=seed) (spray:=live) (parameter:=p) (fields:=fields) (atlas:=atlas) (names:=names) (g:=g)
    charts href imm old regular 1 rawRadius κ jets total geometry hr.le hκ.le chartRooms
    geom fields.1 rawSmooth hd hflag hsite solve.2.1 positive
  refine ⟨R,hR,book,tol,ht,fit,?_⟩
  exact OriginalTerminalTemplates.HalfRadiusQuotes.installed (hh:=hh) (seed:=seed)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sample ht charts positive unitCutoff href imm rad geom rotation switch ranged hflag hsite hd
    outer layer firsts hn hz solve prices

#print axioms PreferredMeasuredGaussianProgram.installed_half_radius_budgets

end BufferedRadialInstallation

section RegisteredTransportEnergy
open Endpoint.PrimaryGaussianTransport Endpoint.GaussianPrimary CriticalEmbedding.Phase1
  CriticalEmbedding.NewBatch06 GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open scoped BigOperators Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

/-- Read the carrier of the physical receiver through the metric used by
the original angular mark. The kernel condition makes the choice of right
inverse immaterial. Multiplication by I rotates the two real quadratures. -/
theorem _root_.CriticalEmbedding.Endpoint.registered_carrier_ground
    {S τ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ]
    {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    («D» : NormalMeanChart S q F e σ) (basis : Module.Basis τ ℝ S)
    (μ : ℝ) (G : X → Y) (frame : X → CriticalEmbedding.E q →L[ℝ] Y)
    (strength : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q) (x : X) (hx : x ∈ «D».domain)
    (row : «D».row x = physicalMaterialShapeRow «D».stress μ G frame strength x)
    (same : «D».frame x = (frame x).comp (strength x))
    (ξ : StrongDual ℝ X) (b : Fin 2 → StrongDual ℝ X)
    (null : ∀ t, b t ∈ (normedMixedStressPencil «D».stress («D».row x) ξ).ker)
    (a : Fin (criticalDim n)) :
    let rows := nativeAmbientRows basis «D».stress μ G frame strength
    let A := physicalStressArrays «D».stress G rows ξ
    Complex.I * (∑ i, A.carrier x a i * nativeRightColumn b i) =
      ((-«D».groundVector x ξ (b 1)) a:ℂ) + Complex.I*(«D».groundVector x ξ (b 0) a:ℂ) := by
  intro rows A
  let N := normalSynthesisMap «D».stress μ G frame strength x
  let B := physicalMaterialShapeRow «D».stress μ G frame strength x
  let h := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  let inv := metricRowRightInverse h B
  have onto : Function.Surjective B := by
    change Function.Surjective (physicalMaterialShapeRow «D».stress μ G frame strength x)
    rw [← row]
    exact «D».onto x hx
  have own (w : CriticalEmbedding.E q) : B (inv w) = w :=
    metricRowRightInverse_rightInverse h (fun t ht ↦ real_inner_self_pos.mpr ht) B onto w
  have component (t : Fin 2) :
      mixedStressCovector «D».stress ξ (b t) (rows x a) = «D».groundVector x ξ (b t) a := by
    let T := mixedStressCovector «D».stress ξ (b t)
    let coeff := metricRowCoefficient («D».metric x) («D».row x) T
    have back : coeff.comp («D».row x) = T := «D».groundVector_recovered hx ξ (b t) (null t)
    have lift : T.comp inv = coeff := by
      apply ContinuousLinearMap.ext
      intro w
      have read := congrArg (fun f : StrongDual ℝ S ↦ f (inv w)) back
      change coeff («D».row x (inv w)) = T (inv w) at read
      rw [row,own] at read
      exact read.symm
    change T (ambientStressRow basis N a) = _
    rw [ambientStressRow_read]
    change frame x (strength x ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm (T.comp inv))) a =
      «D».frame x ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm coeff) a
    rw [lift,same] <;> rfl
  have read : (∑ i, A.carrier x a i * nativeRightColumn b i) =
      (mixedStressCovector «D».stress ξ (b 0) (rows x a):ℂ) +
      (mixedStressCovector «D».stress ξ (b 1) (rows x a):ℂ)*Complex.I :=
    native_complex_symbol «D».stress ξ b (rows x a)
  rw [read,component 0,component 1]
  change _ = ((-(«D».groundVector x ξ (b 1) a):ℝ):ℂ) + _
  rw [Complex.ofReal_neg]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]

#print axioms CriticalEmbedding.Endpoint.registered_carrier_ground

/-- The centered material menu inherits the original frequency, damping,
weight and the two quadratures from its finite receiver table. -/
theorem _root_.CriticalEmbedding.Endpoint.registered_angular_transport_at_zero
    {P S τ κ Θ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ] [Fintype κ]
    {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    («D» : NormalMeanChart S q F e σ) (basis : Module.Basis τ ℝ S)
    (μ : ℝ) (G : X → Y) (frame : X → CriticalEmbedding.E q →L[ℝ] Y)
    (strength : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q)
    (H : P × X → Matrix (Fin n) (Fin n) ℂ) (ξ : P × X → StrongDual ℝ X)
    (Q : P × X → ℕ → (Fin n → MvPolynomial (Fin n) ℂ) → κ → MvPolynomial (Fin n) ℂ)
    (R : P × X → Matrix (Fin n) κ ℂ) (L : P × X → Matrix (Fin 2) κ ℂ)
    (right : P × X → Fin 2 → StrongDual ℝ X) (U : P × X → Matrix (Fin n) (Fin 2) ℂ)
    (b weight : P × X → ℝ) (order taylor : ℕ) {K Ω : Set (P × X)}
    (T : NativeMaterialBuffer K Ω) (op : IsOpen Ω) (sb : ContDiffOn ℝ ∞ b Ω)
    (bp : ∀ p ∈ Ω, 0 < b p) (key : Θ → P) (θ : Θ) (x : X)
    (hx : x ∈ «D».domain) (hp : (key θ,x) ∈ T.body)
    (row : «D».row x = physicalMaterialShapeRow «D».stress μ G frame strength x)
    (same : «D».frame x = (frame x).comp (strength x))
    (null : ∀ t, right (key θ,x) t ∈ (normedMixedStressPencil «D».stress («D».row x) (ξ (key θ,x))).ker) :
    let p := (key θ,x)
    let B := fun v ↦ nativeRightColumn (right v)
    let fs := materialCoefficients Q R L B 1 U (fun t ↦ (b t:ℂ)) order
    let J := Fin fs.length × Fin 3
    let cap := n*(3*order+1)
    let table := fun (u : J) i ↦ markedReceiverRow basis «D».stress μ G frame strength H ξ (fs.get u.1) (3*order) i u.2
    let grade := fun u : J ↦ positiveGrade fs u.1
    let shift := fun u : J ↦ u.2.val
    ∀ A : GrowingPrimaryMenu (Fin (Fintype.card (NativeFrozenSlot J n cap taylor))) (ℝ × (P × X)) n,
      A.mark = globalNativeTaylorMark taylor cap T table Prod.snd grade b weight ξ H →
      A.coordinate = frozenCoordinate →
      A.grade = nativeSlotGrade (n:=n) cap taylor shift →
      A.powers = nativeSlotPowers (J:=J) cap taylor →
      ∀ plateau : ∀ y : X, ‖y‖ < 1 → A.cutoff y = 1,
      let menu := angularCenteredNativeMenu key T b A op sb bp plateau
      let m := menu.mark θ (0,x)
      let read := m.polynomial menu.coordinate menu.grade menu.multi
      m.frequency = ξ p ∧ m.damping = materialHessianPart H Complex.imCLM p ∧ m.weight = weight p ∧
      ∀ y : X, ∀ a : Fin (criticalDim n),
        (read m.realCoeff y a:ℂ) + Complex.I*(read m.imagCoeff y a:ℂ) =
          ((-«D».groundVector x m.frequency (right p 1)) a:ℂ) +
            Complex.I*(«D».groundVector x m.frequency (right p 0) a:ℂ) := by
  intro p B fs J cap table grade shift A mark coords grades powers plateau menu m read
  let raw := globalNativeTaylorMark taylor cap T table Prod.snd grade b weight ξ H (0,p)
  have eq : m = raw := by
    change angularNativeMark T b A (key θ,(0,x)) = _
    unfold angularNativeMark
    rw [physicalMaterialKey_read T b (key θ) x 0 hp,zero_div,mark]
    simp only [raw,p,globalNativeTaylorMark,zero_mul]
  have lift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : P × X → V) :
      T.extend f p = f p := (T.extend_germ f hp).self_of_nhds
  have frequency : m.frequency = ξ p := by rw [eq]; exact lift ξ
  have damp : m.damping = materialHessianPart H Complex.imCLM p := by
    rw [eq]
    exact lift (materialHessianPart H Complex.imCLM)
  have mass : m.weight = weight p := by rw [eq]; exact lift weight
  refine ⟨frequency,damp,mass,?_⟩
  intro y a
  have leading := native_material_carrier_at_zero basis «D».stress μ G frame strength H ξ Q R L B U
    b weight order taylor T Prod.snd p hp y a
  have original := Endpoint.registered_carrier_ground «D» basis μ G frame strength x hx row same
    (ξ p) (right p) null a
  change (m.polynomial A.coordinate A.grade A.powers m.realCoeff y a:ℂ) +
    Complex.I*(m.polynomial A.coordinate A.grade A.powers m.imagCoeff y a:ℂ) = _
  rw [frequency,eq,coords,grades,powers]
  exact leading.trans original

#print axioms CriticalEmbedding.Endpoint.registered_angular_transport_at_zero

variable {«ι» P I S : Type*} [Fintype «ι»] [Fintype I]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  {Kθ : Set P} {site : MixedPhysicalSite Key «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → Y} {«D» : NormalMeanChart S q F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ} (G : SpatialGaussianFamily A I)

/-- Use the entire zero-width polynomial. Transport and Taylor tables may
have several formal slots of grade zero. The physical carrier has the
quadratures (-B,R), with exactly the original Hermitian energy. -/
def _root_.CriticalEmbedding.Endpoint.SpatialGaussianFamily.energyOfTransportCarrier (a : I)
    (r b : «D».domain → Kθ → StrongDual ℝ X)
    (placed : ∀ z : «D».domain, z.val ∈ (G.plan a).tube.centerWindow)
    (coeff : ∀ z : «D».domain, ∀ θ : Kθ, let T := G.menu a
      let m := T.mark θ (0,z.1)
      let read := m.polynomial T.coordinate T.grade T.multi
      ∀ y : X, ∀ l : Fin (criticalDim n),
        (read m.realCoeff y l:ℂ) + Complex.I*(read m.imagCoeff y l:ℂ) =
        ((-«D».groundVector z.1 m.frequency (b z θ)) l:ℂ) +
          Complex.I*(«D».groundVector z.1 m.frequency (r z θ) l:ℂ))
    (named : ∀ z : «D».domain, ∀ θ : Kθ, let m := (G.menu a).mark θ (0,z.1)
      ((A z).menu (G.labels z a).1).mark (G.labels z a).2 θ =
        «D».complexColumnMark z.1 m.frequency (r z θ) (b z θ)
          (G.jacobian a z.1*nativeGaussianMass m.damping*m.weight)) :
    GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a) := by
  have names {x : X} {z : «D».domain} {s : Fin (A z).count} {l : Fin ((A z).menu s).count}
      (eq : (G.measureData a).assign x = some ⟨z,s,l⟩) :
      ∃ hx : x ∈ «D».domain, (⟨⟨x,hx⟩,G.labels ⟨x,hx⟩ a⟩ :
        (q : «D».domain) × (t : Fin (A q).count) × Fin ((A q).menu t).count) = ⟨z,s,l⟩ := by
    change spatialMaterialName G.labels a x = _ at eq
    by_cases hx : x ∈ «D».domain
    · have atName := spatialMaterialName_center G.labels ⟨x,hx⟩ a
      exact ⟨hx,Option.some.inj (atName.symm.trans eq)⟩
    · simp [spatialMaterialName,hx] at eq
  constructor
  · intro x z s l eq
    obtain ⟨hx,_⟩ := names eq
    exact placed ⟨x,hx⟩
  · intro x z s l eq y θ
    obtain ⟨hx,read⟩ := names eq
    have zEq : (⟨x,hx⟩ : «D».domain) = z := congrArg Sigma.fst read
    subst z
    let z : «D».domain := ⟨x,hx⟩
    have pairEq : G.labels z a = ⟨s,l⟩ := by
      exact eq_of_heq (Sigma.mk.inj_iff.mp read).2
    let T := G.menu a
    let m := T.mark θ (0,x)
    let R := «D».groundVector x m.frequency (r z θ)
    let B := «D».groundVector x m.frequency (b z θ)
    have first (j : Bool) :
        m.polynomial T.coordinate T.grade T.multi (if j then m.imagCoeff else m.realCoeff) =
          fun _ ↦ (if j then R else -B) := by
      funext t
      ext l
      have val : (m.polynomial T.coordinate T.grade T.multi m.realCoeff t l:ℂ) +
          Complex.I*(m.polynomial T.coordinate T.grade T.multi m.imagCoeff t l:ℂ) =
          ((-B) l:ℂ) + Complex.I*(R l:ℂ) := coeff z θ t l
      cases j
      · change m.polynomial T.coordinate T.grade T.multi m.realCoeff t l = (-B) l
        simpa [Complex.mul_re,Complex.add_re] using congrArg Complex.re val
      · change m.polynomial T.coordinate T.grade T.multi m.imagCoeff t l = R l
        simpa [Complex.mul_im,Complex.add_im] using congrArg Complex.im val
    let p := nativeGaussianProfile (G.jacobian a x) m.damping y
    let M₀ := «D».complexColumnMark x m.frequency (r z θ) (b z θ) (G.jacobian a x*nativeGaussianMass m.damping*m.weight)
    let H := p • «D».primaryIntegrand x M₀
    have normalization := nativeGaussianProfile_cancel (G.nonzeroJacobian a x hx) m.damping
      (G.positiveDamping a x hx θ) m.weight y
    change p * _ = _ at normalization
    have slots : (fun j : Fin n × Fin n ↦ m.cutSlot T.cutoff T.coordinate T.grade T.multi 0 y
        (nativeSlotBasis n j.1) (nativeSlotBasis n j.2)) = «D».nativeSlotMap H := by
      funext j
      let u := nativeSlotBasis n j.1
      let v := nativeSlotBasis n j.2
      change m.cutSlot T.cutoff T.coordinate T.grade T.multi 0 y u v =
        p*«D».primaryIntegrand x M₀ («D».stress.symm (symmetricSquareProduct X u v))
      change (T.mark θ (0,x)).cutSlot T.cutoff T.coordinate T.grade T.multi 0 y u v =
        p*«D».primaryIntegrand x («D».complexColumnMark x m.frequency (r z θ) (b z θ)
          (G.jacobian a x*nativeGaussianMass m.damping*m.weight))
          («D».stress.symm (symmetricSquareProduct X u v))
      rw [polynomialGround_zero_slot T θ x y u v (-B) R first,«D».complexColumnMark_slot,
        norm_neg,add_comm (‖B‖^2) (‖R‖^2)]
      change m.weight*((1/2:ℝ)*Real.exp (-m.damping y y)*(‖R‖^2+‖B‖^2)*m.frequency u*m.frequency v) =
        p*((G.jacobian a x*nativeGaussianMass m.damping*m.weight)*(1/2:ℝ)*
        (‖R‖^2+‖B‖^2)*(m.frequency u*m.frequency v))
      linear_combination (norm := ring_nf) -(1/2:ℝ)*(‖R‖^2+‖B‖^2)*(m.frequency u*m.frequency v)*normalization
    let markAt := fun u : (q : Fin (A z).count) × Fin ((A z).menu q).count ↦
      ((A z).menu u.1).mark u.2 θ
    have eqMark : ((A z).menu s).mark l θ = M₀ :=
      (congrArg markAt pairEq).symm.trans (named z θ)
    change «D».ofNativeSlots _ = p • «D».primaryIntegrand x (((A z).menu s).mark l θ)
    rw [eqMark]
    change «D».ofNativeSlots _ = H
    rw [slots,«D».ofNativeSlots_read]

#print axioms CriticalEmbedding.Endpoint.SpatialGaussianFamily.energyOfTransportCarrier
section MovingMenu
open MeasureTheory

variable {size : I → ℕ} {cores domains : I → Set (P × X)}
  (T : ∀ a, NativeMaterialBuffer (cores a) (domains a))
  (scale : I → P × X → ℝ)
  (menu : ∀ a, GrowingPrimaryMenu (Fin (size a)) (ℝ × (P × X)) n)
  (op : ∀ a, IsOpen (domains a)) (smooth : ∀ a, ContDiffOn ℝ ∞ (scale a) (domains a))
  (pos : ∀ a, ∀ p ∈ domains a, 0 < scale a p)
  (same : ∀ a, ∀ z ∈ «D».domain, ∀ θ : Kθ,
    (angularNativeMark (T a) (scale a) (menu a) (θ.val,(0,z))).damping =
      ((G.menu a).mark θ (0,z)).damping)

/-- Insert the full native Taylor array in the spatial family. The cutoff
and both width conditions come from the physical plan, independently of
the number of Taylor slots. The angular law and spatial labels are unchanged. -/
def _root_.CriticalEmbedding.Endpoint.SpatialGaussianFamily.withNativeTransport
    (sameDamping : ∀ a, ∀ z ∈ «D».domain, ∀ θ : Kθ,
      (angularNativeMark (T a) (scale a) (menu a) (θ.val,(0,z))).damping =
        ((G.menu a).mark θ (0,z)).damping)
    (opened : ∀ a, IsOpen (domains a)) (reg : ∀ a, ContDiffOn ℝ ∞ (scale a) (domains a))
    (positive : ∀ a, ∀ p ∈ domains a, 0 < scale a p) :
    SpatialGaussianFamily (site:=site) (i:=i) A I := by
  let marks (a : I) : CenteredGaussianMenu Kθ n :=
    { size := size a
      coordinate := (menu a).coordinate
      grade := (menu a).grade
      multi := (menu a).powers
      cutoff := (G.menu a).cutoff
      regularCutoff := (G.menu a).regularCutoff
      compactCutoff := (G.menu a).compactCutoff
      plateau := (G.menu a).plateau
      data := fun θ p ↦ angularNativeMark (T a) (scale a) (menu a) (θ.val,p)
      smooth := by
        intro θ
        have sm := angularNativeMark_smooth (T a) (scale a) (menu a) (opened a) (reg a) (positive a)
        have sub : ContDiff ℝ ∞ (fun p : ℝ × X ↦ (θ.val,p)) := contDiff_const.prodMk contDiff_id
        exact ⟨sm.width.comp sub,sm.weight.comp sub,sm.frequency.comp sub,
          sm.damping.comp sub,sm.chirp.comp sub,fun l ↦ (sm.realCoeff l).comp sub,
          fun l ↦ (sm.imagCoeff l).comp sub⟩ }
  refine { G with
    menu := marks
    measurableDamping := ?_
    positiveDamping := ?_
    plan := fun a ↦ ⟨(G.plan a).tube,(G.plan a).cap,(G.plan a).positive,
      (G.plan a).cutoffScale,(G.plan a).observeScale⟩ }
  · intro a x
    have sm := angularNativeMark_smooth (T a) (scale a) (menu a) (opened a) (reg a) (positive a)
    have raw : Continuous (fun θ : Kθ ↦
        (angularNativeMark (T a) (scale a) (menu a) (θ.val,(0,x))).damping) :=
      sm.damping.continuous.comp (continuous_subtype_val.prodMk continuous_const)
    exact (((raw.comp continuous_snd).clm_apply continuous_fst).clm_apply continuous_fst).measurable
  · intro a x hx θ y hy
    change 0 < (angularNativeMark (T a) (scale a) (menu a) (θ.val,(0,x))).damping y y
    rw [sameDamping a x hx θ]
    exact G.positiveDamping a x hx θ y hy

/-- The replacement has its own smooth primitive extension. Only the
density certificate is inherited from the old table. In particular its
positive-order operator is computed from the transported marks. -/
def _root_.CriticalEmbedding.Endpoint.SpatialGaussianFamily.nativeTransportCoefficients
    (a : I) {t : MeanIntensityField A} (data : G.Coefficients a t)
    (damping : ∀ θ : P, θ ∈ Kθ → ∀ z ∈ data.compactCenters,
      (angularNativeMark (T a) (scale a) (menu a) (θ,(0,z))).damping =
        (data.raw (θ,(0,z))).damping) :
    (G.withNativeTransport T scale menu same op smooth pos).Coefficients a t where
  buffer := data.buffer
  openBuffer := data.openBuffer
  centers := data.centers
  inside := data.inside
  placed := data.placed
  raw := angularNativeMark (T a) (scale a) (menu a)
  smooth := angularNativeMark_smooth (T a) (scale a) (menu a) (op a) (smooth a) (pos a)
  marks := fun _ _ _ ↦ rfl
  density := data.density
  smoothDensity := data.smoothDensity
  certified := data.certified
  compactCenters := data.compactCenters
  compact := data.compact
  contains := data.contains
  definite := by
    intro θ hθ z hz y hy
    change 0 < (angularNativeMark (T a) (scale a) (menu a) (θ,(0,z))).damping y y
    rw [damping θ hθ z hz]
    exact data.definite θ hθ z hz y hy

end MovingMenu

end RegisteredTransportEnergy

section PlacedTransport
open MeasureTheory Endpoint.GaussianPrimary Endpoint.PrimaryGaussianTransport CriticalEmbedding.Phase1
open scoped Classical
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite Key L n M} {idx : L} {point : M}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {H : Type*}
  {law : H → ∀ k, Measure (NativeMarkSource 96 k)} {body : H → ∀ k, Set (NativeMarkSource 96 k)}
  {r : ℝ} (room : OriginalSpatialSiteRoom (h:=h) site idx tensor met law body r point)
  (part : X → ℝ) (regular : ContDiff ℝ ∞ part) (cc : HasCompactSupport part)
  (inside : tsupport part ⊆ room.active)

local notation "allocatedₜ" => room.allocatedNormal part regular cc inside
local notation "coverₜ" => room.allocatedCover part regular cc inside

/-- The original Haar sheet determines the name and both right columns.
The transported receiver supplies a polynomial identity, without a new
polarization or a choice of angle-dependent weights. -/
theorem OriginalSpatialSiteRoom.energy_of_native_array (order : ℕ)
    (B : SpatialGaussianFamily (site:=site) (i:=idx) coverₜ (Fin room.packet.count))
    (a : Fin room.packet.count)
    (labels : B.labels = (room.gaussian part regular cc inside order).labels)
    (jac : ∀ z, B.jacobian a z = 1)
    (centers : B.centers a = closure room.active)
    (array : ∀ z : (allocatedₜ).domain, ∀ θ : room.packet.commonBody,
      let sheet := room.packet.original a
      let p := (z.val,sheet.offset z.val+room.packet.samplingRadius • (room.packet.key a θ).val)
      let T := B.menu a
      let m := T.mark θ (0,z.val)
      let read := m.polynomial T.coordinate T.grade T.multi
      m.frequency = sheet.frequency p ∧
      m.damping = markHessianForm (sheet.angular.hessian p) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM ∧
      m.weight = 1 ∧
      ∀ y : X, ∀ l : Fin (criticalDim n),
        (read m.realCoeff y l:ℂ) + Complex.I*(read m.imagCoeff y l:ℂ) =
        ((-(allocatedₜ).groundVector z.val m.frequency (sheet.angular.right p 1)) l:ℂ) +
          Complex.I*((allocatedₜ).groundVector z.val m.frequency (sheet.angular.right p 0) l:ℂ)) :
    GaussianSourcePlan.EnergyAgreement (B.plan a) (B.measureData a) := by
  let sheet := room.packet.original a
  let key := fun (z : (allocatedₜ).domain) (θ : room.packet.commonBody) ↦
    (z.val,sheet.offset z.val+room.packet.samplingRadius • (room.packet.key a θ).val)
  apply B.energyOfTransportCarrier a (fun z θ ↦ sheet.angular.right (key z θ) 0)
    (fun z θ ↦ sheet.angular.right (key z θ) 1)
  · intro z
    apply (B.plan a).tube.centers
    rw [centers]
    exact subset_closure z.property
  · exact fun z θ ↦ (array z θ).2.2.2
  · intro z θ
    have old := room.packet.ground_packet_at a room.ground.smoothGate room.ground.gateSupport
      room.ground.smoothCut room.ground.compactCut room.ground.unitCut z.val (room.subset z.property)
      (room.ground.plateau z.val (subset_closure z.property)).eq_of_nhds θ
    have name := old.2.2.2.2.2.2.2
    have freq := (array z θ).1
    have decay := (array z θ).2.1
    have mass := (array z θ).2.2.1
    rw [old.1,old.2.1,old.2.2.1] at name
    dsimp only [key]
    rw [labels,jac,freq,decay,mass]
    exact name

end PlacedTransport

section TransportProfile
open Endpoint.GaussianPrimary CriticalEmbedding.Phase1 Correction.IntegerCarriers GlobalEmbedding.Upgrade
open scoped Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

/-- Keep both coefficient arrays, including all nonconstant receiver terms. -/
abbrev NativeTransportParameters (n slots : ℕ) :=
  (ℝ × ℝ) × (StrongDual ℝ (CriticalEmbedding.E n) ×
    (ChartForm (CriticalEmbedding.E n) × (ChartForm (CriticalEmbedding.E n) ×
      ((Fin slots → CriticalEmbedding.E (criticalDim n)) ×
       (Fin slots → CriticalEmbedding.E (criticalDim n))))))

private def readNativeTransport {slots : ℕ} (p : NativeTransportParameters n slots) :
    PolynomialMark (Fin slots) n (criticalDim n) :=
  ⟨p.1.1,p.1.2,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2⟩

def nativeTransportParameters {slots : ℕ} (m : PolynomialMark (Fin slots) n (criticalDim n)) :
    NativeTransportParameters n slots :=
  ⟨(m.width,m.weight),m.frequency,m.damping,m.chirp,m.realCoeff,m.imagCoeff⟩

/-- The compact profile price uses the fixed monomials, a damping floor
and a uniform bound. Its input contains no reached center or angular rule. -/
def nativeTransportPriceMenu {slots : ℕ} (coordinate : Fin n → X →L[ℝ] ℝ)
    (grade : Fin slots → ℕ) (powers : Fin slots → Fin n → ℕ)
    (χ : X → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (rate cap : ℝ) (positive : 0 < rate) :
    GrowingPrimaryMenu (Fin slots) (NativeTransportParameters n slots) n where
  mark := readNativeTransport
  smoothMark := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> dsimp only [readNativeTransport] <;>
      first | fun_prop | intro l; fun_prop
  cutoff := χ
  smoothCutoff := smooth
  compactCutoff := compact
  coordinate := coordinate
  grade := grade
  powers := powers
  parameters := Metric.closedBall 0 cap ∩ ⋂ y : X,
    {p | rate*‖y‖^2 ≤ (readNativeTransport p).damping y y}
  compactParameters := by
    apply (isCompact_closedBall _ _).inter_right
    apply isClosed_iInter
    intro y
    apply isClosed_le continuous_const
    change Continuous (fun p : NativeTransportParameters n slots ↦ p.2.2.1 y y)
    fun_prop
  dampingFloor := rate
  positive := positive
  coercive := fun p hp y ↦ Set.mem_iInter.mp hp.2 y

/-- Read the compact price at a selected physical mark. The phase,
positions and derivatives on the cutoff boundary all belong to the
selected source itself. No spatial multiplication of a field is used. -/
theorem _root_.CriticalEmbedding.Endpoint.GaussianSourcePlan.selected_transport_profile
    {L Θ : Type*} [Fintype L] {site : MixedPhysicalSite Key L n M} {idx : L}
    {C W : Set X} {ρ : ℝ → ℝ} {G : CenteredGaussianMenu Θ n}
    (plan : GaussianSourcePlan G site idx C W ρ) (d : {s : ℝ // 0 < s})
    (hd : (d:ℝ) ∈ Ioc 0 plan.cap) (x : X) (hx : x ∈ plan.tube.centerWindow)
    (θ : Θ) (small : ρ d ∈ Icc (0:ℝ) 1) (rate cap : ℝ) (positive : 0 < rate)
    (size : ‖nativeTransportParameters (G.mark θ ((d:ℝ),x))‖ ≤ cap)
    (floor : ∀ y, rate*‖y‖^2 ≤ (G.mark θ ((d:ℝ),x)).damping y y) (N : ℕ) :
    let src := plan.selected d hd x hx θ
    let fee := nativeTransportPriceMenu G.coordinate G.grade G.multi G.cutoff G.regularCutoff G.compactCutoff
      rate cap positive
    ∃ raw : SampledGaussianMaterial src.chart src.body
        (src.onManifold src.nativeReal) (src.onManifold src.nativeImag)
        (src.extension.phase ∘ (src.chart.symm : X → M)) ((d:ℝ)^2) N,
      raw.frequency = src.frequency ∧ ‖raw.frequency‖ ≤ cap ∧ raw.profile = fee.positionPrice (N+1) := by
  intro src fee
  let p := nativeTransportParameters (G.mark θ ((d:ℝ),x))
  have inside : p ∈ fee.parameters := by
    refine ⟨Metric.mem_closedBall.mpr ?_,Set.mem_iInter.mpr (fun y ↦ ?_)⟩
    · rw [dist_zero_right]
      exact size
    · exact floor y
  let Z := GaussianPrimary.offset src.center src.width '' src.body
  have jets := fee.paid (N+1) small inside Z
  have re : src.realShape = (G.mark θ ((d:ℝ),x)).chartAmplitude G.cutoff G.coordinate G.grade G.multi
      true false (ρ d) := G.cut_amplitude θ ((d:ℝ),x) false _
  have im : src.imagShape = (G.mark θ ((d:ℝ),x)).chartAmplitude G.cutoff G.coordinate G.grade G.multi
      true true (ρ d) := G.cut_amplitude θ ((d:ℝ),x) true _
  have bound : ‖src.frequency‖ ≤ cap := by
    have data : ‖p‖ ≤ cap := size
    rw [Prod.norm_def] at data
    have right := (max_le_iff.mp data).2
    rw [Prod.norm_def] at right
    exact (max_le_iff.mp right).1
  refine ⟨⟨x,src.frequency,d,rfl,src.realShape,src.imagShape,src.extension.buffer,univ,
    src.extension.openBuffer,isOpen_univ,src.extension.bodyIn,src.extension.domainIn,(fun _ _ ↦ mem_univ _),
    src.extension.agrees,(fun z hz ↦ (src.real_spec.2.2 z (src.extension.domainIn hz)).eq_of_nhds),
    (fun z hz ↦ (src.imag_spec.2.2 z (src.extension.domainIn hz)).eq_of_nhds),fee.positionPrice (N+1),?_,?_⟩,
    rfl,bound,rfl⟩
  · rw [re]
    exact jets.2 true false
  · rw [im]
    exact jets.2 true true

end TransportProfile

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

