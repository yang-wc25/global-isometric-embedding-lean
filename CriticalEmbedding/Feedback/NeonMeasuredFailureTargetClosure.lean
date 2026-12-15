import CriticalEmbedding.Feedback.NeonRootTargetClosure
import CriticalEmbedding.Feedback.NeonOriginalMeasuredFailureInputs

/-!
# Collared measured-failure root target closure for `PrescribedMetricTarget`

Combines:
- `CriticalEmbedding.Feedback.NeonOriginalMeasuredFailureInputs` (Seat 01 Round 2:
  unconditional atlas, pre-block `MaterialPhaseCollar`, `observedFeedbackMaterialWindows`,
  `demandValueEntry`-gated request schedule, all-exponent packet failure
  `packet_failure_at_all_purchase_exponents`, all-width blocking
  `packet_observation_blocked_at_all_widths`, `GridSecondForcingAt`,
  `physical_metric_value_of_packet_failure`, and slope-independent constant-3
  forcing Hessian jets through `order r` on the full smoothing buffer `b`),
- `CriticalEmbedding.Feedback.NeonRootTargetClosure` (exact universe-polymorphic
  `PrescribedMetricTarget.{u}` reduction and pre-block `16`-book extraction), and
- `CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly`
  (`physicalQuarticPacketSolve_of_split_stages` at arbitrary `P : PhysicalFeedbackParameters n r`)

to prove installation-free, universe-polymorphic root reductions directly to
`CriticalEmbedding.PrescribedMetricTarget.{u}`:
1. `prescribedMetricTarget_of_measured_failure_contradiction` (and flexible variant),
2. `prescribedMetricTarget_of_collared_any_exponent_packet_solve` (and flexible variant),
3. `prescribedMetricTarget_of_collared_split_stages` (and flexible variant).
-/

noncomputable section

open Set Manifold Bundle Topology GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Endpoint

open Convergence Installation Correction.Phase1 Convergence.Smoothing Reference

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance neonCollaredFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs
    (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

@[reducible] private local instance neonCollaredFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs
    (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

private abbrev neonCollaredMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev neonCollaredMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev neonCollaredMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] neonCollaredMapNorm neonCollaredMapSeminorm neonCollaredMapSpace

private abbrev neonCollaredMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev neonCollaredMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := neonCollaredMapNorm A B
  infer_instance

attribute [local instance 2300] neonCollaredMapOpNorm neonCollaredMapTopology

private abbrev neonCollaredLinearSeminorm (d q : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E q)

attribute [local instance 2450] neonCollaredLinearSeminorm

private abbrev neonCollaredSecondSeminorm (d q : ℕ) :
    SeminormedAddCommGroup
      (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q)

attribute [local instance 2450] neonCollaredSecondSeminorm

universe u v w

section CollaredFailureClosure

local notation "Pos" => {x : ℝ // 0 < x}

/-- Parameter-stripped scalar bridge: any `16`-book velocity and comparison price
bounds automatically imply the `5`-book bounds required by
`PhysicalSpatialCollaredAssembly.physicalQuarticPacketSolve_of_split_stages`. -/
private theorem five_book_of_sixteen_book {m : ℕ} {vel cmp : ℝ}
    (hvel : 4 * (16 : ℝ) ≤ vel)
    (hcmp : 4 * 16 + (2 : ℝ) ^ m * (10 * 16 ^ 2) ≤ cmp) :
    4 * ((5 : ℝ≥0) : ℝ) ≤ vel ∧
      4 * ((5 : ℝ≥0) : ℝ) + (2 : ℝ) ^ m * (10 * ((5 : ℝ≥0) : ℝ) ^ 2) ≤ cmp := by
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
  refine ⟨by norm_num at *; linarith, ?_⟩
  have h1 : 4 * ((5 : ℝ≥0) : ℝ) ≤ 4 * (16 : ℝ) := by norm_num
  have h2 : (10 * ((5 : ℝ≥0) : ℝ) ^ 2) ≤ (10 * (16 : ℝ) ^ 2) := by norm_num
  have h3 : (2 : ℝ) ^ m * (10 * ((5 : ℝ≥0) : ℝ) ^ 2) ≤
      (2 : ℝ) ^ m * (10 * (16 : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left h2 hpow
  linarith

/-- Parameter-stripped arithmetic witness for the canonical uniform `4`-per-slot
price schedule (`∑_{i : Fin 4} 4 = 16`). -/
private theorem four_slot_sum_ge_sixteen : (16 : ℝ≥0) ≤ ∑ _ : Fin 4, (4 : ℝ≥0) := by
  apply le_of_eq
  apply NNReal.coe_injective
  push_cast
  simp only [Fin.sum_univ_four]
  norm_num

/-- Transparent simultaneous failure-state bundle unconditionally delivered at the
single least failed positive state `(r, p)` by
`original_metric_measured_failure_inputs_all_exponents` together with `16`-book
and `5`-book block price bounds:
- `QuarticBlockPrices`, `16`-book and `5`-book bounds, `CorrectionSourceObservation`,
- `demandValueEntry`-gated request bounds and admissible `adjusted` tail,
- least-failure minimality at `maxPurchaseExponent r = blockExponent r / 8192`,
- `all_purchase_exponents` (all `2 * β' ≤ blockExponent r / 4096` blocked),
- `all_widths_blocked` (every packet family blocked across all admissible widths),
- `grid_second_forcing` (`GridSecondForcingAt` for every admissible `β'`),
- `physical_metric_value` (exact physical point, nonzero tangent vector, two-sided
  relative metric bounds), and
- slope-independent constant-`3` `ForcingJet (order r)` on the full smoothing
  buffer `b`. -/
structure MeasuredCollaredFailureState
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {I : Finset M} (atlas : BufferedScalarAtlas I n M)
    (guard : ℝ) (hg : 0 < guard)
    (order sourceOrder : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0) (ε : ℕ → Pos)
    (blocks : PhysicalTransferBlocks atlas)
    (request common request' common' : ℕ → ℝ)
    (req' : ∀ k, 0 < request' k) (pos' : ∀ k, 0 < common' k)
    (g : Reference.Draft.Metric n M) (Fstar : M → E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
    (s : Pos) (hs : (s : ℝ) ≤ 1)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (c : I → E n) (windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ))
    (adjusted : ℕ → ℝ) (first : PhysicalIterationState (n := n) (M := M))
    (W : Fin 4 → QuarticWeight n M)
    (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)) : Prop where
  prices : QuarticBlockPrices blocks
    (fun k ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (k + 1)))
      (K k) (fee k))
    (fun k ↦ quarticBlockVelocityPrice (K k))
  book16 : ∀ k, 4 * (16 : ℝ) ≤ (blocks.block k).velocityPrice ∧
    4 * 16 + (2 : ℝ) ^ (blocks.block (k + 1)).grade * (10 * 16 ^ 2) ≤
      (blocks.block k).comparisonPrice
  book5 : ∀ k, 4 * ((5 : ℝ≥0) : ℝ) ≤ (blocks.block k).velocityPrice ∧
    4 * ((5 : ℝ≥0) : ℝ) + (2 : ℝ) ^ (blocks.block (k + 1)).grade * (10 * ((5 : ℝ≥0) : ℝ) ^ 2) ≤
      (blocks.block k).comparisonPrice
  sourceObs : ∀ k, CorrectionSourceObservation atlas (blocks.block k)
    (max (sourceOrder k) (blocks.block (k + 1)).grade)
  request_le : ∀ k, request' k ≤ request k
  request_le_entry : ∀ k, request' k ≤ (demandValueEntry atlas k (ε k) : ℝ)
  common_le : ∀ k, common' k ≤ common k
  adjusted_bounds : ∀ k, 0 < adjusted k ∧
    adjusted k ≤ nativeFirstGridBudget atlas blocks request' common' guard hg k
  adjusted_eq_paid : ∀ k, k ≤ 1 →
    adjusted k = nativeFirstGridBudget atlas blocks request' common' guard hg k
  first_weights :
    let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
    let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
    PricedQuarticWeights atlas c s hs blocks.block g Fstar ((s : ℝ) * μ) 0
      (maxPurchaseExponent 0) start (K 0) (fee 0) W
  first_packet :
    let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
    let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
    PricedPacketFamily atlas c s hs blocks.block g Fstar ((s : ℝ) * μ) 0
      (maxPurchaseExponent 0) start (QuarticPacketFamily.ofWeights W)
  first_move :
    let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
    let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
    start.move first = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt h)
  first_raw :
    let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
    let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
    let clipped := fun k ↦ min (min (adjusted k) (common' k)) h
    let cap := finiteExitCap atlas blocks clipped guard hg
    let sys := finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      maxPurchaseExponent cap guard
    sys.raw 0 start first
  first_pass :
    let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let clipped := fun k ↦ min (min (adjusted k) (common' k)) h
    let cap := finiteExitCap atlas blocks clipped guard hg
    let sys := finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      maxPurchaseExponent cap guard
    passesNextGrade (sys.residual 0) (sys.placement 0) sys.amplitude (cap 1) first
  first_reached :
    let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
    let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
    let clipped := fun k ↦ min (min (adjusted k) (common' k)) h
    let cap := finiteExitCap atlas blocks clipped guard hg
    let sys := finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      maxPurchaseExponent cap guard
    let weights := ExecutedQuarticWeights atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      K fee maxPurchaseExponent
    sys.Reached weights start 1 first
  pos_block : 0 < r
  eligible :
    let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
    let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
    let clipped := fun k ↦ min (min (adjusted k) (common' k)) h
    let cap := finiteExitCap atlas blocks clipped guard hg
    let sys := finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      maxPurchaseExponent cap guard
    let packet := ExecutedPacketFamily atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      maxPurchaseExponent
    let trace := prescribedFirstEdge packet start first
    sys.Reached trace start r p ∧ sys.standard r p ∧
      p.amplitude ≤ h ^ (65 / 32 : ℝ) ∧ p.amplitude ≤ cap r ∧ ‖p.low atlas c s‖ < guard
  reached_packet :
    let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
    let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
    let clipped := fun k ↦ min (min (adjusted k) (common' k)) h
    let cap := finiteExitCap atlas blocks clipped guard hg
    let sys := finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      maxPurchaseExponent cap guard
    let packet := ExecutedPacketFamily atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      maxPurchaseExponent
    sys.Reached packet start r p
  reached_adjusted :
    let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
    let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
    let packet := ExecutedPacketFamily atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      maxPurchaseExponent
    (finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      maxPurchaseExponent (finiteExitCap atlas blocks adjusted guard hg) guard).Reached
      packet start r p
  amplitude_le_request : p.amplitude ≤ request r
  amplitude_le_entry : p.amplitude ≤ (demandValueEntry atlas r (ε r) : ℝ)
  amplitude_le_common : p.amplitude ≤ common r
  amplitude_le_initial :
    p.amplitude ≤ installedQuarticAmplitude atlas blocks
      (nativeFirstGridBudget atlas blocks request' common' guard hg) guard hg
  packet_failure :
    ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar ((s : ℝ) * μ) r
      (maxPurchaseExponent r) p
  minimal :
    let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
    let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
    let clipped := fun k ↦ min (min (adjusted k) (common' k)) h
    let cap := finiteExitCap atlas blocks clipped guard hg
    let sys := finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      maxPurchaseExponent cap guard
    let packet := ExecutedPacketFamily atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      maxPurchaseExponent
    let trace := prescribedFirstEdge packet start first
    ∀ i, 0 < i → i < r → ∀ x : PhysicalIterationState (n := n) (M := M),
      sys.Reached trace start i x → sys.standard i x →
      x.amplitude ≤ h ^ (65 / 32 : ℝ) → x.amplitude ≤ cap i → ‖x.low atlas c s‖ < guard →
      PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar ((s : ℝ) * μ) i
        (maxPurchaseExponent i) x
  all_purchase_exponents :
    ∀ β' : ℝ, 2 * β' ≤ blockExponent r / 4096 →
      ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar ((s : ℝ) * μ) r β' p
  all_widths_blocked :
    ∀ Q : QuarticPacketFamily n M,
      let ta := TransferAtlas.ofBufferedScalarAtlas atlas c s hs
      let d := originalTransferDemand g (installedPosition Fstar p.position ((s : ℝ) * μ))
        ((s : ℝ) * μ) p.amplitude
      let pair := smoothedCorrectionPair (blocks.block r).grade
        (p.width * p.amplitude ^ (blocks.block r).ε) ta.part ta.chart ta.cutoff p.position d
      ∃ i z, z ∈ atlas.observationSet c s i ∧
        ∀ β' : ℝ, 2 * β' ≤ blockExponent r / 4096 →
          ¬ Nonempty (QuarticPacketPrices Q pair.2
            (installedPosition Fstar pair.1 ((s : ℝ) * μ)) (ta.chart i) z (blocks.block r)
            (blocks.block (r + 1)).grade (Real.sqrt p.amplitude) ((s : ℝ) * μ) p.amplitude
            (p.amplitude ^ (blockExponent r + 2 * β')))
  grid_second_forcing :
    ∀ (β' : ℝ) (hβ' : 0 ≤ β') (hf' : 2 * β' ≤ blockExponent r / 4096),
      let site' := physicalMixedSite atlas windows.geometry c s hs (blocks.block r) g Fstar
        smooth μ hμ hμ₁ r β' hβ' hf' p windows.phase windows.wavelength
      let B := (demandValueAllowance atlas r (ε r) : ℝ) * p.amplitude ^ (9 / 8 : ℝ)
      ∃ i z, z ∈ atlasTaylorWindow atlas.part (atlas.nativeCharts c s) i atlas.radius ∧
        B < ‖chartTensorField (site'.chart i) site'.demand.val z‖ ∧
        ∀ [DecidableEq I], GridSecondForcingAt atlas c s site'.demand i z B
  physical_metric_value :
    let P := physicalTaylorMetricBounds atlas g
    let A := (originalDemandValueAllowance atlas r (ε r) : ℝ) * p.amplitude ^ (17 / 8 : ℝ)
    let Fn := installedPosition Fstar p.position ((s : ℝ) * μ)
    ∃ i z v, z ∈ atlasTaylorWindow atlas.part (atlas.nativeCharts c s) i atlas.radius ∧
      v ≠ 0 ∧
      A * ‖v‖ ^ 2 < |chartHistoryTensor g ((s : ℝ) * μ) Fn (atlas.nativeCharts c s i) z v v| ∧
      let y := c i + (s : ℝ) • z
      let x := (atlas.chart i).symm y
      let u := inverseChartTangent (atlas.chart i) y v
      let error := |originalResidual g Fn x u u| / g.inner x u u
      y ∈ tsupport (atlas.cutoff i) ∧ (atlas.nativeCharts c s i).symm z = x ∧
        u ≠ 0 ∧ 0 < g.inner x u u ∧
        μ ^ 2 * (A / (P.1 : ℝ) ^ 2) < error ∧
        error ≤ ((P.2 : ℝ) ^ 2)⁻¹ * μ ^ 2 * p.amplitude
  sqrt_le_d :
    Real.sqrt (p.amplitude ^ (blockExponent r)) ≤
      33 * p.amplitude ^ (blockExponent r / 2 - blockExponent r / 640)
  d_le_b :
    33 * p.amplitude ^ (blockExponent r / 2 - blockExponent r / 640) ≤
      p.width * p.amplitude ^ (blocks.block r).ε
  b_le_one : p.width * p.amplitude ^ (blocks.block r).ε ≤ 1
  hessian_jets :
    let b := p.width * p.amplitude ^ (blocks.block r).ε
    let site := physicalMixedSite atlas windows.geometry c s hs (blocks.block r) g Fstar
      smooth μ hμ hμ₁ r (maxPurchaseExponent r)
      (maxPurchaseExponent_nonneg r) (maxPurchaseExponent_fine r) p
      windows.phase windows.wavelength
    ∀ i : I, ∀ ell : Pos, (ell : ℝ) ≤ b →
      let current := (site.scale : ℝ)⁻¹ •
        (site.reference ∘ ((site.chart i).symm : E n → M))
      let Hessian := site.slope⁻¹ • ShapeResponse.rawHessian current
      ForcingJet (order r) ell (site.chart i).target (site.obs i) Hessian 3 ∧
      ∀ j, j + 1 ≤ order r →
        ForcingJet j ell (site.chart i).target (site.obs i) (fderiv ℝ Hessian) 3 ∧
        ∀ (center : E n) (body : Set (E n)) (radius : ℝ), (ell : ℝ) ≤ radius →
          (∀ y ∈ body, segment ℝ center y ⊆ site.obs i) →
          (∀ y ∈ body, ‖y - center‖ ≤ radius) →
          ForcingJet (j + 1) ell (site.chart i).target body
            (Hessian - fun _ ↦ Hessian center) (3 * radius)

/-- Collared split-stage assembly input at a reached state `(r, p)` on
`windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ)`: one `PrimaryFeedbackComponents`
(`1, 1`) and three `RegisteredSplitStage`s (`i = 0, 1, 2`) at an arbitrary
`P : PhysicalFeedbackParameters n r`, directly matching
`PhysicalSpatialCollaredAssembly.physicalQuarticPacketSolve_of_split_stages`. -/
def CollaredSplitStagesAt
    {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [T2Space M] [CompactSpace M] [Fintype idx] [DecidableEq idx]
    (ag : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks ag)
    (c : idx → E n) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ)
    (p : PhysicalIterationState (n := n) (M := M))
    (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ)) : Prop :=
  ∃ (q : ℕ) (J S F : Type) (C₂ C₃ C₄ : Type w)
    (hJfin : Fintype J) (hJdec : DecidableEq J)
    (hSn : NormedAddCommGroup S) (hSi : InnerProductSpace ℝ S) (hSf : FiniteDimensional ℝ S)
    (hFn : NormedAddCommGroup F) (hFs : NormedSpace ℝ F)
    (hC₂ : Fintype C₂) (hC₃ : Fintype C₃) (hC₄ : Fintype C₄),
    letI := hJfin; letI := hJdec; letI := hSn; letI := hSi; letI := hSf
    letI := hFn; letI := hFs; letI := hC₂; letI := hC₃; letI := hC₄
    ∃ (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
      (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
      (basis : Module.Basis J ℝ F)
      (P : PhysicalFeedbackParameters n r)
      (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
      (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts),
      let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r P p windows
      let m := (blocks.block (r + 1)).grade
      ∃ (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m 1 1)
        (second : RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost
          primary.selected primary.selected primary.selected 0 C₂)
        (third : RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost
          primary.selected second.output primary.selected 1 C₃),
        Nonempty (RegisteredSplitStage (q := q) j dual basis site phase wave r m raw cost
          primary.selected second.output third.output 2 C₄)

/-- Bridge `CollaredSplitStagesAt` + `5`-book block bounds directly to an
admissible-exponent `PhysicalQuarticPacketSolve` at `β' = P.β` (satisfying
`0 ≤ β'` and `2 * β' ≤ blockExponent r / 4096`). -/
theorem physicalQuarticPacketSolve_of_collaredSplitStagesAt
    {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [T2Space M] [CompactSpace M] [Fintype idx] [DecidableEq idx]
    (ag : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks ag)
    (c : idx → E n) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ)
    (p : PhysicalIterationState (n := n) (M := M))
    (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ))
    (hbook5 : 4 * ((5 : ℝ≥0) : ℝ) ≤ (blocks.block r).velocityPrice ∧
      4 * ((5 : ℝ≥0) : ℝ) + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * ((5 : ℝ≥0) : ℝ) ^ 2) ≤
        (blocks.block r).comparisonPrice)
    (hsplit : CollaredSplitStagesAt.{u, v, w} ag blocks c s hs g Fstar smooth μ hμ hμ₁ r p windows) :
    ∃ β' : ℝ, 0 ≤ β' ∧ 2 * β' ≤ blockExponent r / 4096 ∧
      PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s : ℝ) * μ) r β' p := by
  obtain ⟨q, J, S, F, C₂, C₃, C₄, hJfin, hJdec, hSn, hSi, hSf, hFn, hFs, hC₂, hC₃, hC₄, hrest⟩ :=
    hsplit
  let _ := hJfin; let _ := hJdec; let _ := hSn; let _ := hSi; let _ := hSf
  let _ := hFn; let _ := hFs; let _ := hC₂; let _ := hC₃; let _ := hC₄
  obtain ⟨j, dual, basis, P, phase, wave, raw, cost, primary, second, third, ⟨fourth⟩⟩ := hrest
  refine ⟨P.β, P.beta_pos.le, P.fine_width, ?_⟩
  exact physicalQuarticPacketSolve_of_split_stages (q := q) j dual basis ag blocks c s hs g Fstar
    smooth μ hμ hμ₁ r P p windows phase wave raw cost hbook5.1 hbook5.2 primary second third fourth

/-- Per-manifold unconditional collared measured-failure dichotomy with explicit
`16`-book and `5`-book block bounds for every `8 ≤ n` and every smooth metric `g`
on a compact smooth Hausdorff `n`-manifold `M : Type u` (zero installation
hypotheses!). -/
theorem unconditional_collared_measured_failure_dichotomy
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (hn : 8 ≤ n) (g : Reference.Draft.Metric n M) :
    ∃ (I : Finset M) (atlas : BufferedScalarAtlas I n M),
      (∀ i z, |atlas.cutoff i z| ≤ 1) ∧
    ∃ (_collar : MaterialPhaseCollar atlas (spatialObservedPriceGeometry atlas).window)
      (reserve : ℝ), 0 < reserve ∧
    ∀ (guard : ℝ) (hg : 0 < guard), guard ≤ reserve →
    ∀ (order sourceOrder : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0) (ε : ℕ → Pos),
      (∀ r, (16 : ℝ≥0) ≤ ∑ i, K r i) → (∀ r, (16 : ℝ≥0) ≤ ∑ i, fee r i) →
      (∀ r, (ε r : ℝ) ≤ (fee r 1 : ℝ)) →
    ∃ blocks : PhysicalTransferBlocks atlas,
      QuarticBlockPrices blocks
        (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
          (K r) (fee r))
        (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
      (∀ r, 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
        4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
          (blocks.block r).comparisonPrice) ∧
      (∀ r, 4 * ((5 : ℝ≥0) : ℝ) ≤ (blocks.block r).velocityPrice ∧
        4 * ((5 : ℝ≥0) : ℝ) + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * ((5 : ℝ≥0) : ℝ) ^ 2) ≤
          (blocks.block r).comparisonPrice) ∧
      (∀ r, CorrectionSourceObservation atlas (blocks.block r)
        (max (sourceOrder r) (blocks.block (r + 1)).grade)) ∧
    ∀ (request common : ℕ → ℝ), (∀ r, 0 < request r) → (∀ r, 0 < common r) →
    ∃ (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r),
      (∀ r, request' r ≤ request r) ∧
      (∀ r, request' r ≤ (demandValueEntry atlas r (ε r) : ℝ)) ∧
      (∀ r, common' r ≤ common r) ∧
    ∀ (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (upper : ℝ), 0 < upper →
    ∃ (Fstar : M → E (criticalDim n))
      (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
      (s : Pos), (s : ℝ) ≤ upper ∧ (s : ℝ) ≤ 1 ∧
      ((∃ F : M → E (criticalDim n), PrescribedMetricWitness g F) ∨
        ∀ (c : I → E n) (windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ)),
          ∃ (hs : (s : ℝ) ≤ 1) (adjusted : ℕ → ℝ)
            (first : PhysicalIterationState (n := n) (M := M))
            (W : Fin 4 → QuarticWeight n M)
            (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)),
            MeasuredCollaredFailureState atlas guard hg order sourceOrder K fee ε blocks
              request common request' common' req' pos' g Fstar smooth s hs μ hμ hμ₁
              c windows adjusted first W r p) := by
  obtain ⟨I, atlas, cut, collar, reserve, hres, atGuard⟩ :=
    original_metric_measured_failure_inputs_all_exponents hn g
  refine ⟨I, atlas, cut, collar, reserve, hres, ?_⟩
  intro guard hg hguard order sourceOrder K fee ε hK hL hslot
  obtain ⟨blocks, prices, sourceObs, atSchedules⟩ :=
    atGuard guard hg hguard order sourceOrder K fee ε hslot
  have hbook16 : ∀ r, 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
        (blocks.block r).comparisonPrice :=
    fun r ↦ quarticBlockPrices_book_bounds_of_sum prices r (hK r) (hL r)
  have hbook5 : ∀ r, 4 * ((5 : ℝ≥0) : ℝ) ≤ (blocks.block r).velocityPrice ∧
      4 * ((5 : ℝ≥0) : ℝ) + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * ((5 : ℝ≥0) : ℝ) ^ 2) ≤
        (blocks.block r).comparisonPrice :=
    fun r ↦ five_book_of_sixteen_book (hbook16 r).1 (hbook16 r).2
  refine ⟨blocks, prices, hbook16, hbook5, sourceObs, ?_⟩
  intro request common req pos
  obtain ⟨request', common', req', pos', hreq_le, hreq_entry, hcomm_le, atSlope⟩ :=
    atSchedules request common req pos
  refine ⟨request', common', req', pos', hreq_le, hreq_entry, hcomm_le, ?_⟩
  intro μ hμ hμ₁ upper hupper
  obtain ⟨Fstar, smooth, s, hs_upper, hs₁, hdich⟩ := atSlope μ hμ hμ₁ upper hupper
  refine ⟨Fstar, smooth, s, hs_upper, hs₁, ?_⟩
  rcases hdich with hWitness | hFail
  · exact Or.inl hWitness
  · right
    intro c windows
    obtain ⟨hs, atWin⟩ := hFail c
    obtain ⟨first, W, hW, hP, hMove, atTail⟩ := atWin windows
    obtain ⟨htail, ht0, ht1⟩ :=
      nativeFirstGridBudget_self_tail atlas blocks request' common' req' pos' guard hg
    obtain ⟨adjusted, hadj, hret, hraw, hpass, hreachW, r, p, hrpos, helig, hreachP,
      hreachAdj, hampReq, hampEntry, hampComm, hampH, hnoSolve, hmin, hAllExp, hAllWidths,
      hGridForcing, hMetricVal, hd1, hd2, hb1, hjets⟩ :=
      atTail _ htail ht0 ht1
    refine ⟨hs, adjusted, first, W, r, p, ?_⟩
    exact ⟨prices, hbook16, hbook5, sourceObs, hreq_le, hreq_entry, hcomm_le, hadj, hret,
      hW, hP, hMove, hraw, hpass, hreachW, hrpos, helig, hreachP, hreachAdj,
      hampReq, hampEntry, hampComm, hampH, hnoSolve,
      fun i hi hir x h1 h2 h3 h4 h5 ↦ hmin i hi hir x ⟨h1, h2, h3, h4, h5⟩,
      hAllExp, hAllWidths, hGridForcing, hMetricVal, hd1, hd2, hb1, hjets⟩

/-- Flexible installation-free root reduction 1 for
`CriticalEmbedding.PrescribedMetricTarget.{u}`: eliminates the entire
installation and reduces `PrescribedMetricTarget.{u}` directly to contradicting
the simultaneous `MeasuredCollaredFailureState` bundle at the single least
failed positive state `(r, p)` for arbitrary legal-order caller schedules
`(guard ≤ reserve, order, sourceOrder, 16-book K/fee, ε, request, common, μ,
upper, c, windows)`. -/
theorem prescribedMetricTarget_of_flexible_measured_failure_contradiction (n₀ : ℕ)
    (hclosed :
      ∀ n : ℕ, max 8 n₀ ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, E n) M] [ConnectedSpace M]
        (g : Reference.Draft.Metric n M)
        (I : Finset M) [DecidableEq I] (atlas : BufferedScalarAtlas I n M),
        (∀ i z, |atlas.cutoff i z| ≤ 1) →
        MaterialPhaseCollar atlas (spatialObservedPriceGeometry atlas).window →
        ∀ (reserve : ℝ), 0 < reserve →
        ∃ (guard : ℝ) (hg : 0 < guard), guard ≤ reserve ∧
        ∃ (order sourceOrder : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0) (ε : ℕ → Pos),
          (∀ r, (16 : ℝ≥0) ≤ ∑ i, K r i) ∧ (∀ r, (16 : ℝ≥0) ≤ ∑ i, fee r i) ∧
          (∀ r, (ε r : ℝ) ≤ (fee r 1 : ℝ)) ∧
        ∀ (blocks : PhysicalTransferBlocks atlas),
          QuarticBlockPrices blocks
            (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
              (K r) (fee r))
            (fun r ↦ quarticBlockVelocityPrice (K r)) →
          (∀ r, 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
            4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
              (blocks.block r).comparisonPrice) →
          (∀ r, 4 * ((5 : ℝ≥0) : ℝ) ≤ (blocks.block r).velocityPrice ∧
            4 * ((5 : ℝ≥0) : ℝ) +
              (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * ((5 : ℝ≥0) : ℝ) ^ 2) ≤
              (blocks.block r).comparisonPrice) →
          (∀ r, CorrectionSourceObservation atlas (blocks.block r)
            (max (sourceOrder r) (blocks.block (r + 1)).grade)) →
          ∃ (request common : ℕ → ℝ), (∀ r, 0 < request r) ∧ (∀ r, 0 < common r) ∧
          ∀ (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r),
            (∀ r, request' r ≤ request r) →
            (∀ r, request' r ≤ (demandValueEntry atlas r (ε r) : ℝ)) →
            (∀ r, common' r ≤ common r) →
            ∃ (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (upper : ℝ), 0 < upper ∧
            ∀ (Fstar : M → E (criticalDim n))
              (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
              (s : Pos), (s : ℝ) ≤ upper → (s : ℝ) ≤ 1 →
              ∃ (c : I → E n) (windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ)),
                ∀ (hs : (s : ℝ) ≤ 1) (adjusted : ℕ → ℝ)
                  (first : PhysicalIterationState (n := n) (M := M))
                  (W : Fin 4 → QuarticWeight n M)
                  (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)),
                  MeasuredCollaredFailureState atlas guard hg order sourceOrder K fee ε blocks
                    request common request' common' req' pos' g Fstar smooth s hs μ hμ hμ₁
                    c windows adjusted first W r p →
                  False) :
    PrescribedMetricTarget.{u} := by
  classical
  refine prescribedMetricTarget_of_connected_draft_witnesses.{u} (max 8 n₀) ?_
  intro n hn M _ _ _ _ _ _ _ g
  obtain ⟨I, atlas, cut, collar, reserve, hres, atGuard⟩ :=
    unconditional_collared_measured_failure_dichotomy (le_trans (le_max_left 8 n₀) hn) g
  obtain ⟨guard, hg, hguard, order, sourceOrder, K, fee, ε, hK, hL, hslot, atBlocks⟩ :=
    hclosed n hn M g I atlas cut collar reserve hres
  obtain ⟨blocks, prices, hbook16, hbook5, sourceObs, atSchedules⟩ :=
    atGuard guard hg hguard order sourceOrder K fee ε hK hL hslot
  obtain ⟨request, common, req, pos, atAligned⟩ :=
    atBlocks blocks prices hbook16 hbook5 sourceObs
  obtain ⟨request', common', req', pos', hreq_le, hreq_entry, hcomm_le, atSlope⟩ :=
    atSchedules request common req pos
  obtain ⟨μ, hμ, hμ₁, upper, hupper, atEmbedding⟩ :=
    atAligned request' common' req' pos' hreq_le hreq_entry hcomm_le
  obtain ⟨Fstar, smooth, s, hs_upper, hs₁, hdich⟩ := atSlope μ hμ hμ₁ upper hupper
  rcases hdich with hWitness | hFail
  · exact hWitness
  · exfalso
    obtain ⟨c, windows, hcontra⟩ := atEmbedding Fstar smooth s hs_upper hs₁
    obtain ⟨hs, adjusted, first, W, r, p, hstate⟩ := hFail c windows
    exact hcontra hs adjusted first W r p hstate

/-- Canonical installation-free root reduction 1 for
`CriticalEmbedding.PrescribedMetricTarget.{u}`: fixes `guard = reserve`,
`K = fee = 4` (giving both `16`-book and `5`-book bounds), `μ = 1`, `upper = 1`,
`c = 0`, and `windows = observedFeedbackMaterialWindows atlas` (whose geometry
literally matches the pre-elected `MaterialPhaseCollar`), reducing
`PrescribedMetricTarget.{u}` directly to contradicting the simultaneous
`MeasuredCollaredFailureState` bundle at `(r, p)` for arbitrary legal-order
caller choices `(order, sourceOrder, ε ≤ 4)` before `blocks` and
`(request, common)` after `blocks`. -/
theorem prescribedMetricTarget_of_measured_failure_contradiction (n₀ : ℕ)
    (hclosed :
      ∀ n : ℕ, max 8 n₀ ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, E n) M] [ConnectedSpace M]
        (g : Reference.Draft.Metric n M)
        (I : Finset M) [DecidableEq I] (atlas : BufferedScalarAtlas I n M),
        (∀ i z, |atlas.cutoff i z| ≤ 1) →
        MaterialPhaseCollar atlas (spatialObservedPriceGeometry atlas).window →
        ∀ (reserve : ℝ) (hres : 0 < reserve),
        ∃ (order sourceOrder : ℕ → ℕ) (ε : ℕ → Pos), (∀ r, (ε r : ℝ) ≤ 4) ∧
        ∀ (blocks : PhysicalTransferBlocks atlas),
          QuarticBlockPrices blocks
            (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
              (fun _ ↦ 4) (fun _ ↦ 4))
            (fun _ ↦ quarticBlockVelocityPrice (fun _ ↦ 4)) →
          (∀ r, 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
            4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
              (blocks.block r).comparisonPrice) →
          (∀ r, 4 * ((5 : ℝ≥0) : ℝ) ≤ (blocks.block r).velocityPrice ∧
            4 * ((5 : ℝ≥0) : ℝ) +
              (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * ((5 : ℝ≥0) : ℝ) ^ 2) ≤
              (blocks.block r).comparisonPrice) →
          (∀ r, CorrectionSourceObservation atlas (blocks.block r)
            (max (sourceOrder r) (blocks.block (r + 1)).grade)) →
          ∃ (request common : ℕ → ℝ), (∀ r, 0 < request r) ∧ (∀ r, 0 < common r) ∧
          ∀ (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r)
            (Fstar : M → E (criticalDim n))
            (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
            (s : Pos) (hs : (s : ℝ) ≤ 1)
            (adjusted : ℕ → ℝ)
            (first : PhysicalIterationState (n := n) (M := M))
            (W : Fin 4 → QuarticWeight n M)
            (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)),
            MeasuredCollaredFailureState atlas reserve hres order sourceOrder
              (fun _ _ ↦ 4) (fun _ _ ↦ 4) ε blocks request common request' common' req' pos'
              g Fstar smooth s hs 1 zero_lt_one le_rfl (fun _ ↦ 0)
              (observedFeedbackMaterialWindows atlas) adjusted first W r p →
            False) :
    PrescribedMetricTarget.{u} := by
  refine prescribedMetricTarget_of_flexible_measured_failure_contradiction.{u} n₀ ?_
  intro n hn M _ _ _ _ _ _ _ g I _ atlas cut collar reserve hres
  obtain ⟨order, sourceOrder, ε, hε, atBlocks⟩ := hclosed n hn M g I atlas cut collar reserve hres
  refine ⟨reserve, hres, le_rfl, order, sourceOrder, fun _ _ ↦ 4, fun _ _ ↦ 4, ε,
    fun _ ↦ four_slot_sum_ge_sixteen, fun _ ↦ four_slot_sum_ge_sixteen,
    fun r ↦ by simpa only [NNReal.coe_ofNat] using hε r, ?_⟩
  intro blocks prices hbook16 hbook5 sourceObs
  obtain ⟨request, common, req, pos, atState⟩ := atBlocks blocks prices hbook16 hbook5 sourceObs
  refine ⟨request, common, req, pos, ?_⟩
  intro request' common' req' pos' _ _ _
  refine ⟨1, zero_lt_one, le_rfl, 1, zero_lt_one, ?_⟩
  intro Fstar smooth s _ _
  refine ⟨fun _ ↦ 0, observedFeedbackMaterialWindows atlas, ?_⟩
  intro hs adjusted first W r p hstate
  exact atState request' common' req' pos' Fstar smooth s hs adjusted first W r p hstate

/-- Flexible installation-free root reduction 2 for
`CriticalEmbedding.PrescribedMetricTarget.{u}`: reduces
`PrescribedMetricTarget.{u}` to producing `PhysicalQuarticPacketSolve ... r β' p`
at ANY admissible exponent `0 ≤ β'`, `2 * β' ≤ blockExponent r / 4096` (using
`all_purchase_exponents`, so downstream solvers can freely pick `β' = P.β`
without matching `blockExponent r / 8192`). -/
theorem prescribedMetricTarget_of_flexible_collared_any_exponent_packet_solve (n₀ : ℕ)
    (hclosed :
      ∀ n : ℕ, max 8 n₀ ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, E n) M] [ConnectedSpace M]
        (g : Reference.Draft.Metric n M)
        (I : Finset M) [DecidableEq I] (atlas : BufferedScalarAtlas I n M),
        (∀ i z, |atlas.cutoff i z| ≤ 1) →
        MaterialPhaseCollar atlas (spatialObservedPriceGeometry atlas).window →
        ∀ (reserve : ℝ), 0 < reserve →
        ∃ (guard : ℝ) (hg : 0 < guard), guard ≤ reserve ∧
        ∃ (order sourceOrder : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0) (ε : ℕ → Pos),
          (∀ r, (16 : ℝ≥0) ≤ ∑ i, K r i) ∧ (∀ r, (16 : ℝ≥0) ≤ ∑ i, fee r i) ∧
          (∀ r, (ε r : ℝ) ≤ (fee r 1 : ℝ)) ∧
        ∀ (blocks : PhysicalTransferBlocks atlas),
          QuarticBlockPrices blocks
            (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
              (K r) (fee r))
            (fun r ↦ quarticBlockVelocityPrice (K r)) →
          (∀ r, 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
            4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
              (blocks.block r).comparisonPrice) →
          (∀ r, 4 * ((5 : ℝ≥0) : ℝ) ≤ (blocks.block r).velocityPrice ∧
            4 * ((5 : ℝ≥0) : ℝ) +
              (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * ((5 : ℝ≥0) : ℝ) ^ 2) ≤
              (blocks.block r).comparisonPrice) →
          (∀ r, CorrectionSourceObservation atlas (blocks.block r)
            (max (sourceOrder r) (blocks.block (r + 1)).grade)) →
          ∃ (request common : ℕ → ℝ), (∀ r, 0 < request r) ∧ (∀ r, 0 < common r) ∧
          ∀ (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r),
            (∀ r, request' r ≤ request r) →
            (∀ r, request' r ≤ (demandValueEntry atlas r (ε r) : ℝ)) →
            (∀ r, common' r ≤ common r) →
            ∃ (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (upper : ℝ), 0 < upper ∧
            ∀ (Fstar : M → E (criticalDim n))
              (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
              (s : Pos), (s : ℝ) ≤ upper → (s : ℝ) ≤ 1 →
              ∃ (c : I → E n) (windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ)),
                ∀ (hs : (s : ℝ) ≤ 1) (adjusted : ℕ → ℝ)
                  (first : PhysicalIterationState (n := n) (M := M))
                  (W : Fin 4 → QuarticWeight n M)
                  (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)),
                  MeasuredCollaredFailureState atlas guard hg order sourceOrder K fee ε blocks
                    request common request' common' req' pos' g Fstar smooth s hs μ hμ hμ₁
                    c windows adjusted first W r p →
                  ∃ β' : ℝ, 0 ≤ β' ∧ 2 * β' ≤ blockExponent r / 4096 ∧
                    PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar ((s : ℝ) * μ) r
                      β' p) :
    PrescribedMetricTarget.{u} := by
  refine prescribedMetricTarget_of_flexible_measured_failure_contradiction.{u} n₀ ?_
  intro n hn M _ _ _ _ _ _ _ g I _ atlas cut collar reserve hres
  obtain ⟨guard, hg, hguard, order, sourceOrder, K, fee, ε, hK, hL, hslot, atBlocks⟩ :=
    hclosed n hn M g I atlas cut collar reserve hres
  refine ⟨guard, hg, hguard, order, sourceOrder, K, fee, ε, hK, hL, hslot, ?_⟩
  intro blocks prices hbook16 hbook5 sourceObs
  obtain ⟨request, common, req, pos, atAligned⟩ :=
    atBlocks blocks prices hbook16 hbook5 sourceObs
  refine ⟨request, common, req, pos, ?_⟩
  intro request' common' req' pos' hreq_le hreq_entry hcomm_le
  obtain ⟨μ, hμ, hμ₁, upper, hupper, atEmbedding⟩ :=
    atAligned request' common' req' pos' hreq_le hreq_entry hcomm_le
  refine ⟨μ, hμ, hμ₁, upper, hupper, ?_⟩
  intro Fstar smooth s hs_upper hs₁
  obtain ⟨c, windows, hsolve⟩ := atEmbedding Fstar smooth s hs_upper hs₁
  refine ⟨c, windows, ?_⟩
  intro hs adjusted first W r p hstate
  obtain ⟨β', _, hfine, hpkt⟩ := hsolve hs adjusted first W r p hstate
  exact hstate.all_purchase_exponents β' hfine hpkt

/-- Canonical installation-free root reduction 2 for
`CriticalEmbedding.PrescribedMetricTarget.{u}`: reduces
`PrescribedMetricTarget.{u}` to producing `PhysicalQuarticPacketSolve ... r β' p`
at ANY admissible exponent `0 ≤ β'`, `2 * β' ≤ blockExponent r / 4096` at the
single collared least failed positive state `(r, p)`. -/
theorem prescribedMetricTarget_of_collared_any_exponent_packet_solve (n₀ : ℕ)
    (hclosed :
      ∀ n : ℕ, max 8 n₀ ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, E n) M] [ConnectedSpace M]
        (g : Reference.Draft.Metric n M)
        (I : Finset M) [DecidableEq I] (atlas : BufferedScalarAtlas I n M),
        (∀ i z, |atlas.cutoff i z| ≤ 1) →
        MaterialPhaseCollar atlas (spatialObservedPriceGeometry atlas).window →
        ∀ (reserve : ℝ) (hres : 0 < reserve),
        ∃ (order sourceOrder : ℕ → ℕ) (ε : ℕ → Pos), (∀ r, (ε r : ℝ) ≤ 4) ∧
        ∀ (blocks : PhysicalTransferBlocks atlas),
          QuarticBlockPrices blocks
            (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
              (fun _ ↦ 4) (fun _ ↦ 4))
            (fun _ ↦ quarticBlockVelocityPrice (fun _ ↦ 4)) →
          (∀ r, 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
            4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
              (blocks.block r).comparisonPrice) →
          (∀ r, 4 * ((5 : ℝ≥0) : ℝ) ≤ (blocks.block r).velocityPrice ∧
            4 * ((5 : ℝ≥0) : ℝ) +
              (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * ((5 : ℝ≥0) : ℝ) ^ 2) ≤
              (blocks.block r).comparisonPrice) →
          (∀ r, CorrectionSourceObservation atlas (blocks.block r)
            (max (sourceOrder r) (blocks.block (r + 1)).grade)) →
          ∃ (request common : ℕ → ℝ), (∀ r, 0 < request r) ∧ (∀ r, 0 < common r) ∧
          ∀ (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r)
            (Fstar : M → E (criticalDim n))
            (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
            (s : Pos) (hs : (s : ℝ) ≤ 1)
            (adjusted : ℕ → ℝ)
            (first : PhysicalIterationState (n := n) (M := M))
            (W : Fin 4 → QuarticWeight n M)
            (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)),
            MeasuredCollaredFailureState atlas reserve hres order sourceOrder
              (fun _ _ ↦ 4) (fun _ _ ↦ 4) ε blocks request common request' common' req' pos'
              g Fstar smooth s hs 1 zero_lt_one le_rfl (fun _ ↦ 0)
              (observedFeedbackMaterialWindows atlas) adjusted first W r p →
            ∃ β' : ℝ, 0 ≤ β' ∧ 2 * β' ≤ blockExponent r / 4096 ∧
              PhysicalQuarticPacketSolve atlas (fun _ ↦ 0) s hs blocks.block g Fstar
                ((s : ℝ) * 1) r β' p) :
    PrescribedMetricTarget.{u} := by
  refine prescribedMetricTarget_of_measured_failure_contradiction.{u} n₀ ?_
  intro n hn M _ _ _ _ _ _ _ g I _ atlas cut collar reserve hres
  obtain ⟨order, sourceOrder, ε, hε, atBlocks⟩ := hclosed n hn M g I atlas cut collar reserve hres
  refine ⟨order, sourceOrder, ε, hε, ?_⟩
  intro blocks prices hbook16 hbook5 sourceObs
  obtain ⟨request, common, req, pos, atState⟩ := atBlocks blocks prices hbook16 hbook5 sourceObs
  refine ⟨request, common, req, pos, ?_⟩
  intro request' common' req' pos' Fstar smooth s hs adjusted first W r p hstate
  obtain ⟨β', _, hfine, hpkt⟩ :=
    atState request' common' req' pos' Fstar smooth s hs adjusted first W r p hstate
  exact hstate.all_purchase_exponents β' hfine hpkt

/-- Flexible installation-free root reduction 3 for
`CriticalEmbedding.PrescribedMetricTarget.{u}` wiring
`PhysicalSpatialCollaredAssembly.physicalQuarticPacketSolve_of_split_stages`
directly into the collared failure dichotomy: reduces `PrescribedMetricTarget.{u}`
to supplying `CollaredSplitStagesAt` (`PrimaryFeedbackComponents (1, 1)` + three
`RegisteredSplitStage`s `i = 0, 1, 2`) at `(r, p)`. -/
theorem prescribedMetricTarget_of_flexible_collared_split_stages (n₀ : ℕ)
    (hclosed :
      ∀ n : ℕ, max 8 n₀ ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, E n) M] [ConnectedSpace M]
        (g : Reference.Draft.Metric n M)
        (I : Finset M) [DecidableEq I] (atlas : BufferedScalarAtlas I n M),
        (∀ i z, |atlas.cutoff i z| ≤ 1) →
        MaterialPhaseCollar atlas (spatialObservedPriceGeometry atlas).window →
        ∀ (reserve : ℝ), 0 < reserve →
        ∃ (guard : ℝ) (hg : 0 < guard), guard ≤ reserve ∧
        ∃ (order sourceOrder : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0) (ε : ℕ → Pos),
          (∀ r, (16 : ℝ≥0) ≤ ∑ i, K r i) ∧ (∀ r, (16 : ℝ≥0) ≤ ∑ i, fee r i) ∧
          (∀ r, (ε r : ℝ) ≤ (fee r 1 : ℝ)) ∧
        ∀ (blocks : PhysicalTransferBlocks atlas),
          QuarticBlockPrices blocks
            (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
              (K r) (fee r))
            (fun r ↦ quarticBlockVelocityPrice (K r)) →
          (∀ r, 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
            4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
              (blocks.block r).comparisonPrice) →
          (∀ r, 4 * ((5 : ℝ≥0) : ℝ) ≤ (blocks.block r).velocityPrice ∧
            4 * ((5 : ℝ≥0) : ℝ) +
              (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * ((5 : ℝ≥0) : ℝ) ^ 2) ≤
              (blocks.block r).comparisonPrice) →
          (∀ r, CorrectionSourceObservation atlas (blocks.block r)
            (max (sourceOrder r) (blocks.block (r + 1)).grade)) →
          ∃ (request common : ℕ → ℝ), (∀ r, 0 < request r) ∧ (∀ r, 0 < common r) ∧
          ∀ (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r),
            (∀ r, request' r ≤ request r) →
            (∀ r, request' r ≤ (demandValueEntry atlas r (ε r) : ℝ)) →
            (∀ r, common' r ≤ common r) →
            ∃ (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (upper : ℝ), 0 < upper ∧
            ∀ (Fstar : M → E (criticalDim n))
              (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
              (s : Pos), (s : ℝ) ≤ upper → (s : ℝ) ≤ 1 →
              ∃ (c : I → E n) (windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ)),
                ∀ (hs : (s : ℝ) ≤ 1) (adjusted : ℕ → ℝ)
                  (first : PhysicalIterationState (n := n) (M := M))
                  (W : Fin 4 → QuarticWeight n M)
                  (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)),
                  MeasuredCollaredFailureState atlas guard hg order sourceOrder K fee ε blocks
                    request common request' common' req' pos' g Fstar smooth s hs μ hμ hμ₁
                    c windows adjusted first W r p →
                  CollaredSplitStagesAt.{u, u, w} atlas blocks c s hs g Fstar smooth
                    μ hμ hμ₁ r p windows) :
    PrescribedMetricTarget.{u} := by
  refine prescribedMetricTarget_of_flexible_collared_any_exponent_packet_solve.{u} n₀ ?_
  intro n hn M _ _ _ _ _ _ _ g I _ atlas cut collar reserve hres
  obtain ⟨guard, hg, hguard, order, sourceOrder, K, fee, ε, hK, hL, hslot, atBlocks⟩ :=
    hclosed n hn M g I atlas cut collar reserve hres
  refine ⟨guard, hg, hguard, order, sourceOrder, K, fee, ε, hK, hL, hslot, ?_⟩
  intro blocks prices hbook16 hbook5 sourceObs
  obtain ⟨request, common, req, pos, atAligned⟩ :=
    atBlocks blocks prices hbook16 hbook5 sourceObs
  refine ⟨request, common, req, pos, ?_⟩
  intro request' common' req' pos' hreq_le hreq_entry hcomm_le
  obtain ⟨μ, hμ, hμ₁, upper, hupper, atEmbedding⟩ :=
    atAligned request' common' req' pos' hreq_le hreq_entry hcomm_le
  refine ⟨μ, hμ, hμ₁, upper, hupper, ?_⟩
  intro Fstar smooth s hs_upper hs₁
  obtain ⟨c, windows, hsplit⟩ := atEmbedding Fstar smooth s hs_upper hs₁
  refine ⟨c, windows, ?_⟩
  intro hs adjusted first W r p hstate
  exact physicalQuarticPacketSolve_of_collaredSplitStagesAt.{u, u, w} atlas blocks c s hs g Fstar
    smooth μ hμ hμ₁ r p windows (hstate.book5 r) (hsplit hs adjusted first W r p hstate)

/-- Canonical installation-free root reduction 3 for
`CriticalEmbedding.PrescribedMetricTarget.{u}` wiring
`PhysicalSpatialCollaredAssembly.physicalQuarticPacketSolve_of_split_stages`
directly on `observedFeedbackMaterialWindows atlas` (matching the pre-elected
`MaterialPhaseCollar`!): reduces `PrescribedMetricTarget.{u}` directly to
supplying `PrimaryFeedbackComponents (1, 1)` + three `RegisteredSplitStage`s
(`i = 0, 1, 2`) at the single collared least failed positive state `(r, p)`
(with `collar`, `GridSecondForcingAt`, `physical_metric_value_of_packet_failure`,
and constant-`3` Hessian jets already in hand!). -/
theorem prescribedMetricTarget_of_collared_split_stages (n₀ : ℕ)
    (hclosed :
      ∀ n : ℕ, max 8 n₀ ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, E n) M] [ConnectedSpace M]
        (g : Reference.Draft.Metric n M)
        (I : Finset M) [DecidableEq I] (atlas : BufferedScalarAtlas I n M),
        (∀ i z, |atlas.cutoff i z| ≤ 1) →
        MaterialPhaseCollar atlas (spatialObservedPriceGeometry atlas).window →
        ∀ (reserve : ℝ) (hres : 0 < reserve),
        ∃ (order sourceOrder : ℕ → ℕ) (ε : ℕ → Pos), (∀ r, (ε r : ℝ) ≤ 4) ∧
        ∀ (blocks : PhysicalTransferBlocks atlas),
          QuarticBlockPrices blocks
            (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
              (fun _ ↦ 4) (fun _ ↦ 4))
            (fun _ ↦ quarticBlockVelocityPrice (fun _ ↦ 4)) →
          (∀ r, 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
            4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
              (blocks.block r).comparisonPrice) →
          (∀ r, 4 * ((5 : ℝ≥0) : ℝ) ≤ (blocks.block r).velocityPrice ∧
            4 * ((5 : ℝ≥0) : ℝ) +
              (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * ((5 : ℝ≥0) : ℝ) ^ 2) ≤
              (blocks.block r).comparisonPrice) →
          (∀ r, CorrectionSourceObservation atlas (blocks.block r)
            (max (sourceOrder r) (blocks.block (r + 1)).grade)) →
          ∃ (request common : ℕ → ℝ), (∀ r, 0 < request r) ∧ (∀ r, 0 < common r) ∧
          ∀ (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r)
            (Fstar : M → E (criticalDim n))
            (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
            (s : Pos) (hs : (s : ℝ) ≤ 1)
            (adjusted : ℕ → ℝ)
            (first : PhysicalIterationState (n := n) (M := M))
            (W : Fin 4 → QuarticWeight n M)
            (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)),
            MeasuredCollaredFailureState atlas reserve hres order sourceOrder
              (fun _ _ ↦ 4) (fun _ _ ↦ 4) ε blocks request common request' common' req' pos'
              g Fstar smooth s hs 1 zero_lt_one le_rfl (fun _ ↦ 0)
              (observedFeedbackMaterialWindows atlas) adjusted first W r p →
            CollaredSplitStagesAt.{u, u, w} atlas blocks (fun _ ↦ 0) s hs g Fstar smooth
              1 zero_lt_one le_rfl r p (observedFeedbackMaterialWindows atlas)) :
    PrescribedMetricTarget.{u} := by
  refine prescribedMetricTarget_of_collared_any_exponent_packet_solve.{u} n₀ ?_
  intro n hn M _ _ _ _ _ _ _ g I _ atlas cut collar reserve hres
  obtain ⟨order, sourceOrder, ε, hε, atBlocks⟩ := hclosed n hn M g I atlas cut collar reserve hres
  refine ⟨order, sourceOrder, ε, hε, ?_⟩
  intro blocks prices hbook16 hbook5 sourceObs
  obtain ⟨request, common, req, pos, atState⟩ := atBlocks blocks prices hbook16 hbook5 sourceObs
  refine ⟨request, common, req, pos, ?_⟩
  intro request' common' req' pos' Fstar smooth s hs adjusted first W r p hstate
  exact physicalQuarticPacketSolve_of_collaredSplitStagesAt.{u, u, w} atlas blocks (fun _ ↦ 0) s hs
    g Fstar smooth 1 zero_lt_one le_rfl r p (observedFeedbackMaterialWindows atlas) (hstate.book5 r)
    (atState request' common' req' pos' Fstar smooth s hs adjusted first W r p hstate)

end CollaredFailureClosure

end CriticalEmbedding.Endpoint
