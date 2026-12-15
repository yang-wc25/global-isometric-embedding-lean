import CriticalEmbedding.Endpoint.AbsoluteEndpointThreshold

/-!
# Root-level funded-row closure for `CriticalEmbedding.PrescribedMetricTarget`

`AbsoluteEndpointThreshold.absoluteEndpoint_grouped_native_atlas_schedules_with_row_price`
retains `FundedUpdatedRoomRows` (giving the actual transported `NormalMeanChart` on every
room covering `M` at every reachable state `‖state.low ag c e‖ ≤ guard`) alongside the
unconstrained `(K, fee, schedule, request)` `NativePricedComponentRunWith` consumer, while
`absoluteEndpoint_original_metric_atlas_schedules` dropped `FundedUpdatedRoomRows`.

This module:
1. Lifts `absoluteEndpoint_grouped_native_atlas_schedules_with_row_price` cleanly to the
   buffered fiber (`absoluteEndpoint_buffered_fiber_funded_row_schedules`) and to an
   arbitrary compact manifold & smooth Riemannian metric `g` at
   `max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n`
   (`absoluteEndpoint_original_metric_funded_row_schedules`), retaining `FundedUpdatedRoomRows`.
2. Proves the universe-polymorphic root reduction
   `prescribedMetricTarget_of_funded_row_reached_components`, reducing
   `CriticalEmbedding.PrescribedMetricTarget.{u}` directly to supplying, after receiving the
   elected mark atlas `ag`, `(L₀, α₀, guard, B₀)` and `FundedUpdatedRoomRows`, a pre-state
   unified budget `(K, fee, sampling, request)` and `FeedbackComponentWeights` at every
   reached state `(r, p)`.
-/

noncomputable section

open Set Function Filter MeasureTheory Matrix Module Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Upgrade GlobalEmbedding.Offline
  CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped BigOperators Classical ContDiff Topology NNReal InnerProductSpace TensorProduct
  Bundle AtlasParameterInstances

namespace CriticalEmbedding.Feedback.Neon2RootFundedRow

open Coefficients Coefficients.Continuation Coefficients.FlagStarRows.SmallPaths
  SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Convergence Convergence.Smoothing Correction.Phase1 Correction.IntegerCarriers
  Reference
  SignedPencils SignedPencils.P03 SignedPencils.P04
  CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
  Installation.FirstJetClass Installation.PolarGap Installation.TerminalShapeBudget
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  GlobalEmbedding.NormalPolar SignedPencilScratch

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) :
    ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1))
    (fun _ : Fin p => Real.Angle)
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

universe u

/-- Explicit basis fixed by `BufferedGaussianMaterialData` for `E n`. -/
def nativeModelBasis (n : ℕ) : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n) :=
  let hd : Module.finrank ℝ (CriticalEmbedding.E n) = n := by simp [CriticalEmbedding.E]
  (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)

/-- Public packaging of the funded-row schedule bundle at dimension `n` and manifold `M`:
elected mark atlas `ag`, uniform guard and row price `(L₀, α₀, guard, B₀)`, and for EVERY
pre-state budget `(K, fee, schedule)` a `NativePricedComponentRunWith` carrying
`FundedUpdatedRoomRows` on the exact same terminal map `F`, scale `e`, and slope `μ`. -/
def OriginalFundedRowSchedules {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [T2Space M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [CompactSpace M]
    (g : Reference.Draft.Metric n M) (hpos : 0 < n)
    (inventory : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n hpos)
    (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E ((n - 2) * (n - 1) / 2))
    (scale chord gap : ℝ)
    (bounds : letI : RiemannianBundle (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      Reference.Draft.heightMargins (fun x ↦ scale • heightMap x)
        (fun x y : M ↦ (riemannianEDist 𝓘(ℝ, CriticalEmbedding.E n) x y).toReal) chord gap)
    (κ : Type*) [DecidableEq κ] : Prop :=
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let q := Fintype.card (Fin inventory.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n)))
  ∃ (Tg : NativeCompactMarkAtlas inventory.atlas n (materialPulseLower 4) (materialPulseUpper 4))
    (ag : BufferedScalarAtlas Tg.ids n M) (unitCut : ∀ i y, |ag.cutoff i y| ≤ 1),
  ∃ (L₀ α₀ guard : ℝ) (hg : 0 < guard), 0 < L₀ ∧ 0 < α₀ ∧
    guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag unitCut).choose_spec.2
      (criticalHeightReadout n h7) (half_pos bounds.1) (half_pos bounds.2.1)).choose ∧
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧
      ∀ (K fee : ℕ → Fin 4 → ℝ≥0) (schedule : (r : ℕ) → PhysicalFeedbackParameters n r),
        Endpoint.NativePricedComponentRunWith ag g h7 (fun x ↦ scale • heightMap x)
          chord gap L₀ α₀ guard hg κ K fee schedule
          (fun F e μ run ↦
            Endpoint.FundedUpdatedRoomRows ag
              (NativeStress.coordinateEquiv (nativeModelBasis n)).toLinearEquiv.symm
              q F e μ guard B₀ ∧ run)

section Lift

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [CompactSpace M]

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Amb" => ReferenceAmbient n
local notation "Qdim" => ((n - 2) * (n - 1) / 2)
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4

/-- Lift `absoluteEndpoint_grouped_native_atlas_schedules_with_row_price` to a
`NamedBufferedGaussianGraphFiber` while retaining `FundedUpdatedRoomRows`. -/
theorem absoluteEndpoint_buffered_fiber_funded_row_schedules
    {pos : 0 < n} {«D» : NativeInventory IM M n pos}
    {f : M → Amb} {seed : UnitReferenceSeed (E := Model) f}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {g g₀ : Reference.Draft.Metric n M} {h₇ : 7 ≤ n}
    {height : M → CriticalEmbedding.E Qdim} {s cb db : ℝ} {lim : M → Amb}
    {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → Amb}
    {fields : ReferencePulseFields (f := f) weight weak}
    {κ : Type*} [DecidableEq κ] (requestedJ : ℕ)
    (hh : ContMDiff IM 𝓘(ℝ, CriticalEmbedding.E Qdim) ∞ height)
    (hlarge : exactNativeGroupThreshold ≤ n)
    (refSmooth : ContMDiff IM 𝓘(ℝ, Amb) ∞ f) (refImm : ∀ x, Injective (mfderiv IM 𝓘(ℝ, Amb) f x))
    (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (hf₀ : ∀ j, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (library : BankCutoffLibrary (I := IM) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse + 1) * colors n) → ℝ))
    (fiber :
      letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      NamedBufferedGaussianGraphFiber «D» seed r Nmin f₀ t (nativeModelBasis n) g old bank w
        region C weight weak fields g₀ h₇ height s
        (fun x y : M ↦ (riemannianEDist IM x y).toReal) cb db lim refImm)
    (margins :
      letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      Reference.Draft.heightMargins (fun x ↦ s • height x)
        (fun x y : M ↦ (riemannianEDist IM x y).toReal) cb db) :
    OriginalFundedRowSchedules g pos «D» h₇ height s cb db margins κ := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  have smoothRaw (j) : ContMDiff IM 𝓘(ℝ, ℝ) ∞ (raw' j) :=
    (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
  let baseCoords : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) :=
    ((w, fun _ ↦ 1), initialMasterChoices n)
  obtain ⟨ρ, _, sf, _, θ, hθ, sw, _, prog, tubes, _, core, outerSet, d, ds, dw, sites, copies, χ,
    inner, layer, _, code, _, _, pick⟩ := fiber
  obtain ⟨z, m, _, candidate, main, _, _, coupled, _, _⟩ :=
    pick 1 zero_lt_one univ isOpen_univ (mem_univ _)
  obtain ⟨hn, hz⟩ := candidate.2.2.2.2.2
  have window :=
    NativeMainlineWindow.basic «D» raw' z m ρ sf θ d ds (nativeModelBasis n) g lowerₚ upperₚ 1 C code main
  obtain ⟨upper, positive, install⟩ :=
    Endpoint.absoluteEndpoint_grouped_native_atlas_schedules_with_row_price (κ := κ)
      (requestedJ := requestedJ) (seed := seed) (hh := hh) (rawSmooth := smoothRaw)
      (core := core) (copies := copies) (g₀ := g₀) (g := g) (lim := lim)
      (weak := weak) (fields := fields) (b := nativeModelBasis n) (hlarge := hlarge)
      (sw := sw) (choices := baseCoords) (K₀ := core) (O₀ := outerSet) (dw := dw)
      (sites := sites) (rankWindow := window) (refSmooth := refSmooth) (refImm := refImm)
      (regular := fun i ↦ (inner i).1) (ranged := fun i ↦ (inner i).2)
      (hsf := prog.switch_smooth) (hds := sites.layout.selector_smooth)
      (hd := sites.layout.donor_smooth) (outer := sites.layout.selector_plateau)
      (layer := layer) (hn := hn) (hz := hz) (margins := margins) rfl
  have buy :=
    original_copy_firsts_and_election «D» z m 35 f₀ hf₀ t (nativeModelBasis n) g ρ sf θ sw core
      outerSet d ds baseCoords dw lowerₚ upperₚ 1 sites tubes (library.1 θ hθ) code C candidate
      copies coupled
  obtain ⟨ε, hε, ⟨solved, _, program, debits⟩, firsts⟩ := buy upper positive
  exact install ε ⟨hε.1, hε.2.le⟩ firsts solved debits program

/-- Absolute-dimension funded-row schedule installation for any compact manifold `M : Type u`
and smooth Riemannian metric `g`, retaining `FundedUpdatedRoomRows` alongside the
unconstrained `(K, fee, schedule)` component run. -/
theorem absoluteEndpoint_original_metric_funded_row_schedules
    {κ : Type*} [DecidableEq κ] (requestedJ : ℕ) (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E Qdim) (scale : ℝ), 0 < scale ∧
    ∃ (chord gap : ℝ)
      (bounds : Reference.Draft.heightMargins (fun x ↦ scale • heightMap x) distance chord gap),
    ∃ (hpos : 0 < n) (inventory : NativeInventory IM M n hpos),
      OriginalFundedRowSchedules g hpos inventory h7 heightMap scale chord gap bounds κ := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hlarge : exactNativeGroupThreshold ≤ n := (le_max_left _ _).trans dimension
  have hg : max originalFourThreshold physicalSchurThreshold ≤ n := (le_max_right _ _).trans dimension
  have h7 : 7 ≤ n :=
    (show 7 ≤ 6400 * (2048 + 1) by decide).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hg))
  obtain ⟨b₀, smoothHeight, _, scale, posScale, reserved, chord, gap, _, _, bounds, elect⟩ :=
    elected_buffered_gaussian_graphs_for_original_metric hg g (fun _ ↦ univ)
      (fun _ ↦ Filter.univ_mem) (fun _ ↦ 0)
  let inclusion := verticalHeightInclusion (Phase1Check.reference_inventory n h7).2.2.1
  let heightMap := inclusion ∘ b₀
  have hh : ContMDiff IM 𝓘(ℝ, CriticalEmbedding.E Qdim) ∞ heightMap :=
    inclusion.toContinuousLinearMap.contMDiff.comp smoothHeight
  obtain ⟨lim, exactMetric, contract⟩ := Reference.exists_c1_reference (by omega) reserved
  obtain ⟨P, a, _, _, smooth, imm, _, _, material⟩ := elect lim exactMetric contract
  obtain ⟨seed, weight, weak, fields, r, _, hpos, inventory, _, C, _, _, old, _, bank, _,
    library, w, t, _, _, atRegion⟩ := material
  have room : 0 < volume (univ : Set (Fin ((inventory.beforePulse + 1) * colors n) → ℝ)) :=
    isOpen_univ.measure_pos volume Set.univ_nonempty
  refine ⟨h7, heightMap, scale, posScale, chord, gap, bounds, hpos, inventory, ?_⟩
  exact absoluteEndpoint_buffered_fiber_funded_row_schedules (κ := κ) requestedJ hh hlarge
    smooth imm r (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ contMDiff_const) t old bank library w
    univ (atRegion univ room) bounds

end Lift

section TargetClosure

/-- Universe-polymorphic root reduction for `CriticalEmbedding.PrescribedMetricTarget.{u}`:
given any producer that, after receiving the elected mark atlas `ag`, uniform guard `(L₀, α₀, guard)`
and room row price `B₀`, picks a pre-state unified budget `(K, fee, sampling, request)` and
supplies `FeedbackComponentWeights` at every reached state `(r, p)` equipped with
`FundedUpdatedRoomRows` (the actual transported `NormalMeanChart` on every room),
`CriticalEmbedding.PrescribedMetricTarget.{u}` holds unconditionally. -/
theorem prescribedMetricTarget_of_funded_row_reached_components
    (solver :
      ∀ {n : ℕ}, max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (CriticalEmbedding.E n) M]
        [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [ConnectedSpace M],
      ∀ (g : Reference.Draft.Metric n M)
        {hpos : 0 < n}
        (inventory : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n hpos)
        (Tg : NativeCompactMarkAtlas inventory.atlas n (materialPulseLower 4) (materialPulseUpper 4))
        (ag : BufferedScalarAtlas Tg.ids n M) (_unitCut : ∀ i y, |ag.cutoff i y| ≤ 1)
        (L₀ α₀ guard : ℝ) (hg : 0 < guard) (_hL : 0 < L₀) (_hα : 0 < α₀)
        (B₀ : ℝ) (_hB : 0 ≤ B₀),
      ∃ (K fee : ℕ → Fin 4 → ℝ≥0) (sampling : (r : ℕ) → PhysicalFeedbackParameters n r)
        (request : ℕ → ℝ) (reqPos : ∀ j, 0 < request j),
        ∀ (blocks : PhysicalTransferBlocks ag),
          (ObservedQuarticBlockPrices blocks
              (fun r ↦ quarticBlockComparisonPrice
                (Convergence.Checks.outputGrade (blockExponent (r + 1))) (K r) (fee r))
              (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
            ∀ r, CorrectionSourceObservation ag (blocks.block r)
              (quarticFeedbackOrder (blocks.block (r + 1)).grade (nativeGridFeedbackDepth n r))) →
        ∀ (mc : ℝ) (mcPos : 0 < mc), WeightMetricAllowance g ag mc →
          let analytic := weightInitialAllowance request mc
          let h := installedQuarticAmplitude ag blocks analytic guard hg
          let spec := installedQuarticAmplitude_spec ag blocks analytic
            (weightInitialAllowance_pos reqPos mcPos) guard hg
          let depth := nativeGridFeedbackDepth n
          let q := Fintype.card (Fin inventory.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n)))
          ∀ (F : M → CriticalEmbedding.E (criticalDim n))
            (smooth : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E (criticalDim n)) ∞ F)
            (e : Scale) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1),
            Endpoint.FundedUpdatedRoomRows ag
              (NativeStress.coordinateEquiv (nativeModelBasis n)).toLinearEquiv.symm
              q F e μ guard B₀ →
            ∀ (c : Tg.ids → CriticalEmbedding.E n) (narrow : (e : ℝ) ≤ 1)
              (budget : ℕ → ℝ) (rowPrice : ℝ),
              (∀ r, 0 < budget r ∧ budget r ≤ analytic r) →
              budget 0 = analytic 0 →
              installedQuarticAmplitude ag blocks budget guard hg = h →
              0 ≤ rowPrice →
              EndpointReferenceTable ag blocks c e F budget guard hg →
              InstalledReferenceRows ag blocks.block c e F h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) →
              EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks depth) c e narrow g F
                μ L₀ α₀ h budget guard hg →
              FeedbackReferenceTables ag c e F h (blocks.block 0).ε (allQuarticOrders blocks depth 0) →
              ReachedFeedbackComponents (κ := ℕ ⊕ ℕ) ag blocks depth g F smooth μ hμ hμ₁ c e narrow
                K fee budget sampling guard hg h spec.1 spec.2.1 L₀ α₀ rowPrice) :
    CriticalEmbedding.PrescribedMetricTarget.{u} := by
  apply prescribedMetricTarget_iff_connected_tail.mpr
  refine ⟨max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold), ?_⟩
  intro n hn M _ _ _ _ _ _ _ g
  obtain ⟨h7, heightMap, scale, _, chord, gap, bounds, hpos, inventory, schedules⟩ :=
    absoluteEndpoint_original_metric_funded_row_schedules (κ := ℕ ⊕ ℕ) 0 g hn
  obtain ⟨Tg, ag, unitCut, L₀, α₀, guard, hg, hL, hα, _, B₀, hB, runAll⟩ := schedules
  obtain ⟨K, fee, sampling, request, reqPos, buildReached⟩ :=
    solver hn M g inventory Tg ag unitCut L₀ α₀ guard hg hL hα B₀ hB
  obtain ⟨blocks, ticket, mc, mcPos, allowance, atRequest⟩ := runAll K fee sampling
  obtain ⟨F, smooth, e, μ, hμ, hμ₁, _, _, fundedRows, atCenters⟩ := atRequest request reqPos
  obtain ⟨narrow, budget, rowPrice, hbud, hbud0, hamp, hrow, href, hinst, hread, htab, toSeries⟩ :=
    atCenters (fun _ ↦ 0)
  have hreached := buildReached blocks ticket mc mcPos allowance F smooth e μ hμ hμ₁ fundedRows
    (fun _ ↦ 0) narrow budget rowPrice hbud hbud0 hamp hrow href hinst hread htab
  obtain ⟨H, fields, _, _, witness⟩ := toSeries hreached
  exact ⟨_, witness⟩

end TargetClosure

#print axioms CriticalEmbedding.Feedback.Neon2RootFundedRow.absoluteEndpoint_buffered_fiber_funded_row_schedules
#print axioms CriticalEmbedding.Feedback.Neon2RootFundedRow.absoluteEndpoint_original_metric_funded_row_schedules
#print axioms CriticalEmbedding.Feedback.Neon2RootFundedRow.prescribedMetricTarget_of_funded_row_reached_components

end CriticalEmbedding.Feedback.Neon2RootFundedRow
