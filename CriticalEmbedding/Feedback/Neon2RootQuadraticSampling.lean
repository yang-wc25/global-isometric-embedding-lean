import CriticalEmbedding.Reference.C1Realization
import CriticalEmbedding.Coefficients.NativePurchasedShapeHistory
import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredQuotePrograms
import CriticalEmbedding.Coefficients.NativeElectionQuoteFees
import CriticalEmbedding.Feedback.RecordedPacketContinuation

/-!
# Amplitude Monotonicity & Unconditional Quadratic Fixed-Moment Sampling Installation (`Neon2RootQuadraticSampling`)

Modular zero-blocker slices extracted from `Neon2UnconditionalGaussianEntrance.lean` (Section 1)
and `Neon2TwoBandRootEntrance.lean` (Section 1), cleanly decoupled from `NativeSmoothedShapeElection`
onto verified `C1Realization`, `NativePurchasedShapeHistory`, `NativeMeasuredAnchoredQuotePrograms`,
`NativeElectionQuoteFees`, and `RecordedPacketContinuation`:
- `CriticalEmbedding.Feedback.Neon2UnconditionalGaussianEntrance.reached_amplitude_le_initial`
- `CriticalEmbedding.Feedback.Neon2TwoBandRootEntrance.seven_le_of_originalMeasuredThreshold'`
- `CriticalEmbedding.Feedback.Neon2TwoBandRootEntrance.exists_unconditional_quadratic_sampling_installation`
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal TensorProduct

namespace CriticalEmbedding.Feedback.Neon2UnconditionalGaussianEntrance

open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

universe u v

/-- Every state reached from `start` along `finiteExitSystem` has amplitude at most
`start.amplitude`, because each `PhysicalFiniteStep` raises the amplitude (`∈ (0, 1)`)
to the exponent `65 / 32 ≥ 1`. -/
theorem reached_amplitude_le_initial {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {ι : Type v} [Fintype ι]
    (A : BufferedScalarAtlas ι n M) (c : ι → E n) (s : {r : ℝ // 0 < r})
    (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (Fstar : M → E (criticalDim n)) (σ : ℝ) (β cap : ℕ → ℝ) (ρ : ℝ)
    (record : ℕ → PhysicalIterationState (n := n) (M := M) →
      PhysicalIterationState (n := n) (M := M) → Prop)
    (start : PhysicalIterationState (n := n) (M := M)) :
    ∀ {r : ℕ} {p : PhysicalIterationState (n := n) (M := M)},
      (finiteExitSystem A c s hs b g Fstar σ β cap ρ).Reached record start r p →
      p.amplitude ≤ start.amplitude := by
  intro r p hreach
  induction hreach with
  | initial => exact le_rfl
  | @step _ p _ _ hop _ ih =>
    have hstep : _ ≤ p.amplitude := by
      rw [hop.amplitude]
      exact (Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le (by norm_num)).trans
        (by rw [Real.rpow_one])
    exact hstep.trans ih
  | @exit _ p _ _ hop _ _ _ ih =>
    have hstep : _ ≤ p.amplitude := by
      rw [hop.amplitude]
      exact (Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le (by norm_num)).trans
        (by rw [Real.rpow_one])
    exact hstep.trans ih

end CriticalEmbedding.Feedback.Neon2UnconditionalGaussianEntrance

namespace CriticalEmbedding.Feedback.Neon2TwoBandRootEntrance

open CriticalEmbedding.Phase1
open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.Coefficients.NativeStress
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open scoped CriticalEmbedding.Coefficients.Continuation.AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
  NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  have : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Fin p → Real.Angle) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)
private local instance nativeMark_borel (k : ℕ) : BorelSpace (SignedPencils.P04.NativeMarkSource 96 k) := by
  unfold SignedPencils.P04.NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance
private local instance nativeMark_haar (k : ℕ) :
    (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)).IsAddHaarMeasure :=
  nativeMark_volume_haar k

universe u

theorem seven_le_of_originalMeasuredThreshold' {n : ℕ}
    (hn : originalMeasuredThreshold ≤ n) : 7 ≤ n :=
  (show 7 ≤ 6400 * (2048 + 1) by decide).trans
    ((le_max_right _ _).trans ((le_max_left _ _).trans (originalMeasuredThreshold_spec hn).1))

/-- Unconditionally extracts the preferred finite chart atlas, free reference spray,
`OriginalQuadraticFixedMomentSamplingAt`, and all underlying geometric/debit hypotheses for every
compact smooth boundaryless `n`-manifold `(M, g)` with `originalMeasuredThreshold ≤ n`. -/
theorem exists_unconditional_quadratic_sampling_installation {n : ℕ}
    (hn : originalMeasuredThreshold ≤ n)
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M]
    (g : Reference.Draft.Metric n M) :
    let h₇ : 7 ≤ n := seven_le_of_originalMeasuredThreshold' hn
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist 𝓘(ℝ, E n) x y).toReal
    let hd : Module.finrank ℝ (E n) = n := by simp [CriticalEmbedding.E]
    let basis₀ : Module.Basis (Fin n) ℝ (E n) :=
      (Module.finBasis ℝ (E n)).reindex (finCongr hd)
    let eb : Module.Basis (Fin n) ℝ (E n) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    ∃ (height : M → E ((n - 2) * (n - 1) / 2))
      (hh : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E ((n - 2) * (n - 1) / 2)) ∞ height)
      (s : ℝ), 0 < s ∧
    ∃ (g₀ : Reference.Draft.Metric n M) (cb db : ℝ),
      Reference.Draft.heightMargins (fun x => s • height x) dist cb db ∧
      ∃ (lim refF : M → ReferenceAmbient n)
        (smoothRef : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ReferenceAmbient n) ∞ refF)
        (immRef : ∀ x, Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, ReferenceAmbient n) refF x))
        (indices : Finset M) (atlas : BufferedScalarAtlas indices n M),
        (∀ i w, |atlas.cutoff i w| ≤ 1) ∧
        (∀ i : indices, (atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ, E n) (i : M)) ∧
        ∃ (seed : UnitReferenceSeed (E := E n) refF)
          (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
          (fields : ReferencePulseFields (f := refF) weight weak)
          (rad : ℝ) (hpos : 0 < n) («D» : NativeInventory 𝓘(ℝ, E n) M n hpos)
          (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
          (ρ sf : OldLine n → M → ℝ)
          (θ : Fin 2 → M → ℝ)
          (K : RetainedSite n («D».beforePulse + 1) → Set M)
          (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ)
          (copies : ClosedCopyPrograms «D».name K d ds)
          (χ : RetainedSite n («D».beforePulse + 1) → M → ℝ)
          (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
          (z : NativeInteger n hpos (fun _ => 0)) (m : MasterChoices n)
          (ε : ℝ) (raw : «D».Inputs → M → ℝ)
          (rawSmooth : ∀ j, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (raw j))
          (B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
          (live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε (1 : ℝ) C code (f := refF)
            (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B')
          (p : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ),
          p ∈ Metric.ball 0 1 ∧
          OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds (1 : ℝ) C code ε
            (materialPulseInterval 4).2.1.le (fun _ _ => (1 : ℝ)) B' immRef p ∧
          SignedSolvedAt «D» raw z m ρ θ d ds (1 : ℝ) C code ε ∧
          ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε (1 : ℝ) C code basis₀ g weight rad ∧
          (∀ i, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (d i)) ∧
          (∀ i, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (sf i)) ∧
          (∀ i, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (ds i)) ∧
          (∀ i, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (χ i)) ∧
          (∀ i, Set.range (χ i) ⊆ Icc (0 : ℝ) 1) ∧
          (∀ i, tsupport (d i) ⊆ interior {x | ds i x = 1}) ∧
          (∀ i, tsupport (d i) ⊆ interior {x | χ i x = 1} ∧ tsupport (χ i) ⊆ interior {x | ds i x = 1}) ∧
          WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code (originalPaidCopyWeight K copies) ε
            (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
              restoredScalarList hpos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε) ∧
          (∃ hn100 : 100 ≤ n, z.normalized (fundedTorusAxis n) ∈ separatedPublicNumbers hn100) ∧
          GraphDebitPrices «D» raw z m ρ sf θ d ds ε (1 : ℝ) C code g g₀ h₇ height s dist cb db lim
            χ weight weak fields ∧
          ∃ (radius : ℝ) (hradius : 0 < radius)
            (cbk : OriginalTerminalTemplates (names := inventoryMeasuredRowNames «D»)
              (atlas := atlas) (g := g) (spray := live) (q := p) (fields := fields)
              (registeredMaterialTensor n) basis₀ (fun i : indices => (i : M))
              (registeredStressCoordinateMetric n) eb
              (fun _ _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
              (fun _ _ k => nativeSamplingUnitBall k) radius),
            (∀ i side room, (cbk.template i side room).QuadraticWindows) ∧
            let book : OriginalTerminalTemplates (names := inventoryMeasuredRowNames «D»)
                (atlas := atlas) (g := g) (spray := live) (q := p) (fields := fields)
                (registeredMaterialTensor n) basis₀ (fun i : indices => (i : M))
                (registeredStressCoordinateMetric n) eb
                (fun _ _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
                (fun _ _ k => nativeSamplingUnitBall k) (radius / 2) :=
              { rooms := cbk.rooms
                cover := cbk.cover
                margin := fun i side room => (half_le_self hradius.le).trans (cbk.margin i side room)
                template := fun i side room =>
                  (cbk.template i side room).smaller (radius / 2) (half_pos hradius) (half_le_self hradius.le) }
            ∃ (δ₁ : ℝ) (hδ : 0 < δ₁) (hsmall : δ₁ ≤ radius / 2)
              (bank : book.Anchors δ₁ hδ hsmall)
              (tolerance : ℝ) (htol : 0 < tolerance),
              tolerance ≤ radius / 2 ∧ tolerance ≤ δ₁ / 8 ∧
              bank.sampledBookPrices true ∧
              (∀ J : ℕ, ∃ cost > 0, ∀ a ∈ Icc 0 (radius / 2), book.AngularHaarJets δ₁ 3 a J cost) ∧
              originalTerminalOrbitBook (names := inventoryMeasuredRowNames «D») (atlas := atlas)
                (g := g) (spray := live) (q := p) (fields := fields) (registeredMaterialTensor n)
                basis₀ (fun i : indices => (i : M)) (registeredStressCoordinateMetric n) eb
                (fun _ _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
                (fun _ _ k => nativeSamplingUnitBall k) (radius / 2) ∧
              originalNominalKernelAllowance (qFrame := criticalDim n - n) (atlas := atlas) (g := g)
                (spray := live) (q := p) (fields := fields) (registeredMaterialTensor n)
                basis₀ (fun i : indices => (i : M)) (radius / 2) tolerance ∧
              originalFullRankAllowance (qFrame := criticalDim n - n) (atlas := atlas) (g := g)
                (spray := live) (q := p) (fields := fields) (registeredMaterialTensor n)
                basis₀ (fun i : indices => (i : M)) tolerance ∧
              ∃ (physical : ℝ), 0 < physical ∧ ∃ (γ : ℝ), 0 < γ ∧ ∃ (scalar : ℝ), 0 < scalar ∧
                ∀ m₁ : ℕ, ∃ quote : bank.WeakMaterialQuote tolerance physical γ scalar m₁,
                  quote.AngularStageLaw (anchors := bank) true := by
  intro h₇
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro dist hd basis₀ eb
  have h2 : 2 < n := by omega
  have horizontal : Reference.Draft.horizontalStart n M :=
    Reference.horizontalStart_of_compact_manifold (M := M) h2
  obtain ⟨b₀, _, _, _, hh, _, _, s, hs, g₀, cb, db, _, _, margins, _, _,
    lim, _, _, refF, a, _, _, smoothRef, immRef, _, _,
    indices, atlas, unitCutoff, charts, _, preferredMat⟩ :=
    original_metric_preferred_gaussian_histories (M := M) hn g (fun _ => Set.univ)
      (fun _ => Filter.univ_mem) (fun _ => 0) horizontal
  obtain ⟨seed, weight, weak, fields, rad, _hrad, hpos, «D», _, C, _, _,
    old, _, bank₀, _, _, w, t, _, _, fiber⟩ := preferredMat
  let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
  let raw : «D».Inputs → M → ℝ := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let rawSmooth : ∀ j, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (raw j) :=
    fun j => contMDiff_const.add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
  obtain ⟨ρ, _, sf, _, θ, _, sw, _, prog, _, _, K, O, d, ds, η, sites, copies, χ,
    hχ, hlayer, _, code, _, _, hpick⟩ := fiber
  obtain ⟨z, m, _, hcand, _, _, _, _, floor, _, hnext⟩ :=
    hpick 1 zero_lt_one Set.univ isOpen_univ (Set.mem_univ _)
  obtain ⟨ε, _, _, hsolve, hgeom, hfirsts, hprices, hprogram⟩ := hnext 1 zero_lt_one
  obtain ⟨hn100, hsep⟩ := hcand.2.2.2.2.2
  have houter : ∀ i, tsupport (d i) ⊆ interior {x | ds i x = 1} := by
    intro i x hx
    have hχ1 : χ i x = 1 := interior_subset ((hlayer i).1 hx)
    exact (hlayer i).2 (subset_tsupport (χ i) (show χ i x ≠ 0 by simpa only [hχ1] using (one_ne_zero : (1 : ℝ) ≠ 0)))
  obtain ⟨_, _, B', _, _, _, _, _, live, oldP, _, p, hp,
    regular, hrot, _, _, _, _, _, _, menus⟩ := hprogram
  obtain ⟨rawRadius, κ, jets, total, geometry₀, hrawPos, hκPos, _, _, _, chartRooms, _⟩ := menus 1
  obtain ⟨radius, hradius, bookFn⟩ := FiniteGaussianChartRooms.original_preferred_weak_quadratic_templates
    (tensor := registeredMaterialTensor n) (names := inventoryMeasuredRowNames «D»)
    (spray := live) (q := p) (seed := seed) (fields := fields)
    basis₀ smoothRef immRef oldP regular 1 rawRadius κ jets total geometry₀ hrawPos.le hκPos.le
    (fun i : indices => (i : M)) charts chartRooms hgeom fields.1 rawSmooth
    sites.layout.donor_smooth prog.switch_smooth sites.layout.selector_smooth hsolve.2.1
    (registeredStressCoordinateMetric n) (registeredStressCoordinateMetric_positive n) eb
    (fun _ _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
    (fun _ _ k => nativeMark_volume_haar k)
    (fun _ _ k => nativeSamplingUnitBall k)
    (fun _ _ k => nativeSamplingUnitBall_compact k)
  obtain ⟨cbk, hweakFull, hquadFull⟩ := bookFn radius hradius le_rfl
  let book : OriginalTerminalTemplates (names := inventoryMeasuredRowNames «D»)
      (atlas := atlas) (g := g) (spray := live) (q := p) (fields := fields)
      (registeredMaterialTensor n) basis₀ (fun i : indices => (i : M))
      (registeredStressCoordinateMetric n) eb
      (fun _ _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
      (fun _ _ k => nativeSamplingUnitBall k) (radius / 2) :=
    { rooms := cbk.rooms
      cover := cbk.cover
      margin := fun i side room => (half_le_self hradius.le).trans (cbk.margin i side room)
      template := fun i side room =>
        (cbk.template i side room).smaller (radius / 2) (half_pos hradius) (half_le_self hradius.le) }
  have hweakHalf : ∀ i side room, (book.template i side room).WeakFloor (nativeWeakOutputRead (inventoryMeasuredRowNames «D»)) :=
    fun i side room => (cbk.template i side room).weakFloor_smaller _ (hweakFull i side room)
      (radius / 2) (half_pos hradius) (half_le_self hradius.le)
  have hquadHalf : ∀ i side room, (book.template i side room).QuadraticWindows :=
    fun i side room => (cbk.template i side room).quadraticWindows_smaller (hquadFull i side room)
      (radius / 2) (half_pos hradius) (half_le_self hradius.le)
  have hcutIn (i : indices) : tsupport (atlas.cutoff i) ⊆ (extChartAt 𝓘(ℝ, E n) (i : M)).target := by
    simpa only [← charts i] using atlas.supportCutoff i
  obtain ⟨δ_rec, hδ_rec, keep⟩ := FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery
    (b := basis₀) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := (1 : ℝ)) (C := C) (code := code) (weight := weight)
    (Radii := fun _ _ => 1) (baseField := B') (spray := live) (parameter := p)
    (bounded := fun h x => (fields.2.1 h x).2) (j := registeredMaterialTensor n) g immRef oldP
    smoothRef regular 1 rawRadius κ jets total geometry₀ hrawPos.le hκPos.le
    (fun i : indices => (i : M)) (originalCutoffBody atlas (fun i : indices => (i : M)))
    (fun i => originalCutoffBody_compact atlas (fun i : indices => (i : M)) i (hcutIn i))
    (fun i => originalCutoffBody_source atlas (fun i : indices => (i : M)) i (hcutIn i))
    chartRooms hgeom fields.1 rawSmooth sites.layout.donor_smooth prog.switch_smooth
    sites.layout.selector_smooth hsolve.2.1 (inventoryMeasuredRowNames «D»)
    (registeredStressCoordinateMetric n) (registeredStressCoordinateMetric_positive n) eb
    (radius / 2) (half_pos hradius)
  obtain ⟨δ₁, hδ, hsmall, bank, paid, uniform⟩ :=
    book.original_prepaid_gaussian_bounds_uniform (half_pos hradius) charts smoothRef immRef oldP
      regular 1 rawRadius κ jets total geometry₀ hrawPos.le hκPos.le chartRooms hgeom fields.1
      rawSmooth sites.layout.donor_smooth prog.switch_smooth sites.layout.selector_smooth hsolve.2.1
      (registeredStressCoordinateMetric_positive n) (fun _ _ k => nativeMark_volume_haar k)
      (fun _ _ k => nativeSamplingUnitBall_compact k)
      (fun _ _ k => nativeSamplingUnitBall_pos k volume) 3
  obtain ⟨_, _, _, _, _, lam, hlam, _, _, gaussian, _⟩ := paid.2
  obtain ⟨physical, hphys, first⟩ := book.tested_angular_haar_floor_of_gaussian
    (registeredStressCoordinateMetric_positive n) (fun _ _ k => nativeMark_volume_haar k)
    (fun _ _ k => nativeSamplingUnitBall_compact k)
    (fun _ _ k => nativeSamplingUnitBall_pos k volume)
    hsmall (half_pos hradius) hlam (show 0 < (radius / 2) ^ 2 by positivity) gaussian
  obtain ⟨γ, hγ, coord⟩ := bank.coordinate_margin charts physical hphys
  let initial := min (radius / 2) δ_rec
  have hi : 0 < initial := lt_min (half_pos hradius) hδ_rec
  let tolerance := min initial (δ₁ / 8)
  have htol : 0 < tolerance := lt_min hi (div_pos hδ (by norm_num))
  have hfit : tolerance ≤ radius / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have htolLe : tolerance ≤ δ₁ / 8 := min_le_right _ _
  obtain ⟨scalar, hscalar, quotes⟩ := bank.initial_fixed_moment_quotes (rawSmooth := rawSmooth)
    charts fields.1 sites.layout.donor_smooth prog.switch_smooth sites.layout.selector_smooth
    hsolve.2.1 (fun _ _ k => nativeSamplingUnitBall_compact k)
    (half_pos hradius) paid uniform hweakHalf physical γ tolerance hγ htol htolLe first coord
  obtain ⟨_, _, hLawQ, hBuyQ⟩ := quotes
  refine ⟨_, hh, s, hs, g₀, cb, db, margins, lim, refF, smoothRef, immRef,
    indices, atlas, unitCutoff, charts,
    seed, weight, weak, fields, rad, hpos, «D», C, ρ, sf, θ, K, d, ds, copies, χ, code,
    z, m, ε, raw, rawSmooth, B', live, p, hp, hrot, hsolve, hgeom,
    sites.layout.donor_smooth, prog.switch_smooth, sites.layout.selector_smooth,
    (fun i => (hχ i).1), (fun i => (hχ i).2), houter, hlayer, hfirsts, ⟨hn100, hsep⟩, hprices,
    radius, hradius, cbk, hquadFull, δ₁, hδ, hsmall, bank, tolerance, htol, hfit, htolLe,
    ⟨paid, hquadHalf⟩, uniform, book.orbitBook (tensor := registeredMaterialTensor n), ?_, ?_,
    physical, hphys, γ, hγ, scalar, hscalar, ?_⟩
  · intro i w hwin late frame F hnear v null unit
    exact (keep i).2 w hwin late frame F
      (hnear.trans ((min_le_left _ _).trans (min_le_right _ _))) v null unit
  · intro i w hwin late frame F hnear
    exact (keep i).1 w hwin late frame F
      (hnear.trans ((min_le_left _ _).trans (min_le_right _ _)))
  · intro m₁
    obtain ⟨quote, hsame, hunif⟩ := hBuyQ m₁
    refine ⟨quote, ?_, hunif, uniform⟩
    rw [hsame]
    exact hLawQ

end CriticalEmbedding.Feedback.Neon2TwoBandRootEntrance
