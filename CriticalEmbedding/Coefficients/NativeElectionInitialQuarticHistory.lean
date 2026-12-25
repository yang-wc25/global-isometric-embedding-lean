import CriticalEmbedding.Coefficients.NativeElectionQuoteFees
import CriticalEmbedding.Coefficients.NativePolarAxisInstallation
import CriticalEmbedding.Coefficients.NativeInitialAffineFlight
import CriticalEmbedding.Coefficients.NativeTwoColumnSchedule
import CriticalEmbedding.Coefficients.NativeSignedSolveWindow
import CriticalEmbedding.Coefficients.NativeGraphDebitPrices

/-!
# Initial Quartic Flight, Density Cap, and Quoted History Purchases (`NativeElectionInitialQuarticHistory`)

Modular zero-blocker slice extracted from `NativeElectionInitialDensity.lean` (lines 290–415 and
lines 591–952), cleanly decoupled from `NativeMeasuredSmoothedShape` onto verified
`NativeElectionQuoteFees`, `NativePolarAxisInstallation`, `NativeInitialAffineFlight`, and
`NativeTwoColumnSchedule`:
- `elect_first_quartic_flight_and_density`
- `OriginalMaterialQuoteSamplingAt.initial_quartic_history_at_order`
- `OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history_at_order`
- `OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history`
- `OriginalWeakGaussianSamplingAt.initial_quartic_history`
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances NativeRadialOperators

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  have : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

open CategoryTheory MeasureTheory NativeStress
open scoped Manifold MeasureTheory
open _root_.CriticalEmbedding.Endpoint CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers SignedPencils.P04
open GaussianPrimary

attribute [local instance] NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0 < n}

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _))

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7 ≤ n)
  (height : M → CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse + 1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

variable (hh : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}

variable (rawSmooth : ∀ i, ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse + 1) → Set M)
  (copies : ClosedCopyPrograms «D».name core d ds)

variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}
variable {qFrame : ℕ} {names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Amb" => ReferenceAmbient n
local notation "bCount" => «D».beforePulse
local notation "ψ" => originalPaidCopyWeight core copies
local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "ord" t:arg => (fun i : Fin bCount => prefixRatio t i.castSucc)
local notation "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation "termR" τ:arg t:arg => totalRatio τ t
local notation "debit" held:arg τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation "Φ" => solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

section FirstPhysicalPurchases

/-- Buy the affine flight and the physical two-band density cap on the original
atlas before the metric tolerance, the requested entries and the held strength.
The positive-order fee here is the one built from the common solved source
and sheet prices. The reference and its whole quartic run are those returned
by the same purchase. -/
theorem elect_first_quartic_flight_and_density
    {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    (tensor₀ : V₀ ≃ₗ[ℝ] SymmetricSquare Model) (shapeOrder : ℕ)
    (unitCutoff : ∀ i y, |atlas.cutoff i y| ≤ 1)
    (refSmooth : ContMDiff IM 𝓘(ℝ, Amb) ∞ f) (refImm : ∀ x, Injective (mfderiv IM 𝓘(ℝ, Amb) f x))
    (regular : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (χ i)) (ranged : ∀ i, range (χ i) ⊆ Icc 0 1)
    (hsf : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (sf i)) (hds : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (ds i))
    (hd : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (d i)) (outer : ∀ i, tsupport (d i) ⊆ interior {x | ds i x = 1})
    (layer : ∀ j, tsupport (d j) ⊆ interior {x | χ j x = 1} ∧ tsupport (χ j) ⊆ interior {x | ds j x = 1})
    (firsts : WholePaymentFirsts.{_, 0, 0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100 ≤ n) (hz : z.normalized (fundedTorusAxis n) ∈ separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : let fullOrder := max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0) + 1)
      ∃ L α radius : ℝ, 0 < L ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧
      ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r, CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r + 1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G := max (fullOrder + 1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r, firstMeasuredFeedbackOrder chosen G r =
        quarticFeedbackOrder (chosen.block (r + 1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f), ∃ charge > (0 : ℝ),
      let J := quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0 : Fin 2).castSucc + 3
      ∀ bill valueCost firstCost K limit motion flight : ℝ, 0 ≤ bill → 0 ≤ valueCost → 0 ≤ firstCost → 0 ≤ K →
      0 < limit → 0 < motion → 0 < flight →
      ∃ rowLow > 0, ∃ rowHigh > 0, ∃ frameLow > 0, ∃ frameHigh > 0, ∃ Λ ≥ 0, ∃ geometricEntry > 0,
      geometricEntry ≤ 1 ∧ (∀ aPos : 0 < α, ∀ fPos : 0 < 1 + flight,
        geometricEntry ≤ firstRelativeFrameEntry n (criticalDim n) L α Λ (1 + flight) aPos fPos) ∧
      rooms.InitialFlightAt (g := g) J rowLow rowHigh frameLow frameHigh K limit
        motion (1 + flight) geometricEntry ∧
      InitialAffineFlightPrices (atlas := atlas) (tensor := tensor₀) (qFrame := qFrame)
        (chosen.block 0).grade (J + 513) L α bill room 1 valueCost firstCost K rowLow rowHigh frameLow frameHigh Λ ∧
      ∀ (par : PhysicalFeedbackParameters n 0) (geometry : MixedPriceGeometry atlas) (count : ℕ),
      ∀ tensorPrice mass joint rate value bound γ slow scalar : ℝ, ∀ ratePos : 0 < rate, ∀ marginPos : 0 < γ,
      let sheetFees := physicalSolvedSourcePrices atlas geometry tensor₀ J count
        (‖integerFeedbackStressRead tensor₀‖ * tensorPrice) mass joint rate value bound (γ / 2) slow scalar ratePos (half_pos marginPos)
      let pdeEntry := physicalSharedDensityEntry par flight atlas.radius sheetFees J
      ∃ mc : ℝ, ∃ mcPos : 0 < mc, mc ≤ geometricEntry ∧ mc ≤ pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request : ℕ → ℝ, ∀ req : ∀ j, 0 < request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (fullOrder + 1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0 < h₀ ∧ h₀ ≤ request 0 ∧ h₀ ≤ geometricEntry ∧ h₀ ≤ pdeEntry ∧
          ∀ budget : ℕ → ℝ, budget 0 = initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive = h₀ ∧
            ∀ amplitude : ℝ, 0 < amplitude → amplitude ≤ installedQuarticAmplitude atlas chosen budget room positive →
              amplitude ≤ geometricEntry ∧ amplitude ≤ pdeEntry ∧ amplitude ≤ physicalObserverEntry 0 flight atlas.radius ∧
              128 * physicalSharedTailPrice J sheetFees * amplitude ^ (par.β + par.η) ≤ 1 / 2 ∧
              (31 ≤ flight → ∀ x : ℝ, x = blockExponent 0 ∨ x = blockExponent 0 + 2 * par.β →
                8 * amplitude ^ (x / 2 - par.β) ≤ (1 + flight) * amplitude ^ (blockExponent 0 / 2 - par.β - par.η) / 4)) ∧
        ∃ minimum ≥ (1 : ℝ), ∀ held ≥ minimum,
          ∃ axisPrice > (0 : ℝ), ∃ initialPrice ≥ (2 : ℝ), ∃ upper : ℝ, ∃ lower > 0, ∃ stages > 0, ∃ column > 0, ∃ fund > 0, ∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps, ∃ bill ≥ (0 : ℝ),
          ∀ ratioCap > (0 : ℝ), ∀ amplitudeCap > (0 : ℝ), ∃ τ ∈ Ioc (0 : ℝ) 1, τ ≤ ratioCap ∧
          ∃ t : Fin (bCount + 1) → ℝ, (∀ i, t i ∈ Ioc (0 : ℝ) 1) ∧ ∃ maxA > (0 : ℝ), maxA ≤ amplitudeCap ∧
          ∃ fee > 0, ∀ A ∈ Ioo (0 : ℝ) maxA, ∃ η ∈ Ioc (0 : ℝ) (1 / 4), ∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh := hh) (seed := seed) (spray := spray) (q := q)
              (rawSmooth := rawSmooth) (core := core) (copies := copies) (blocks := chosen) (analytic := initial)
              (hα := hp) (guard := room) (hg := positive) (U := collar) (names := names) (rooms := rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  intro fullOrder
  obtain ⟨L, α, radius, hL, hα, hr, one, buy⟩ := elect_full_quartic_polar_history_at_first_entries
    (hh := hh) (seed := seed) (spray := spray) (q := q) (rawSmooth := rawSmooth) (core := core)
    (copies := copies) (atlas := atlas) (names := names) shapeOrder unitCutoff refSmooth refImm regular
    ranged hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨L, α, radius, hL, hα, hr, one, ?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen, ordinary, source, grade, collar, rooms, charge, chargePos, purchase⟩ :=
    buy room positive within comparison velocity
  refine ⟨chosen, ordinary, source, grade, collar, rooms, charge, chargePos, ?_⟩
  intro J bill valueCost firstCost K limit motion flight billNN valueNN firstNN KNN limitPos motionPos flightPos
  obtain ⟨r₁, hr₁, r₂, hr₂, f₁, hf₁, f₂, hf₂, Λ, hΛ, geometricEntry, hgeo, geoOne, relative, geometryPaid, fieldsPaid⟩ :=
    rooms.initial_affine_flight_purchase (g := g) (j₀ := tensor₀) (qFrame := qFrame)
      (chosen.block 0).grade J L α bill room 1 valueCost firstCost K limit motion (1 + flight)
      hα billNN positive.le zero_le_one valueNN firstNN KNN limitPos motionPos (by linarith only [flightPos])
  refine ⟨r₁, hr₁, r₂, hr₂, f₁, hf₁, f₂, hf₂, Λ, hΛ, geometricEntry, hgeo, geoOne, (fun _ _ => relative), geometryPaid, fieldsPaid, ?_⟩
  intro par geometry count tensorPrice mass joint rate value bound γ slow scalar ratePos marginPos sheetFees pdeEntry
  have band := physicalSharedDensityEntry_spec par flight atlas.radius sheetFees J flightPos.le atlas.radius_pos
  obtain ⟨mc, mcPos, mcGeo, mcBand, metric, respond⟩ := purchase geometricEntry pdeEntry hgeo band.1
  refine ⟨mc, mcPos, mcGeo, mcBand, metric, ?_⟩
  intro request req initial hp G h₀
  obtain ⟨⟨hpos, requested, geometric, density, forBudget⟩, history⟩ := respond request req
  refine ⟨⟨hpos, requested, geometric, density, ?_⟩, history⟩
  intro budget sameZero
  obtain ⟨fixed, atState⟩ := forBudget budget sameZero
  refine ⟨fixed, ?_⟩
  intro amplitude pos small
  have used := atState amplitude small
  have charged := band.2 amplitude pos used.2
  refine ⟨used.1, used.2, charged.1, charged.2, ?_⟩
  intro wide x which
  have oneAmp : amplitude ≤ 1 := used.1.trans geoOne
  have coarse : blockExponent 0 ≤ x := by
    rcases which with hx | hx
    · exact hx.ge
    · rw [hx]
      linarith only [par.beta_pos]
  have power := Real.rpow_le_rpow_of_exponent_ge pos oneAmp
    (show blockExponent 0 / 2 - par.β - par.η ≤ x / 2 - par.β by linarith only [coarse, par.eta_pos])
  calc
    8 * amplitude ^ (x / 2 - par.β) ≤ 8 * amplitude ^ (blockExponent 0 / 2 - par.β - par.η) :=
      mul_le_mul_of_nonneg_left power (by norm_num)
    _ ≤ _ := by
      apply (le_div_iff₀ (by norm_num : 0 < (4 : ℝ))).mpr
      calc
        8 * amplitude ^ (blockExponent 0 / 2 - par.β - par.η) * 4 =
            32 * amplitude ^ (blockExponent 0 / 2 - par.β - par.η) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [wide] : (32 : ℝ) ≤ 1 + flight)
          (Real.rpow_nonneg pos.le _)

end FirstPhysicalPurchases

section InitialQuarticHistory

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀ : Vg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
  {basis₀ : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {met : Vg ≃L[ℝ] StrongDual ℝ Vg}
  {eb : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : «ι» → M} {r : ℝ}
  {laws : (i : «ι») → nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
    B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i) →
    ∀ k, Measure (NativeMarkSource 96 k)}
  {bodies : (i : «ι») → nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
    B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i) →
    ∀ k, Set (NativeMarkSource 96 k)}

include hh rawSmooth in
/-- On the selected collar, buy the prescribed extra Taylor orders from the
same scalar law. The additional amplitude ceiling can depend on the full
quote and collar. Both ceilings are enforced before the first history. -/
theorem OriginalMaterialQuoteSamplingAt.initial_quartic_history_at_order
    {sampleAll quadratic : Bool} {tol : ℝ} (sample : OriginalMaterialQuoteSamplingAt (sampleAll := sampleAll)
      (j₀ := j₀) (basis₀ := basis₀) (chart := chart) (met := met) (eb := eb) (laws := laws)
      (bodies := bodies) (names := names) (atlas := atlas) (g := g) (spray := spray) (q := q)
      (fields := fields) r tol quadratic) (tolPos : 0 < tol)
    (charts : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i))
    (compact : ∀ i l k, IsCompact (bodies i l k))
    (unitCutoff : ∀ i y, |atlas.cutoff i y| ≤ 1)
    (refSmooth : ContMDiff IM 𝓘(ℝ, Amb) ∞ f) (refImm : ∀ x, Injective (mfderiv IM 𝓘(ℝ, Amb) f x))
    (regular : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (χ i)) (ranged : ∀ i, range (χ i) ⊆ Icc 0 1)
    (hsf : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (sf i)) (hds : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (ds i))
    (hd : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (d i)) (outer : ∀ i, tsupport (d i) ⊆ interior {x | ds i x = 1})
    (layer : ∀ j, tsupport (d j) ⊆ interior {x | χ j x = 1} ∧ tsupport (χ j) ⊆ interior {x | ds j x = 1})
    (firsts : WholePaymentFirsts.{_, 0, 0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100 ≤ n) (hz : z.normalized (fundedTorusAxis n) ∈ separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ book : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
        (q := q) (fields := fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ A : book.Anchors δ₁ hδ small,
      tol ≤ δ₁ / 8 ∧ A.sampledBookPrices quadratic ∧ ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
      (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
      ∃ cap₂ > (0 : ℝ), cap₂ ≤ 1 ∧ OriginalTwoColumnSmoothing (q := qFrame) g atlas j₀ tol cap₂ ∧
      ∀ shapeOrder : ℕ, let fullOrder := max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0) + 1)
      ∃ L α radius : ℝ, 0 < L ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧ radius ≤ cap₂ ∧
      ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r, CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r + 1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G := max (fullOrder + 1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r, firstMeasuredFeedbackOrder chosen G r =
        quarticFeedbackOrder (chosen.block (r + 1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f), ∃ charge > (0 : ℝ),
      ∀ extra : ℕ, ∃ quote : A.WeakMaterialQuote tol physical γ scalar ((chosen.block 1).grade + extra),
      quote.AngularStageLaw (anchors := A) sampleAll ∧
      let J := quarticFeedbackBase ((chosen.block 1).grade + extra) (nativeGridFeedbackDepth n 0) (0 : Fin 2).castSucc + 3
      let sheetFees := quote.solvedSourceFees geometry
      ∀ (par : PhysicalFeedbackParameters n 0) (bill : ℝ), 0 ≤ bill →
      ∀ ceiling : ℝ, 0 < ceiling →
      let pdeEntry := min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) ceiling
      ∃ Λ ≥ 0, ∃ geometricEntry > 0, geometricEntry ≤ 1 ∧
        (∀ h w : ℝ, 0 < h → h ≤ geometricEntry → 0 < w → w ≤ 1 → 2 * (w * h ^ (blockExponent 0 / 2048)) ≤ atlas.radius) ∧
        (∀ H : ℝ, 0 ≤ H → ∃ maxμ > 0, rooms.FirstSpatialBand (g := g) (j₀ := j₀) (qFrame := qFrame)
          (chosen.block 0).grade J L α bill room 1 (tol + quote.Kfast) (tol + quote.Kfast)
          quote.K r quote.η (1 + 32) Λ geometricEntry H maxμ) ∧
      ∃ mc : ℝ, ∃ mcPos : 0 < mc, mc ≤ geometricEntry ∧ mc ≤ pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request : ℕ → ℝ, ∀ req : ∀ j, 0 < request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (fullOrder + 1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0 < h₀ ∧ h₀ ≤ request 0 ∧ h₀ ≤ geometricEntry ∧ h₀ ≤ pdeEntry ∧
          ∀ budget : ℕ → ℝ, budget 0 = initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive = h₀ ∧
            ∀ amplitude : ℝ, 0 < amplitude → amplitude ≤ installedQuarticAmplitude atlas chosen budget room positive →
              amplitude ≤ geometricEntry ∧ amplitude ≤ pdeEntry ∧
              128 * physicalSharedTailPrice J sheetFees * amplitude ^ (par.β + par.η) ≤ 1 / 2) ∧
        ∃ minimum ≥ (1 : ℝ), ∀ held ≥ minimum,
          ∃ axisPrice > (0 : ℝ), ∃ initialPrice ≥ (2 : ℝ), ∃ upper : ℝ, ∃ lower > 0, ∃ stages > 0, ∃ column > 0, ∃ fund > 0, ∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps, ∃ bill ≥ (0 : ℝ),
          ∀ ratioCap > (0 : ℝ), ∀ amplitudeCap > (0 : ℝ), ∃ τ ∈ Ioc (0 : ℝ) 1, τ ≤ ratioCap ∧
          ∃ t : Fin (bCount + 1) → ℝ, (∀ i, t i ∈ Ioc (0 : ℝ) 1) ∧ ∃ maxA > (0 : ℝ), maxA ≤ amplitudeCap ∧
          ∃ fee > 0, ∀ A ∈ Ioo (0 : ℝ) maxA, ∃ η ∈ Ioc (0 : ℝ) (1 / 4), ∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh := hh) (seed := seed) (spray := spray) (q := q)
              (rawSmooth := rawSmooth) (core := core) (copies := copies) (blocks := chosen) (analytic := initial)
              (hα := hp) (guard := room) (hg := positive) (U := collar) (names := names) (rooms := rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  obtain ⟨_, _, _, book, δ₁, hδ, small, A, fit, cash, physical, hp, γ, hγ, scalar, scalarPos, quotes⟩ := sample
  obtain ⟨geometry, cover⟩ := exists_original_mixed_price_geometry (atlas := atlas) chart charts
  obtain ⟨cap₂, capPos, capOne, smoothing⟩ := exists_original_two_column_smoothing (q := qFrame) g atlas j₀ tol tolPos
  refine ⟨book, δ₁, hδ, small, A, fit, cash, physical, hp, γ, hγ, scalar, scalarPos, geometry, cover, cap₂, capPos, capOne, smoothing, ?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L, α, radius, Lpos, αpos, rpos, rle, install⟩ := elect_full_quartic_polar_history_at_first_entries
    (hh := hh) (seed := seed) (spray := spray) (q := q) (rawSmooth := rawSmooth) (core := core)
    (copies := copies) (atlas := atlas) (names := names) shapeOrder unitCutoff refSmooth refImm regular
    ranged hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨L, α, min radius cap₂, Lpos, αpos, lt_min rpos capPos, (min_le_left _ _).trans rle, min_le_right _ _, ?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen, observed, source, grade, collar, rooms, charge, chargePos, purchase⟩ :=
    install room positive (within.trans (min_le_left _ _)) comparison velocity
  refine ⟨chosen, observed, source, grade, collar, rooms, charge, chargePos, ?_⟩
  intro extra
  obtain ⟨quote, same⟩ := quotes ((chosen.block 1).grade + extra)
  refine ⟨quote, same, ?_⟩
  intro J sheetFees par bill billNN ceiling ceilingPos pdeEntry
  obtain ⟨Λ, hΛ, entry, entryPos, entryOne, bufferAt, fieldsAt⟩ := quote.initial_entries (U := collar) (rooms := rooms) (anchors := A)
    (chosen.block 0).grade L α bill room 32 αpos billNN positive.le tolPos (by norm_num)
  have density := physicalSharedDensityEntry_spec par 32 atlas.radius sheetFees J (by norm_num) atlas.radius_pos
  obtain ⟨mc, mcPos, mcRoom, mcDensity, metric, respond⟩ := purchase entry pdeEntry entryPos (lt_min density.1 ceilingPos)
  refine ⟨Λ, hΛ, entry, entryPos, entryOne, bufferAt, fieldsAt, mc, mcPos, mcRoom, mcDensity, metric, ?_⟩
  intro request req initial hp₀ G h₀
  obtain ⟨⟨firstPos, requested, geometryPaid, sourcePaid, budgets⟩, history⟩ := respond request req
  refine ⟨⟨firstPos, requested, geometryPaid, sourcePaid, ?_⟩, history⟩
  intro budget sameZero
  obtain ⟨fixed, state⟩ := budgets budget sameZero
  refine ⟨fixed, ?_⟩
  intro amplitude ampPos reached
  have paid := state amplitude reached
  exact ⟨paid.1, paid.2, (density.2 amplitude ampPos (paid.2.trans (min_le_left _ _))).2⟩

include hh rawSmooth in
/-- On the selected collar, buy the prescribed extra Taylor orders from the
same scalar law. The additional amplitude ceiling can depend on the full
quote and collar. Both ceilings are enforced before the first history. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history_at_order
    {tol : ℝ} (sample : OriginalAllStageQuotedGaussianSamplingAt
      (j₀ := j₀) (basis₀ := basis₀) (chart := chart) (met := met) (eb := eb) (laws := laws)
      (bodies := bodies) (names := names) (atlas := atlas) (g := g) (spray := spray) (q := q)
      (fields := fields) r tol) (tolPos : 0 < tol)
    (charts : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i))
    (compact : ∀ i l k, IsCompact (bodies i l k))
    (unitCutoff : ∀ i y, |atlas.cutoff i y| ≤ 1)
    (refSmooth : ContMDiff IM 𝓘(ℝ, Amb) ∞ f) (refImm : ∀ x, Injective (mfderiv IM 𝓘(ℝ, Amb) f x))
    (regular : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (χ i)) (ranged : ∀ i, range (χ i) ⊆ Icc 0 1)
    (hsf : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (sf i)) (hds : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (ds i))
    (hd : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (d i)) (outer : ∀ i, tsupport (d i) ⊆ interior {x | ds i x = 1})
    (layer : ∀ j, tsupport (d j) ⊆ interior {x | χ j x = 1} ∧ tsupport (χ j) ⊆ interior {x | ds j x = 1})
    (firsts : WholePaymentFirsts.{_, 0, 0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100 ≤ n) (hz : z.normalized (fundedTorusAxis n) ∈ separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ book : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
        (q := q) (fields := fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ A : book.Anchors δ₁ hδ small,
      tol ≤ δ₁ / 8 ∧ A.PrepaidGaussianBounds 3 ∧ ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
      (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
      ∃ cap₂ > (0 : ℝ), cap₂ ≤ 1 ∧ OriginalTwoColumnSmoothing (q := qFrame) g atlas j₀ tol cap₂ ∧
      ∀ shapeOrder : ℕ, let fullOrder := max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0) + 1)
      ∃ L α radius : ℝ, 0 < L ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧ radius ≤ cap₂ ∧
      ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r, CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r + 1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G := max (fullOrder + 1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r, firstMeasuredFeedbackOrder chosen G r =
        quarticFeedbackOrder (chosen.block (r + 1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f), ∃ charge > (0 : ℝ),
      ∀ extra : ℕ, ∃ quote : A.WeakMaterialQuote tol physical γ scalar ((chosen.block 1).grade + extra),
      A.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖ * quote.K₀) 1) + 1) (γ / 2) scalar ∧
      let J := quarticFeedbackBase ((chosen.block 1).grade + extra) (nativeGridFeedbackDepth n 0) (0 : Fin 2).castSucc + 3
      let sheetFees := quote.solvedSourceFees geometry
      ∀ (par : PhysicalFeedbackParameters n 0) (bill : ℝ), 0 ≤ bill →
      ∀ ceiling : ℝ, 0 < ceiling →
      let pdeEntry := min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) ceiling
      ∃ Λ ≥ 0, ∃ geometricEntry > 0, geometricEntry ≤ 1 ∧
        (∀ h w : ℝ, 0 < h → h ≤ geometricEntry → 0 < w → w ≤ 1 → 2 * (w * h ^ (blockExponent 0 / 2048)) ≤ atlas.radius) ∧
        (∀ H : ℝ, 0 ≤ H → ∃ maxμ > 0, rooms.FirstSpatialBand (g := g) (j₀ := j₀) (qFrame := qFrame)
          (chosen.block 0).grade J L α bill room 1 (tol + quote.Kfast) (tol + quote.Kfast)
          quote.K r quote.η (1 + 32) Λ geometricEntry H maxμ) ∧
      ∃ mc : ℝ, ∃ mcPos : 0 < mc, mc ≤ geometricEntry ∧ mc ≤ pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request : ℕ → ℝ, ∀ req : ∀ j, 0 < request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (fullOrder + 1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0 < h₀ ∧ h₀ ≤ request 0 ∧ h₀ ≤ geometricEntry ∧ h₀ ≤ pdeEntry ∧
          ∀ budget : ℕ → ℝ, budget 0 = initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive = h₀ ∧
            ∀ amplitude : ℝ, 0 < amplitude → amplitude ≤ installedQuarticAmplitude atlas chosen budget room positive →
              amplitude ≤ geometricEntry ∧ amplitude ≤ pdeEntry ∧
              128 * physicalSharedTailPrice J sheetFees * amplitude ^ (par.β + par.η) ≤ 1 / 2) ∧
        ∃ minimum ≥ (1 : ℝ), ∀ held ≥ minimum,
          ∃ axisPrice > (0 : ℝ), ∃ initialPrice ≥ (2 : ℝ), ∃ upper : ℝ, ∃ lower > 0, ∃ stages > 0, ∃ column > 0, ∃ fund > 0, ∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps, ∃ bill ≥ (0 : ℝ),
          ∀ ratioCap > (0 : ℝ), ∀ amplitudeCap > (0 : ℝ), ∃ τ ∈ Ioc (0 : ℝ) 1, τ ≤ ratioCap ∧
          ∃ t : Fin (bCount + 1) → ℝ, (∀ i, t i ∈ Ioc (0 : ℝ) 1) ∧ ∃ maxA > (0 : ℝ), maxA ≤ amplitudeCap ∧
          ∃ fee > 0, ∀ A ∈ Ioo (0 : ℝ) maxA, ∃ η ∈ Ioc (0 : ℝ) (1 / 4), ∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh := hh) (seed := seed) (spray := spray) (q := q)
              (rawSmooth := rawSmooth) (core := core) (copies := copies) (blocks := chosen) (analytic := initial)
              (hα := hp) (guard := room) (hg := positive) (U := collar) (names := names) (rooms := rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  exact OriginalMaterialQuoteSamplingAt.initial_quartic_history_at_order (hh := hh) (rawSmooth := rawSmooth)
    (seed := seed) (core := core) (copies := copies) sample.quote_sampling tolPos charts compact unitCutoff
    refSmooth refImm regular ranged hsf hds hd outer layer firsts hn hz solved prices

include hh rawSmooth in
/-- Apply the scalar law of the marked source to the chosen first quote and every subsequent correction block. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history
    {tol : ℝ} (sample : OriginalAllStageQuotedGaussianSamplingAt
      (j₀ := j₀) (basis₀ := basis₀) (chart := chart) (met := met) (eb := eb) (laws := laws)
      (bodies := bodies) (names := names) (atlas := atlas) (g := g) (spray := spray) (q := q)
      (fields := fields) r tol) (tolPos : 0 < tol)
    (charts : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i))
    (compact : ∀ i l k, IsCompact (bodies i l k))
    (unitCutoff : ∀ i y, |atlas.cutoff i y| ≤ 1)
    (refSmooth : ContMDiff IM 𝓘(ℝ, Amb) ∞ f) (refImm : ∀ x, Injective (mfderiv IM 𝓘(ℝ, Amb) f x))
    (regular : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (χ i)) (ranged : ∀ i, range (χ i) ⊆ Icc 0 1)
    (hsf : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (sf i)) (hds : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (ds i))
    (hd : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (d i)) (outer : ∀ i, tsupport (d i) ⊆ interior {x | ds i x = 1})
    (layer : ∀ j, tsupport (d j) ⊆ interior {x | χ j x = 1} ∧ tsupport (χ j) ⊆ interior {x | ds j x = 1})
    (firsts : WholePaymentFirsts.{_, 0, 0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100 ≤ n) (hz : z.normalized (fundedTorusAxis n) ∈ separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ book : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
        (q := q) (fields := fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ A : book.Anchors δ₁ hδ small,
      tol ≤ δ₁ / 8 ∧ A.PrepaidGaussianBounds 3 ∧ ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
      (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
      ∃ cap₂ > (0 : ℝ), cap₂ ≤ 1 ∧ OriginalTwoColumnSmoothing (q := qFrame) g atlas j₀ tol cap₂ ∧
      ∀ shapeOrder : ℕ, let fullOrder := max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0) + 1)
      ∃ L α radius : ℝ, 0 < L ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧ radius ≤ cap₂ ∧
      ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r, CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r + 1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G := max (fullOrder + 1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r, firstMeasuredFeedbackOrder chosen G r =
        quarticFeedbackOrder (chosen.block (r + 1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f), ∃ charge > (0 : ℝ),
      ∃ quote : A.WeakMaterialQuote tol physical γ scalar (chosen.block 1).grade,
      A.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖ * quote.K₀) 1) + 1) (γ / 2) scalar ∧
      let J := quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0 : Fin 2).castSucc + 3
      let sheetFees := quote.solvedSourceFees geometry
      ∀ (par : PhysicalFeedbackParameters n 0) (bill : ℝ), 0 ≤ bill →
      let pdeEntry := physicalSharedDensityEntry par 32 atlas.radius sheetFees J
      ∃ Λ ≥ 0, ∃ geometricEntry > 0, geometricEntry ≤ 1 ∧
        (∀ h w : ℝ, 0 < h → h ≤ geometricEntry → 0 < w → w ≤ 1 → 2 * (w * h ^ (blockExponent 0 / 2048)) ≤ atlas.radius) ∧
        (∀ H : ℝ, 0 ≤ H → ∃ maxμ > 0, rooms.FirstSpatialBand (g := g) (j₀ := j₀) (qFrame := qFrame)
          (chosen.block 0).grade J L α bill room 1 (tol + quote.Kfast) (tol + quote.Kfast)
          quote.K r quote.η (1 + 32) Λ geometricEntry H maxμ) ∧
      ∃ mc : ℝ, ∃ mcPos : 0 < mc, mc ≤ geometricEntry ∧ mc ≤ pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request : ℕ → ℝ, ∀ req : ∀ j, 0 < request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (fullOrder + 1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0 < h₀ ∧ h₀ ≤ request 0 ∧ h₀ ≤ geometricEntry ∧ h₀ ≤ pdeEntry ∧
          ∀ budget : ℕ → ℝ, budget 0 = initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive = h₀ ∧
            ∀ amplitude : ℝ, 0 < amplitude → amplitude ≤ installedQuarticAmplitude atlas chosen budget room positive →
              amplitude ≤ geometricEntry ∧ amplitude ≤ pdeEntry ∧
              128 * physicalSharedTailPrice J sheetFees * amplitude ^ (par.β + par.η) ≤ 1 / 2) ∧
        ∃ minimum ≥ (1 : ℝ), ∀ held ≥ minimum,
          ∃ axisPrice > (0 : ℝ), ∃ initialPrice ≥ (2 : ℝ), ∃ upper : ℝ, ∃ lower > 0, ∃ stages > 0, ∃ column > 0, ∃ fund > 0, ∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps, ∃ bill ≥ (0 : ℝ),
          ∀ ratioCap > (0 : ℝ), ∀ amplitudeCap > (0 : ℝ), ∃ τ ∈ Ioc (0 : ℝ) 1, τ ≤ ratioCap ∧
          ∃ t : Fin (bCount + 1) → ℝ, (∀ i, t i ∈ Ioc (0 : ℝ) 1) ∧ ∃ maxA > (0 : ℝ), maxA ≤ amplitudeCap ∧
          ∃ fee > 0, ∀ A ∈ Ioo (0 : ℝ) maxA, ∃ η ∈ Ioc (0 : ℝ) (1 / 4), ∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh := hh) (seed := seed) (spray := spray) (q := q)
              (rawSmooth := rawSmooth) (core := core) (copies := copies) (blocks := chosen) (analytic := initial)
              (hα := hp) (guard := room) (hg := positive) (U := collar) (names := names) (rooms := rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  obtain ⟨book, δ₁, hδ, small, A, fit, cash, physical, hp, γ, hγ, scalar, scalarPos, geometry, cover,
    cap₂, capPos, capOne, smoothing, program⟩ :=
    OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history_at_order
      (hh := hh) (rawSmooth := rawSmooth) (seed := seed) (core := core) (copies := copies)
      sample tolPos charts compact unitCutoff refSmooth refImm regular ranged hsf hds hd outer layer
      firsts hn hz solved prices
  refine ⟨book, δ₁, hδ, small, A, fit, cash, physical, hp, γ, hγ, scalar, scalarPos, geometry, cover,
    cap₂, capPos, capOne, smoothing, ?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L, α, radius, hL, hα, hr, hrOne, hrSmooth, install⟩ := program shapeOrder
  refine ⟨L, α, radius, hL, hα, hr, hrOne, hrSmooth, ?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen, ordinary, source, grade, collar, rooms, charge, hcharge, pick⟩ :=
    install room positive within comparison velocity
  obtain ⟨quote, allStages, enter⟩ := pick 0
  refine ⟨chosen, ordinary, source, grade, collar, rooms, charge, hcharge, quote, allStages, ?_⟩
  intro J sheetFees par bill billNN pdeEntry
  have pos : 0 < pdeEntry := (physicalSharedDensityEntry_spec par 32 atlas.radius sheetFees J
    (by norm_num) atlas.radius_pos).1
  have hmin : min (physicalSharedDensityEntry par 32 atlas.radius (quote.solvedSourceFees geometry)
      (quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0 : Fin 2).castSucc + 3)) pdeEntry = pdeEntry :=
    min_self pdeEntry
  simpa only [add_zero, hmin] using enter par bill billNN pdeEntry pos

include hh rawSmooth in
/-- Purchase a quartic history from the original weak sampling book.
The scalar and physical coordinate margin precede every held strength.
The selected block of index one specifies the return order, and the
installed block of index zero specifies the actual smoothing kernel. -/
theorem OriginalWeakGaussianSamplingAt.initial_quartic_history
    {tol : ℝ} (sample : OriginalWeakGaussianSamplingAt
      (j₀ := j₀) (basis₀ := basis₀) (chart := chart) (met := met) (eb := eb) (laws := laws)
      (bodies := bodies) (names := names) (atlas := atlas) (g := g) (spray := spray) (q := q)
      (fields := fields) r tol) (tolPos : 0 < tol)
    (charts : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i))
    (compact : ∀ i l k, IsCompact (bodies i l k))
    (unitCutoff : ∀ i y, |atlas.cutoff i y| ≤ 1)
    (refSmooth : ContMDiff IM 𝓘(ℝ, Amb) ∞ f) (refImm : ∀ x, Injective (mfderiv IM 𝓘(ℝ, Amb) f x))
    (regular : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (χ i)) (ranged : ∀ i, range (χ i) ⊆ Icc 0 1)
    (hsf : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (sf i)) (hds : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (ds i))
    (hd : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (d i)) (outer : ∀ i, tsupport (d i) ⊆ interior {x | ds i x = 1})
    (layer : ∀ j, tsupport (d j) ⊆ interior {x | χ j x = 1} ∧ tsupport (χ j) ⊆ interior {x | ds j x = 1})
    (firsts : WholePaymentFirsts.{_, 0, 0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100 ≤ n) (hz : z.normalized (fundedTorusAxis n) ∈ separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ book : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
        (q := q) (fields := fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ A : book.Anchors δ₁ hδ small,
      ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
      (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
      ∀ shapeOrder : ℕ, let fullOrder := max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0) + 1)
      ∃ L α radius : ℝ, 0 < L ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧
      ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r, CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r + 1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G := max (fullOrder + 1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r, firstMeasuredFeedbackOrder chosen G r =
        quarticFeedbackOrder (chosen.block (r + 1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f), ∃ charge > (0 : ℝ),
      ∃ quote : A.WeakMaterialQuote tol physical γ scalar (chosen.block 1).grade,
      let J := quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0 : Fin 2).castSucc + 3
      let sheetFees := quote.solvedSourceFees geometry
      ∀ (par : PhysicalFeedbackParameters n 0) (bill : ℝ), 0 ≤ bill →
      let pdeEntry := physicalSharedDensityEntry par 32 atlas.radius sheetFees J
      ∃ Λ ≥ 0, ∃ geometricEntry > 0, geometricEntry ≤ 1 ∧
        (∀ h w : ℝ, 0 < h → h ≤ geometricEntry → 0 < w → w ≤ 1 → 2 * (w * h ^ (blockExponent 0 / 2048)) ≤ atlas.radius) ∧
        (∀ H : ℝ, 0 ≤ H → ∃ maxμ > 0, rooms.FirstSpatialBand (g := g) (j₀ := j₀) (qFrame := qFrame)
          (chosen.block 0).grade J L α bill room 1 (tol + quote.Kfast) (tol + quote.Kfast)
          quote.K r quote.η (1 + 32) Λ geometricEntry H maxμ) ∧
      ∃ mc : ℝ, ∃ mcPos : 0 < mc, mc ≤ geometricEntry ∧ mc ≤ pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request : ℕ → ℝ, ∀ req : ∀ j, 0 < request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (fullOrder + 1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0 < h₀ ∧ h₀ ≤ request 0 ∧ h₀ ≤ geometricEntry ∧ h₀ ≤ pdeEntry ∧
          ∀ budget : ℕ → ℝ, budget 0 = initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive = h₀ ∧
            ∀ amplitude : ℝ, 0 < amplitude → amplitude ≤ installedQuarticAmplitude atlas chosen budget room positive →
              amplitude ≤ geometricEntry ∧ amplitude ≤ pdeEntry ∧
              128 * physicalSharedTailPrice J sheetFees * amplitude ^ (par.β + par.η) ≤ 1 / 2) ∧
        ∃ minimum ≥ (1 : ℝ), ∀ held ≥ minimum,
          ∃ axisPrice > (0 : ℝ), ∃ initialPrice ≥ (2 : ℝ), ∃ upper : ℝ, ∃ lower > 0, ∃ stages > 0, ∃ column > 0, ∃ fund > 0, ∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps, ∃ bill ≥ (0 : ℝ),
          ∀ ratioCap > (0 : ℝ), ∀ amplitudeCap > (0 : ℝ), ∃ τ ∈ Ioc (0 : ℝ) 1, τ ≤ ratioCap ∧
          ∃ t : Fin (bCount + 1) → ℝ, (∀ i, t i ∈ Ioc (0 : ℝ) 1) ∧ ∃ maxA > (0 : ℝ), maxA ≤ amplitudeCap ∧
          ∃ fee > 0, ∀ A ∈ Ioo (0 : ℝ) maxA, ∃ η ∈ Ioc (0 : ℝ) (1 / 4), ∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh := hh) (seed := seed) (spray := spray) (q := q)
              (rawSmooth := rawSmooth) (core := core) (copies := copies) (blocks := chosen) (analytic := initial)
              (hα := hp) (guard := room) (hg := positive) (U := collar) (names := names) (rooms := rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  have ready := OriginalWeakGaussianSamplingAt.with_all_stage_material_quotes
    (rawSmooth := rawSmooth) tolPos charts fields.1 hd hsf hds solved.2.1 compact sample
  obtain ⟨book, δ₁, hδ, small, A, _, _, physical, hp, γ, hγ, scalar, scalarPos, geometry, cover, _, _, _, _, program⟩ :=
    OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history (hh := hh) (rawSmooth := rawSmooth)
      (seed := seed) (core := core) (copies := copies) ready tolPos charts compact unitCutoff refSmooth refImm regular ranged hsf hds hd outer layer firsts hn hz solved prices
  refine ⟨book, δ₁, hδ, small, A, physical, hp, γ, hγ, scalar, scalarPos, geometry, cover, ?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L, α, radius, hL, hα, hr, smallR, _, respond⟩ := program shapeOrder
  refine ⟨L, α, radius, hL, hα, hr, smallR, ?_⟩
  intro room positive fits comparison velocity
  obtain ⟨chosen, observed, source, grade, collar, rooms, charge, pos, quote, _, history⟩ :=
    respond room positive fits comparison velocity
  exact ⟨chosen, observed, source, grade, collar, rooms, charge, pos, quote, history⟩

end InitialQuarticHistory

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
