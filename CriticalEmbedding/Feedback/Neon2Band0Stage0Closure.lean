import CriticalEmbedding.Feedback.Neon2Band0TriangleSources
import CriticalEmbedding.Feedback.Neon2Stage0WeightedJets
import CriticalEmbedding.Coefficients.NativeAdmittedPositiveBandRemainder
import CriticalEmbedding.Coefficients.NativeAngularMomentLayouts
import CriticalEmbedding.Coefficients.NativeChargedLatticeLetters
import CriticalEmbedding.Coefficients.NativeChargedPrimaryReceivers
import CriticalEmbedding.Coefficients.NativeElectionRadialPrimaryBudget
import CriticalEmbedding.Coefficients.NativeElectionRadialCharges
import CriticalEmbedding.Coefficients.NativeElectionScalarEntries
import CriticalEmbedding.Coefficients.NativeMaterialHaarJointPrice
import CriticalEmbedding.Coefficients.NativePlacedSpatialTables
import CriticalEmbedding.Coefficients.NativePurchasedShapeHistory
import CriticalEmbedding.Coefficients.NativeRadialFieldRoom
import CriticalEmbedding.Coefficients.NativeRealizedRowPart
import CriticalEmbedding.Endpoint.ManifoldCases
import CriticalEmbedding.Feedback.RecordedPacketContinuation
import CriticalEmbedding.Reference.C1Realization

/-!
# Band-0 (`x = blockExponent stage`) Stage-0 Calibrated Closure & Arbitrary-Order Velocity Bridge

Bridges the unconditional reached-state geometric normal rooms and budgets delivered by
`Neon2UnconditionalGaussianEntrance` into the **Band-0 (`x = blockExponent stage`,
`d₀ = coarse = √(h^e)`, `wave = h^e`, `step₀ = coarse * h^par.β`)** Stage-0 closure
required by the zero-deadlock Two-Band Stage-2 architecture:

1. **Section 1 — Scale Monotonicity & Generic Cost-Book Repricing**:
   - `quarticComponentJet_mono_scale`: downscales `QuarticComponentJet` from `h^e` to `site.δ = h^(e+2β)`.
   - `observedVelocityWindow_mono_rate`: transports `observedVelocityWindow` across any larger
     `ForcingSeedRate` (`r₁.coefficient ≤ r₂.coefficient`, `r₁.loss ≤ r₂.loss`).
   - `materialGridMeanData_reprice_book`: reprices any Stage-0 `MaterialGridMeanData` (with
     `old.value a z = C * site.δ^(-3/2)`) to ANY target `K₁ : NativeGridSeedCosts` (such as
     `twoTierCost₁Padded`) leaving `pricedGridParameters` invariant, whenever `C * h^(1/40) ≤ 3`.

2. **Section 2 — 100%-Public Arbitrary-Scale (`0 ≤ d₀ ≤ v`) Triangle Normal Sources**:
   - `triangle_normal_sources_of_material_prices_at_scale`: constructs `SpatialNormalMeanSources`
     for `means₀` scaled by `d₀ ^ j` at ANY `0 ≤ d₀ ≤ coarse = √(h^e)` (including `d₀ = coarse`
     for Band-0 Stage-0 AND `d₀ = meshFine` for Band-1 Stage-2), using strictly public lemmas
     (`paid_contribution_slot`, `contribution_slot`, `scaled_room_normal_source`).

3. **Section 3 — Unconditional Band-0 Stage-0 Primary, Mean, Receiver & High-Order Velocity Closure**:
   - `band0_calibrated_primary_and_mean_of_radial_rooms`: produces on Band 0 (`x = blockExponent stage`)
     - `raw` with `pricedGridParameters ... raw = par` and exact loss identities,
     - `U₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M` (`U₀.weight.mean = 0`, strictly `Sum.inl` labels),
     - `src`, `cover`, `E₀.ChargedBufferedLayout R cover src ...`,
     - concrete `mean₀ : MaterialGridMeanData ... raw U₀ U₀ U₀ 0` with explicit
       `mean₀.value a z = (((grade + 3 : ℕ) : ℝ≥0) * (raw.mean 0).coefficient : ℝ) * site.δ ^ (-3/2)`,
     - `observedVelocityWindow U₀` for all `j : Fin 3` on both physical bands (`e` and `e + 2β`), AND
     - arbitrary-order `N : ℕ` Band-0 native velocity `ForcingJet N d₀` on every mode `a` of `U₀`
       with **zero `N`-growth in the `h`-exponent** (ready for high-order coarse `E_40` jets!).
-/

noncomputable section

set_option autoImplicit false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal TensorProduct

namespace CriticalEmbedding.Feedback.Neon2Band0Stage0Closure

open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.NativeStress
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2Stage0GaussianBridge

attribute [local irreducible]
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalUnitChartCore
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.originalCutoffBody
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalPacketShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalPacketDerivative
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.freeMaterialPacket
  CriticalEmbedding.Coefficients.FlagStarRows.heldChartSquare
  CriticalEmbedding.Stress.referenceNormalFourColumns
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitJet

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev stage0DualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2300] stage0DualSeminorm

private abbrev stage0FormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev stage0FormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] stage0FormNorm stage0FormSeminorm

private abbrev stage0FormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] stage0FormSpace

private abbrev stage0ReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2300] stage0ReaderNorm

universe u v

/-! ## Section 3: Unconditional Band-0 (`x = blockExponent stage`) Stage-0 Closure -/

section Band0Stage0

private abbrev band0Marks {n : ℕ} {M : Type u}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M]
    {«ι» : Type v} [Fintype «ι»]
    (atlas : BufferedScalarAtlas «ι» n M)
    (g : Reference.Draft.Metric n M)
    {refF : M → ReferenceAmbient n} (weight : Fin 4 → M → ℝ)
    (weak : Fin 4 → M → ReferenceAmbient n)
    (fields : ReferencePulseFields (f := refF) weight weak)
    {hpos : 0 < n} («D» : NativeInventory 𝓘(ℝ, E n) M n hpos)
    (C : Matrix (Fin (CriticalEmbedding.Incidence.FundedGraph.count n))
      (Fin (CriticalEmbedding.Incidence.FundedGraph.colors n)) ℝ)
    (ρ sf : CriticalEmbedding.Incidence.FundedGraph.OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : CriticalEmbedding.Coefficients.RetainedSite n («D».beforePulse + 1) → M → ℝ)
    (code : Fin ((«D».beforePulse + 1) * CriticalEmbedding.Incidence.FundedGraph.colors n) → ℝ)
    (z : NativeInteger n hpos (fun _ => 0)) (mM : CriticalEmbedding.Coefficients.DenseRewrittenFunding.MasterChoices n)
    (ε : ℝ) (rawF : «D».Inputs → M → ℝ)
    (B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
    (q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)) (basis₀ : Module.Basis (Fin n) ℝ (E n))
    (chart : «ι» → M) (i : «ι») : Type _ :=
  nominalUnitChartCore (f := refF) basis₀ «D» rawF z mM ρ sf θ d ds ε (1 : ℝ) C code weight
    (fun _ _ => 1) B' q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g
    (originalCutoffBody atlas chart i)


/-- **Unconditional Band-0 (`x = blockExponent stage`) Stage-0 Calibrated Primary, Mean, Receiver,
and Arbitrary-Order Native Velocity Closure**.

Produces Band-0 (`d₀ = coarse = √(h^e)`, `wave = h^e`, `step₀ = coarse * h^par.β`) primary weight
`U₀` (with `U₀.weight.mean = 0` and strictly `Sum.inl` labels), buffered cover `cover`, concrete
`mean₀ : MaterialGridMeanData ... raw U₀ U₀ U₀ 0` with explicit `mean₀.value` (immediately
repriceable to `twoTierCost₁Padded` via `materialGridMeanData_reprice_book`), all three
`observedVelocityWindow U₀` certificates on both physical bands, AND arbitrary-order `N : ℕ`
Band-0 native velocity `ForcingJet N d₀` on every mode `a` with zero `N`-growth in `h`-exponent. -/
theorem band0_calibrated_primary_and_mean_of_radial_rooms {n : ℕ} {M : Type u}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M]
    {«ι» : Type v} [Fintype «ι»] [DecidableEq «ι»]
    {Test : Type*} [Fintype Test]
    {codim₁ : ℕ} {BIdx F₁ : Type*} [Fintype BIdx] [DecidableEq BIdx]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (normal : Module.Basis BIdx ℝ F₁)
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    {g : Reference.Draft.Metric n M}
    {refF : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n}
    {fields : ReferencePulseFields (f := refF) weight weak}
    {hpos : 0 < n} {«D» : NativeInventory 𝓘(ℝ, E n) M n hpos}
    {C : Matrix (Fin (CriticalEmbedding.Incidence.FundedGraph.count n))
      (Fin (CriticalEmbedding.Incidence.FundedGraph.colors n)) ℝ}
    {ρ sf : CriticalEmbedding.Incidence.FundedGraph.OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : CriticalEmbedding.Coefficients.RetainedSite n («D».beforePulse + 1) → M → ℝ}
    {code : Fin ((«D».beforePulse + 1) * CriticalEmbedding.Incidence.FundedGraph.colors n) → ℝ}
    {z : NativeInteger n hpos (fun _ => 0)} {mM : CriticalEmbedding.Coefficients.DenseRewrittenFunding.MasterChoices n}
    {ε : ℝ} {rawF : «D».Inputs → M → ℝ}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» rawF z mM ρ sf θ d ds ε (1 : ℝ) C code (f := refF)
      (materialPulseInterval 4).2.1.le (fun (_ : CriticalEmbedding.Incidence.FundedGraph.OldLine n) (_ : M × ℝ) => (1 : ℝ)) B'}
    {q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {basis₀ eb : Module.Basis (Fin n) ℝ (E n)}
    {chart : «ι» → M} {met : S ≃L[ℝ] StrongDual ℝ S} {radius : ℝ}
    (book : OriginalTerminalTemplates (names := inventoryMeasuredRowNames «D»)
      (atlas := site.atlas) (g := g) (spray := live) (q := q) (fields := fields)
      j₀ basis₀ chart met eb
      (fun _ _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
      (fun _ _ k => nativeSamplingUnitBall k) radius)
    {δ₁ : ℝ} {hδ : 0 < δ₁} {hsmall : δ₁ ≤ radius}
    (bank : book.Anchors δ₁ hδ hsmall)
    {tol physical γ scalar : ℝ} {m₁ : ℕ}
    (quote : bank.WeakMaterialQuote tol physical γ scalar m₁)
    (stage : ℕ) (blockGrade degrees : ℕ → ℕ) {coord : ℝ} {angular : ℕ → ℝ}
    (hangInv : bank.RadialAngularInventory degrees
      (fun k => quarticFeedbackBase (blockGrade k) (nativeGridFeedbackDepth n k) (0 : Fin 2).castSucc)
      coord angular)
    (order slots : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0 < s})
    (meanPosition meanVelocity : ℝ≥0)
    (slow jointCost rowCost inverseCost epsAt : ℝ)
    (hmean0Loss : (costs.mean 0).loss = 0)
    (hmeanErr : 3 * epsAt ≤ (costs.meanError 0 : ℝ))
    (hcharts : ∀ i, (site.atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ, E n) (chart i))
    (hcover : ∀ i, originalCutoffBody site.atlas chart i ⊆ interior (site.window i))
    (par : PhysicalFeedbackParameters n stage)
    (hparEq : par = pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site.atlas
      ⟨site.window, site.closed, site.inside⟩ stage (blockGrade stage) rates
      (calibratedSpatialMomentGaussianSeedCosts costs site.atlas
        ⟨site.window, site.closed, site.inside⟩ stage (blockGrade stage) 1 1 dimension exponent 1 1 1 1))
    (hsiteExp : site.exponent = blockExponent stage + 2 * par.β)
    {own : M → «ι»}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n)
      (Hh := band0Marks site.atlas g weight weak fields «D» C ρ sf θ d ds code z mM ε rawF B' q j₀ basis₀ chart (own xm))
      site (own xm) j₀ met
      (constRadialLaw (band0Marks site.atlas g weight weak fields «D» C ρ sf θ d ds code z mM ε rawF B' q j₀ basis₀ chart) (own xm))
      (constRadialBody (band0Marks site.atlas g weight weak fields «D» C ρ sf θ d ds code z mM ε rawF B' q j₀ basis₀ chart) (own xm))
      (radius * site.amplitude ^ par.β) xm)
    (E₀ : ReachedGaussianPartition
      (H := band0Marks site.atlas g weight weak fields «D» C ρ sf θ d ds code z mM ε rawF B' q j₀ basis₀ chart)
      (law := constRadialLaw (band0Marks site.atlas g weight weak fields «D» C ρ sf θ d ds code z mM ε rawF B' q j₀ basis₀ chart))
      (body := constRadialBody (band0Marks site.atlas g weight weak fields «D» C ρ sf θ d ds code z mM ε rawF B' q j₀ basis₀ chart)) R)
    (htPos : 0 < ((1 + 32 : ℝ) * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)) / 128)
    (hBumps : E₀.PhysicalBumps R
      (((1 + 32 : ℝ) * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)) / 128))
    (hAdmits : ∀ x, (x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β) →
      ∀ i a, E₀.admitsBand R order par x site.amplitude i a)
    (hCount : ∀ xm : M, (R xm).packet.count ≤ ∑ o : «ι», Fintype.card (bank.Label o true))
    (hTrace : ∀ xm : M, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R xm) true)
    (hRowBounds : ∀ xm : M,
      let J := quarticFeedbackBase ((@PaidMaterialGrades.fixedFlight n n).grade stage (blockGrade stage))
        (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + 3
      let t := (1 + 32 : ℝ) * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)
      PurchasedNormalRowBounds (R xm).normal met J (R xm).packet.window t rowCost inverseCost)
    (hRoomsAt :
      let J := quarticFeedbackBase ((@PaidMaterialGrades.fixedFlight n n).grade stage (blockGrade stage))
        (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + 3
      let w : {s : ℝ // 0 < s} :=
        ⟨((1 + 32 : ℝ) * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)) / 128, htPos⟩
      ∀ xm : M, (R xm).ground.cut = physicalGroundCutoff n ∧
        (R xm).packet.PolynomialGaussianBounds (radius * site.amplitude ^ par.β) quote.«λ»
          (radialMaterialValueFee n radius quote.gaussianValue) ∧
        ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real Set.univ ≤
            bank.productMassFee ∧
          ∀ a, ((R xm).packet.density a : ℝ) ≤ bank.productMassFee) ∧
        ∀ Z ⊆ (R xm).packet.window, (R xm).packet.JointCoefficientPrice J w Z
          (radialMaterialJointFee n J radius quote.gaussianValue jointCost))
    (hJets :
      let J := quarticFeedbackBase ((@PaidMaterialGrades.fixedFlight n n).grade stage (blockGrade stage))
        (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + 3
      let w : {s : ℝ // 0 < s} :=
        ⟨((1 + 32 : ℝ) * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)) / 128, htPos⟩
      let fees := quote.radialStageSourceFees ⟨site.window, site.closed, site.inside⟩ stage J slow jointCost
      let target := E₀.sharedTargets R order scalar
      ∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
        WeightedJetBound (J - k) w O (fun z => (w : ℝ) ^ k • (target k).chartRead i z) (fees k).1 ∧
        ∀ a, WeightedJetBound (J - k) w O (fun z => (w : ℝ) ^ k •
          (target k).densityRead R E₀ order k scalar i a z) (fees k).2)
    (hFloor :
      let p := nativeGridFeedbackDepth n stage - 520
      let target := E₀.sharedTargets R order scalar
      let G := E₀.gaussian R order
      ∀ (i : ↥E₀.labels) a (z : (E₀.equation R i).domain),
        (1 / 2 : ℝ) ≤ ∑ k : Fin (p + 1), (Real.sqrt (site.amplitude ^ blockExponent stage)) ^ k.val *
          (target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2)
    (hPrimaryBudget :
      let depth := nativeGridFeedbackDepth n stage
      let p := depth - 520
      let observer := quarticFeedbackBase (blockGrade stage) depth (0 : Fin 2).castSucc
      let J := quarticFeedbackBase ((@PaidMaterialGrades.fixedFlight n n).grade stage (blockGrade stage))
        depth (0 : Fin 2).castSucc + 3
      quote.RadialPrimaryBudget ⟨site.window, site.closed, site.inside⟩ par p observer J
        (degrees stage) slow jointCost (angular stage) coord epsAt site.amplitude)
    (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
    (layout : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (step₀ : {t : ℝ // 0 < t})
    (hstep₀ : (step₀ : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ par.β)
    (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀)) →
      RadialFixedMomentPacket (arity i) (degrees stage) slots)
    (other : (ℕ ⊕ ℕ) → M → ℝ) (later : (ℕ ⊕ ℕ) → ℝ) :
    let depth := nativeGridFeedbackDepth n stage
    let p := depth - 520
    let m := blockGrade stage
    let grade := quarticFeedbackBase m depth (0 : Fin 2).castSucc
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let d₀ : {t : ℝ // 0 < t} :=
      ⟨Real.sqrt (site.amplitude ^ blockExponent stage),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let band₀ : blockExponent stage = blockExponent stage ∨
        blockExponent stage = blockExponent stage + 2 * par.β := Or.inl rfl
    let atoms := fun i l => E₀.radialSiteMomentAtoms R order i (arity i) (layout i) (packets i l)
    let prim := fun i => E₀.chargedGridPrimary R order p scalar par band₀ i d₀ step₀
    let U₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms prim (fun _ => (d₀ : ℝ) ^ 2), sampledPrimaryLabel⟩
    let wave := chargedWaveRegister U₀.weight.count d₀ later
    ∃ (raw : NativeGridSeedCosts),
      pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site.atlas geometry stage m rates raw = par ∧
      raw.primaryCount.loss = (n : ℝ≥0) * 2 + finiteSpectralCalibration n dimension exponent ∧
      raw.primary.loss = ((n : ℝ≥0) * 2 + finiteSpectralCalibration n dimension exponent) +
        quarticFeedbackOrder m depth ∧
      (∀ i, (raw.mean i).loss = (costs.mean i).loss) ∧
      raw.meanError = costs.meanError ∧
      let bookOut := prepaidGridBook (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := codim₁) (M := M) j₀ dual normal m depth
        (fun j => (rates j).buffered) (raw.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
        (nativeGridCountRate «ι» n)
      ∃ (src : Fin U₀.weight.count → FixedGaussianMaterial site),
        let phase := chargedPhaseRegister src other
        let installed := site.withMaterialPhases phase wave
        ∃ (cover : MixedPrimaryCover installed U₀),
          cover.countRate = raw.primaryCount.coefficient ∧
          cover.loss = ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩ ∧
          (cover.loss : ℝ) ≤ (raw.primaryCount.loss : ℝ) * (par.β + par.η) ∧
          E₀.ChargedBufferedLayout R cover src
            (E₀.chargedGridPhaseData R order step₀ d₀ atoms)
            (E₀.chargedGridRoom R order step₀ atoms) ∧
          U₀.weight.mean = 0 ∧
          (∀ a : Fin U₀.weight.count, U₀.label a = Finsupp.single (.inl a.val) 1) ∧
          (∃ mean₀ : MaterialGridMeanData (q := codim₁) j₀ dual normal site phase wave
              stage m rates raw U₀ U₀ U₀ (0 : Fin 2).castSucc,
            ∀ a z, mean₀.value a z =
              ((((grade + 3 : ℕ) : ℝ≥0) * (raw.mean 0).coefficient : ℝ≥0) : ℝ) *
                site.δ ^ (-3 / 2 : ℝ)) ∧
          (∀ j : Fin 3, ∀ y : ℝ, (y = blockExponent stage ∨ y = blockExponent stage + 2 * par.β) →
            ∀ o : «ι», ∀ z ∈ site.obs o,
              let v : {t : ℝ // 0 < t} :=
                ⟨Real.sqrt (site.amplitude ^ y), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              installed.observedVelocityWindow U₀ o (quarticFeedbackSourceOrder m depth j) v
                (bookOut.2 0) (par.β + par.η) 0 z) ∧
          (∀ N : ℕ, ∃ coverN : MixedPrimaryCover site U₀,
            coverN.countRate = (primaryGridCountRate n (physicalMaterialOverlap (n := n) M «ι» *
              (∑ o : «ι», Fintype.card (bank.Label o true)) * slots) 2 2).coefficient ∧
            coverN.loss = (primaryGridCountRate n (physicalMaterialOverlap (n := n) M «ι» *
              (∑ o : «ι», Fintype.card (bank.Label o true)) * slots) 2 2).loss * ⟨par.β, par.beta_pos.le⟩ ∧
            ∃ srcN : Fin U₀.weight.count → FixedGaussianMaterial site,
              E₀.ChargedBufferedLayout R coverN srcN
                (E₀.chargedGridPhaseData R order step₀ d₀ atoms)
                (E₀.chargedGridRoom R order step₀ atoms) ∧
              ∀ a : Fin U₀.weight.count,
                let e := site.chart (coverN.source a)
                let φ := fun key => (chargedPhaseRegister srcN other key) ∘ (e.symm : E n → M)
                let tab := WeightCarrierTable.integer U₀.weight U₀.label φ wave
                let tariffN := (2 : ℝ) ^ (N + 1) * materialNativeAmplitudePrice site.atlas geometry (N + 1) *
                  ((groundParameterMenu n quote.«λ» (radialMaterialValueFee n radius quote.gaussianValue)
                    quote.numbers.2.2.2.2.2.2.2.2.1).positionPrice (N + 1) : ℝ)
                let layoutU := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))),
                  Fin 1 × Fin (atoms j.1 j.2).count
                let enumU : Fin U₀.weight.count ≃ layoutU := (Fintype.equivFin layoutU).symm
                let roomU := (enumU a).1.1
                let pickU := (Fintype.equivFin (E₀.chargedGridIndex R roomU step₀)).symm (enumU a).1.2
                let centerU := physicalLatticeSite (step₀ : ℝ) pickU.2.val
                let jacU := ((step₀ : ℝ) / (d₀ : ℝ)) ^ n
                let magU := Real.sqrt ((atoms roomU (enumU a).1.2).weight (enumU a).2.2) *
                  Real.sqrt (jacU * ((R roomU.val).packet.density pickU.1 : ℝ) *
                    max 0 (E₀.actualStrength R order p scalar roomU pickU.1 d₀ centerU))
                let feeN := magU * tariffN * (1 + (2 : ℝ) ^ N * ‖(srcN a).frequency‖)
                ∃ O : Set (E n), IsOpen O ∧ coverN.body a ⊆ O ∧ O ⊆ e.target ∧
                  ForcingJet N d₀ O (coverN.body a) (fun z => (fullIntegerVelocityOperators tab e z (some a)).1) feeN ∧
                  ForcingJet N d₀ O (coverN.body a) (fun z => (fullIntegerVelocityOperators tab e z (some a)).2) feeN) := by
  classical
  subst par
  intro depth p m grade geometry d₀ band₀ atoms prim U₀ wave
  let fixed := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site.atlas geometry stage m rates
    (calibratedSpatialMomentGaussianSeedCosts costs site.atlas geometry stage m 1 1 dimension exponent 1 1 1 1)
  let observer : ℕ → ℕ := fun k =>
    quarticFeedbackBase (blockGrade k) (nativeGridFeedbackDepth n k) (0 : Fin 2).castSucc
  let Jₘ := grade + 2
  let J := quarticFeedbackBase ((@PaidMaterialGrades.fixedFlight n n).grade stage m) depth
    (0 : Fin 2).castSucc + 3
  have hGrades := fixedFlight_grade_inequalities n stage m
  have hShape : observer stage + p + 5 ≤ J := hGrades.1
  have hJmSub : ∀ j ≤ p, Jₘ + 1 ≤ J - j := hGrades.2.1
  have hJmLeJ : Jₘ + 1 ≤ J := hGrades.2.2.1
  have hpLeJ : p ≤ J := hGrades.2.2.2
  let t : ℝ := (1 + 32 : ℝ) * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)
  let w : {s : ℝ // 0 < s} := ⟨t / 128, htPos⟩
  let sheets : ℕ := ∑ o : «ι», Fintype.card (bank.Label o true)
  let fees : ℕ → ℝ × ℝ := quote.radialStageSourceFees geometry stage J slow jointCost
  let valueFee : ℝ := radialMaterialValueFee n radius quote.gaussianValue
  let jointFee : ℝ := radialMaterialJointFee n J radius quote.gaussianValue jointCost
  have hLamPos : 0 < quote.«λ» := quote.numbers.2.2.2.2.2.2.2.2.1
  have hMassOne : 1 ≤ bank.productMassFee := one_le_pow₀ bank.productMassBase_spec.1
  have hMassNN : 0 ≤ bank.productMassFee := zero_le_one.trans hMassOne
  let massNN : ℝ≥0 := ⟨bank.productMassFee, hMassNN⟩
  have hwOne : (w : ℝ) ≤ 1 := by
    have hpow : site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) ≤ 1 :=
      Real.rpow_le_one site.positive.le site.small
        (by linarith only [blockExponent_pos stage])
    change ((1 + 32 : ℝ) * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)) / 128 ≤ 1
    linarith only [hpow]
  have hd₀LeW : (d₀ : ℝ) ≤ (w : ℝ) := (hPrimaryBudget.2 (blockExponent stage) (Or.inl rfl)).2
  have hd₀One : (d₀ : ℝ) ≤ 1 := hd₀LeW.trans hwOne
  have hd₀Le2t : (d₀ : ℝ) ≤ 2 * t := by
    have htPos' : 0 < t := by
      have h0 : 0 < t / 128 := htPos
      linarith
    have hwLe2t : (w : ℝ) ≤ 2 * t := by change t / 128 ≤ 2 * t; linarith
    exact hd₀LeW.trans hwLe2t
  -- 1. Build the Band-0 `QuarticComponentJet` estimates at scale `h ^ blockExponent stage`,
  --    then downscale to `site.δ = h ^ (blockExponent stage + 2 * fixed.β)`.
  have hComponents :=
    hangInv.primary_return_on_registered_atoms (bank := bank) fixed site.positive (R := R) E₀
      order p J slots hShape scalar quote.«λ» valueFee bank.productMassFee hLamPos epsAt fees
      hCount (fun xm => (hTrace xm).to_unregistered)
      (fun xm => ⟨(hRoomsAt xm).1, (hRoomsAt xm).2.1, (hRoomsAt xm).2.2.1.1, (hRoomsAt xm).2.2.1.2⟩)
      w hBumps site.smallScale hwOne (fun k hk i a => (hJets k hk i).2 a)
      (blockExponent stage) band₀ (hAdmits (blockExponent stage) band₀) hFloor
      hd₀LeW step₀ hstep₀ arity layout packets
      hPrimaryBudget.1 jointFee (fun i Z hZ => (hRoomsAt i.val).2.2.2 Z hZ)
      hMassOne site.small rfl hcharts hcover (hPrimaryBudget.2 (blockExponent stage) band₀).1
  have hδPos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hδLeCoarse : site.δ ≤ site.amplitude ^ blockExponent stage := by
    change site.amplitude ^ site.exponent ≤ site.amplitude ^ blockExponent stage
    rw [hsiteExp]
    exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith only [fixed.beta_pos])
  have hδLeOne : site.δ ≤ 1 := by
    change site.amplitude ^ site.exponent ≤ 1
    rw [hsiteExp]
    exact Real.rpow_le_one site.positive.le site.small
      (by linarith only [blockExponent_pos stage, fixed.beta_pos])
  -- 2. Prepare Band-0 normal source fees and calibrated `raw` cost book.
  let invFee : ℝ := max 0 inverseCost
  have hInvNN : 0 ≤ invFee := le_max_left 0 inverseCost
  let A_amp : ℝ := materialNativeAmplitudePrice site.atlas geometry (Jₘ + 2)
  let targetFee : Fin (p + 1) → ℝ := fun j => (fees j.val).1
  let densityFee : Fin (p + 1) → ℝ := fun j => |(fees j.val).2|
  let primaryFee : Fin (p + 1) → ℝ := fun j =>
    (1 + bank.productMassFee * densityFee j) *
      band0MaterialCoeffPrice n sheets (Jₘ + 1) 0 A_amp
        bank.productMassFee jointFee quote.«λ» valueFee hLamPos
  let meanFee : Fin (p + 1) → ℝ := fun j =>
    max 0 (originalMeanGeometryFee (h := criticalDim n - n) j₀ Jₘ rowCost 2 invFee *
      ((2 : ℝ) ^ (Jₘ + 1) * (2 ^ (Jₘ + 1) * A_amp * A_amp) * targetFee j +
        ‖integerFeedbackStressRead j₀‖ * primaryFee j))
  have hMeanFeeNN : ∀ j, 0 ≤ meanFee j := fun j => le_max_left _ _
  let meanSourceR : ℝ≥0 := ((physicalMaterialOverlap (n := n) M «ι» : ℝ) *
    (normalMeanChartPrice site Jₘ : ℝ) * (∑ j : Fin (p + 1), meanFee j)).toNNReal
  -- 3. Invoke `charged_grid_priced_primary_receivers_calibrated` on Band 0 (`x = blockExponent stage`).
  have hRecPair :=
    E₀.charged_grid_priced_primary_receivers_calibrated (codim₁ := codim₁) R dual normal
      stage m order p J sheets slots scalar rates costs dimension exponent
      meanSourceR meanPosition meanVelocity quote.«λ» valueFee hLamPos massNN massNN fees
      w hBumps site.smallScale (fun i => hCount i.val) (fun i => (hRoomsAt i.val).1)
      (fun i => (hRoomsAt i.val).2.1) (fun i => (hRoomsAt i.val).2.2.1.1)
      (fun i a => (hRoomsAt i.val).2.2.1.2 a) (fun i a j hj => (hJets j (hj.trans hpLeJ) i).2 a)
  have hActEq := hRecPair.1
  have hReceivers := hRecPair.2
  have hAtomCount : ∀ i l, (atoms i l).count ≤ slots := fun _ _ => le_rfl
  have hRecEx :=
    hReceivers (blockExponent stage) band₀ hd₀LeW (hAdmits (blockExponent stage) band₀)
      step₀ hstep₀ atoms hAtomCount other later
  let src := hRecEx.choose
  let cover := hRecEx.choose_spec.choose
  have hRecSpec := hRecEx.choose_spec.choose_spec
  have hCntEq := hRecSpec.1
  have hLossEq := hRecSpec.2.1
  have hLossLe := hRecSpec.2.2.1
  have hLayout := hRecSpec.2.2.2.1
  have hVel := hRecSpec.2.2.2.2
  -- 4. Package calibrated `raw` and verify its exact loss invariants.
  let H₀ := quarticFeedbackOrder m depth
  let massR : ℝ≥0 := ⟨Real.sqrt massNN, Real.sqrt_nonneg _⟩
  let intensityR : ℝ≥0 :=
    ⟨Real.sqrt ((massNN : ℝ) * physicalDensityPolynomialFee p 0 fees), Real.sqrt_nonneg _⟩
  let tariffR : ℝ := (2 : ℝ) ^ (H₀ + 1) * materialNativeAmplitudePrice site.atlas geometry (H₀ + 1) *
    ((groundParameterMenu n quote.«λ» valueFee hLamPos).positionPrice (H₀ + 1) : ℝ)
  let purchased := originalFirstMeanSeedCosts costs grade meanSourceR meanPosition meanVelocity
  let raw := calibratedSpatialMomentGaussianSeedCosts purchased site.atlas geometry stage m
    (physicalMaterialOverlap (n := n) M «ι» * sheets) slots dimension exponent
    massR intensityR tariffR.toNNReal valueFee.toNNReal
  have hLosses := calibrated_twoTier_seedCosts_losses site.atlas geometry stage m
    (physicalMaterialOverlap (n := n) M «ι» * sheets) slots grade dimension exponent
    meanSourceR meanPosition meanVelocity massR intensityR tariffR.toNNReal valueFee.toNNReal costs
  have hMeanReceipt := originalFirstMeanSeedCosts_paid costs grade meanSourceR meanPosition meanVelocity
  have hRawMean0Loss : (raw.mean 0).loss = 0 := (hLosses.2.2.1 0).trans hmean0Loss
  have hRawMean0Bought :
      (physicalMaterialOverlap (n := n) M «ι» : ℝ) * (normalMeanChartPrice site Jₘ : ℝ) *
        (∑ j : Fin (p + 1), meanFee j) ≤ ((raw.mean 0).coefficient : ℝ) :=
    (Real.le_coe_toNNReal _).trans (show (meanSourceR : ℝ) ≤ ((raw.mean 0).coefficient : ℝ) from hMeanReceipt.1)
  have hRawMovement : ((grade + 3 : ℕ) : ℝ≥0) * (raw.mean 0).coefficient ≤ raw.meanMovement 0 :=
    hMeanReceipt.2.2.2.1
  -- 5. Construct Band-0 (`d₀ = coarse`) `SpatialNormalMeanSources` via Section 2.
  let phase := chargedPhaseRegister src other
  let I₁ := Fin (p + 1) × ↥E₀.labels
  let enum : Fin (Fintype.card I₁) ≃ I₁ := (Fintype.equivFin I₁).symm
  let means₀ := fun a : Fin (Fintype.card I₁) =>
    materialScaledMean ((d₀ : ℝ) ^ (enum a).1.val) (E₀.triangleFields R order p scalar (enum a).1 (enum a).2)
  have hRows : ∀ i : ↥E₀.labels,
      WeightedJetBound (Jₘ + 1) d₀ (E₀.equation R i).domain (E₀.equation R i).row rowCost := fun i =>
    weightedJetBound_le_order hJmLeJ (((hRowBounds i.val).2 d₀ hd₀Le2t (E₀.equation R i).domain (R i.val).subset).1)
  have hFrames : ∀ i : ↥E₀.labels,
      WeightedJetBound (Jₘ + 1) d₀ (E₀.equation R i).domain (E₀.equation R i).frame 2 := fun i =>
    weightedJetBound_le_order hJmLeJ (((hRowBounds i.val).2 d₀ hd₀Le2t (E₀.equation R i).domain (R i.val).subset).2.2)
  have hInverses : ∀ i : ↥E₀.labels, ∀ z ∈ (E₀.equation R i).domain,
      FullMetricRowJetPrice ((E₀.equation R i).metric z) (J + 513) invFee ((E₀.equation R i).row z) := by
    intro i z hz
    change FullMetricRowJetPrice ((R i.val).normal.metric z) (J + 513) invFee ((R i.val).normal.row z)
    rw [(R i.val).metric_eq]
    exact fullMetricRowJetPrice_mono (le_max_right 0 inverseCost)
      ((hRowBounds i.val).1 z ((R i.val).subset hz))
  have hTargets : ∀ (j : Fin (p + 1)) (i : ↥E₀.labels),
      WeightedJetBound (Jₘ + 1) d₀ (E₀.equation R i).domain
        (fun z => (d₀ : ℝ) ^ j.val • (E₀.sharedTargets R order scalar j.val).chartRead i z) (targetFee j) := by
    intro j i
    have hjLeP : j.val ≤ p := Nat.lt_succ_iff.mp j.isLt
    exact weightedJetBound_pow_downscale (E₀.equation R i).openDomain
      ((E₀.sharedTargets R order scalar j.val).smooth i).contDiffOn hd₀LeW
      (weightedJetBound_le_order (hJmSub j.val hjLeP) (hJets j.val (hjLeP.trans hpLeJ) i).1)
  have hDensities : ∀ (j : Fin (p + 1)) (i : ↥E₀.labels) a,
      WeightedJetBound (Jₘ + 1) d₀ (E₀.equation R i).domain
        ((E₀.sharedTargets R order scalar j.val).densityRead R E₀ order j.val scalar i a)
        (densityFee j / (d₀ : ℝ) ^ j.val) := by
    intro j i a
    have hjLeP : j.val ≤ p := Nat.lt_succ_iff.mp j.isLt
    exact weightedJetBound_unscale_to_smaller (E₀.equation R i).openDomain
      (((E₀.sharedTargets R order scalar j.val).densityRead_spec R E₀ order j.val scalar i a).1).contDiffOn
      hd₀LeW (weightedJetBound_le_order (hJmSub j.val hjLeP) (hJets j.val (hjLeP.trans hpLeJ) i).2 a)
  have hGaussV : ∀ i : ↥E₀.labels, ∀ K ⊆ (R i.val).packet.window,
      (R i.val).packet.JointCoefficientPrice (Jₘ + 1) d₀ K jointFee := fun i K hK =>
    jointCoefficientPrice_mono_order_scale (R i.val).packet hJmLeJ hd₀LeW ((hRoomsAt i.val).2.2.2 K hK)
  have hCharge :
      ∀ (j : Fin (p + 1)) (i : ↥E₀.labels),
        originalMeanGeometryFee (h := criticalDim n - n) (E₀.equation R i).stress Jₘ rowCost 2 invFee *
          ((2 : ℝ) ^ (Jₘ + 1) * (2 ^ (Jₘ + 1) * A_amp * A_amp) * targetFee j +
            ‖integerFeedbackStressRead (E₀.equation R i).stress‖ * primaryFee j) ≤ meanFee j := by
    intro j i
    rw [(R i.val).tensor_eq]
    exact le_max_right 0 _
  let hSources := Classical.choice
    (triangle_normal_sources_of_material_prices_at_scale (q := codim₁) E₀ dual normal phase wave
      stage m order p (J + 513) sheets scalar rates raw w hBumps site.smallScale
      (fun i => hCount i.val) (fun i => (hRoomsAt i.val).1) quote.«λ» valueFee bank.productMassFee
      jointFee hLamPos hMassOne (fun i => (hRoomsAt i.val).2.1) (fun i => (hRoomsAt i.val).2.2.1.1)
      (fun i a => (hRoomsAt i.val).2.2.1.2 a) rowCost 2 invFee hInvNN targetFee densityFee meanFee
      (fun j => abs_nonneg _) hMeanFeeNN (d₀ : ℝ) d₀.property.le
      hd₀LeW hd₀One le_rfl hδLeOne hRawMean0Loss hRows hFrames hInverses hTargets hDensities
      hGaussV hCharge hRawMean0Bought)
  -- 6. Build concrete Band-0 `mean₀ : MaterialGridMeanData ... raw U₀ U₀ U₀ 0` with explicit `.value`.
  have hAssembled : (finiteNormalMean Finset.univ means₀).field =
      (E₀.triangleMean R order p scalar d₀).field := by
    funext x
    let f := fun a : I₁ => (d₀ : ℝ) ^ a.1.val • (E₀.triangleFields R order p scalar a.1 a.2).field x
    change (∑ a, f (enum a)) = _
    rw [enum.sum_comp]
    change (∑ a : Fin (p + 1) × ↥E₀.labels, f a) = _
    rw [Fintype.sum_prod_type]
    simp only [f, ReachedGaussianPartition.triangleMean, finiteNormalMean, materialScaledMean,
      Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
  let continuum : «ι» → E n → ChartForm (E n) := fun o z =>
    ∑ i : ↥E₀.labels, chartTensorField (site.chart o)
      (E₀.integratedRoomTensor R order p scalar fixed band₀ i d₀).val z
  have hRealFine : site.exponent = blockExponent stage +
      2 * (pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site.atlas geometry
        stage m rates raw).β := by
    rw [hActEq]
    exact hsiteExp
  have hObs : ∀ o : «ι», site.obs o ⊆ CenteredGaussianMenu.sourceInterior site o :=
    observed_inside_physical_source site chart hcharts hcover
  have hMeanErrRaw : 2 * epsAt + epsAt ≤ (raw.meanError 0 : ℝ) := by
    rw [hLosses.2.2.2]
    linarith only [hmeanErr]
  let mean₀ : MaterialGridMeanData (q := codim₁) j₀ dual normal site phase wave
      stage m rates raw U₀ U₀ U₀ (0 : Fin 2).castSucc :=
    originalSiteLatticeWeight_grid_mean (q := codim₁) j₀ dual normal site phase wave
      stage m rates raw means₀ hSources atoms prim (fun _ => (d₀ : ℝ) ^ 2) continuum
      hRealFine hRawMean0Loss hRawMovement (by
        intro o z hz k hk u vVec
        obtain ⟨⟨hfirst⟩, ⟨hsecond⟩⟩ := hComponents o z hz k hk u vVec
        have hfirstδ : QuarticComponentJet
            (fun y => (continuum o y - ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) (site.chart o) y) u vVec)
            z k site.δ ((2 * epsAt * site.amplitude ^ (9 / 8 : ℝ)) * (‖u‖ * ‖vVec‖)) :=
          quarticComponentJet_mono_scale hδPos.le hδLeCoarse hfirst
        have hsecondδ : QuarticComponentJet
            (fun y => (chartTensorField (site.chart o) site.demand.val y -
              chartTensorField (site.chart o)
                (linearStrain (I := 𝓘(ℝ, E n)) site.σ site.reference (E₀.triangleMean R order p scalar d₀).field) y -
              continuum o y) u vVec)
            z k site.δ ((epsAt * site.amplitude ^ (9 / 8 : ℝ)) * (‖u‖ * ‖vVec‖)) :=
          quarticComponentJet_mono_scale hδPos.le hδLeCoarse hsecond
        let e := site.chart o
        let size := ‖u‖ * ‖vVec‖
        let hpow := site.amplitude ^ (9 / 8 : ℝ)
        refine ⟨(2 * epsAt) * hpow * size, epsAt * hpow * size, ?_, ?_, ?_⟩
        · change (2 * epsAt) * hpow * size + epsAt * hpow * size ≤
            ((raw.meanError 0 : ℝ) * site.amplitude ^ (1 + 1 / 8 : ℝ)) * size
          rw [show (1 + 1 / 8 : ℝ) = 9 / 8 by norm_num, ← add_mul, ← add_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hMeanErrRaw (Real.rpow_nonneg site.positive.le _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        · exact ⟨by simpa only [Pi.sub_apply, ContinuousLinearMap.sub_apply,
            ContinuousLinearMap.sum_apply] using hfirstδ⟩
        · let supplied := fun y => quarticPacketComponent e u vVec site.demand.val y -
            quarticPacketComponent e u vVec (linearStrain (I := 𝓘(ℝ, E n)) site.slope site.G
              (finiteNormalMean Finset.univ means₀).field) y - continuum o y u vVec
          let expected := fun y => (chartTensorField e site.demand.val y - chartTensorField e
            (linearStrain (I := 𝓘(ℝ, E n)) site.σ site.reference
              (E₀.triangleMean R order p scalar d₀).field) y - continuum o y) u vVec
          have htarget : z ∈ e.target :=
            (show z ∈ e.target ∩ (e.symm ⁻¹' site.window o) from interior_subset (hObs o hz)).1
          let V := hsecondδ.window ∩ e.target
          have hvo : IsOpen V := hsecondδ.isOpen.inter e.open_target
          have hhere : z ∈ V := ⟨hsecondδ.mem, htarget⟩
          have hsame : EqOn supplied expected V := by
            intro y hy
            have hmax : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M :=
              nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
            have hstrain := mixed_divided_strain_observer site (E₀.triangleMean R order p scalar d₀) e hmax hy.2
            have hval : quarticPacketComponent e u vVec (linearStrain (I := 𝓘(ℝ, E n)) site.slope site.G
                (finiteNormalMean Finset.univ means₀).field) y =
                (chartTensorField e (linearStrain (I := 𝓘(ℝ, E n)) site.σ site.reference
                  (E₀.triangleMean R order p scalar d₀).field) y) u vVec := by
              rw [hAssembled]
              exact congrArg (fun A : ChartForm (E n) => A u vVec) hstrain
            dsimp only [expected, supplied, ContinuousLinearMap.sub_apply]
            exact congrArg (fun b : ℝ => quarticPacketComponent e u vVec site.demand.val y - b - continuum o y u vVec) hval
          refine ⟨⟨V, hvo, hhere, ?_, ?_⟩⟩
          · exact (hsecondδ.reg.mono (show V ⊆ hsecondδ.window from inter_subset_left)).congr_of_mem
              (fun _ hy => hsame hy) hhere
          · rw [hsame.iteratedFDerivWithin (𝕜 := ℝ) k hhere]
            exact hsecondδ.restrict_bound hvo hhere)
  -- 7. Arbitrary-order `N : ℕ` native velocity jets on Band 0 (zero `N`-loss in `h`-exponent!).
  have hArbVel : ∀ N : ℕ, ∃ coverN : MixedPrimaryCover site U₀,
      coverN.countRate = (primaryGridCountRate n (physicalMaterialOverlap (n := n) M «ι» *
        sheets * slots) 2 2).coefficient ∧
      coverN.loss = (primaryGridCountRate n (physicalMaterialOverlap (n := n) M «ι» *
        sheets * slots) 2 2).loss * ⟨fixed.β, fixed.beta_pos.le⟩ ∧
      ∃ srcN : Fin U₀.weight.count → FixedGaussianMaterial site,
        E₀.ChargedBufferedLayout R coverN srcN
          (E₀.chargedGridPhaseData R order step₀ d₀ atoms)
          (E₀.chargedGridRoom R order step₀ atoms) ∧
        ∀ a : Fin U₀.weight.count,
          let e := site.chart (coverN.source a)
          let φ := fun key => (chargedPhaseRegister srcN other key) ∘ (e.symm : E n → M)
          let tab := WeightCarrierTable.integer U₀.weight U₀.label φ wave
          let tariffN := (2 : ℝ) ^ (N + 1) * materialNativeAmplitudePrice site.atlas geometry (N + 1) *
            ((groundParameterMenu n quote.«λ» valueFee hLamPos).positionPrice (N + 1) : ℝ)
          let layoutU := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))),
            Fin 1 × Fin (atoms j.1 j.2).count
          let enumU : Fin U₀.weight.count ≃ layoutU := (Fintype.equivFin layoutU).symm
          let roomU := (enumU a).1.1
          let pickU := (Fintype.equivFin (E₀.chargedGridIndex R roomU step₀)).symm (enumU a).1.2
          let centerU := physicalLatticeSite (step₀ : ℝ) pickU.2.val
          let jacU := ((step₀ : ℝ) / (d₀ : ℝ)) ^ n
          let magU := Real.sqrt ((atoms roomU (enumU a).1.2).weight (enumU a).2.2) *
            Real.sqrt (jacU * ((R roomU.val).packet.density pickU.1 : ℝ) *
              max 0 (E₀.actualStrength R order p scalar roomU pickU.1 d₀ centerU))
          let feeN := magU * tariffN * (1 + (2 : ℝ) ^ N * ‖(srcN a).frequency‖)
          ∃ O : Set (E n), IsOpen O ∧ coverN.body a ⊆ O ∧ O ⊆ e.target ∧
            ForcingJet N d₀ O (coverN.body a) (fun z => (fullIntegerVelocityOperators tab e z (some a)).1) feeN ∧
            ForcingJet N d₀ O (coverN.body a) (fun z => (fullIntegerVelocityOperators tab e z (some a)).2) feeN := by
    intro N
    obtain ⟨coverN, hcN, hlN, srcN, hlayN, hrowsN⟩ :=
      E₀.charged_sitewise_native_velocities_on_buffer R order p N sheets slots scalar fixed band₀
        site.small step₀ hstep₀ w hd₀LeW hBumps site.smallScale (fun i => hCount i.val)
        (fun i => (hRoomsAt i.val).1) quote.«λ» valueFee hLamPos (fun i => (hRoomsAt i.val).2.1)
        (hAdmits (blockExponent stage) band₀) atoms hAtomCount other later
    exact ⟨coverN, hcN, hlN, srcN, hlayN, fun a => (hrowsN a).2.2.2.2.2.2⟩
  exact ⟨raw, hActEq, hLosses.1, hLosses.2.1, hLosses.2.2.1, hLosses.2.2.2,
    src, cover, hCntEq, hLossEq, hLossLe, hLayout, rfl, fun _ => rfl,
    ⟨mean₀, fun _ _ => rfl⟩, hVel, hArbVel⟩

end Band0Stage0


end CriticalEmbedding.Feedback.Neon2Band0Stage0Closure
