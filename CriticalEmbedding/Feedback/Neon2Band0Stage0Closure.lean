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
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 8192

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


private abbrev b0J (n stage m : ℕ) : ℕ :=
  quarticFeedbackBase ((@PaidMaterialGrades.fixedFlight n n).grade stage m)
    (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + 3

private abbrev b0T (stage : ℕ) (h : ℝ) : ℝ :=
  (1 + 32 : ℝ) * h ^ (blockExponent stage / 2 - blockExponent stage / 640)

private abbrev b0W (stage : ℕ) (h : ℝ) (htPos : 0 < b0T stage h / 128) : {s : ℝ // 0 < s} :=
  ⟨b0T stage h / 128, htPos⟩

private abbrev b0D0 (stage : ℕ) {h : ℝ} (hpos : 0 < h) : {t : ℝ // 0 < t} :=
  ⟨Real.sqrt (h ^ blockExponent stage), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hpos _)⟩

private abbrev b0Geom {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    {«ι» : Type v} [Fintype «ι»] (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) :
    MixedPriceGeometry site.atlas :=
  ⟨site.window, site.closed, site.inside⟩

private abbrev b0Atoms {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    {«ι» : Type v} [Fintype «ι»] {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {H : «ι» → Type*} {law : ∀ i, H i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)}
    {a : ℝ} {own : M → «ι»}
    {R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) (Hh := H (own xm))
      site (own xm) j₀ met (law (own xm)) (body (own xm)) a xm}
    (E₀ : ReachedGaussianPartition (H := H) (law := law) (body := body) R)
    (order degree slots : ℕ) (step₀ : {t : ℝ // 0 < t})
    (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
    (layout : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀)) →
      RadialFixedMomentPacket (arity i) degree slots) :
    ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀ :=
  fun i l => E₀.radialSiteMomentAtoms R order i (arity i) (layout i) (packets i l)

private abbrev b0Prim {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    {«ι» : Type v} [Fintype «ι»] {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {H : «ι» → Type*} {law : ∀ i, H i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)}
    {a : ℝ} {own : M → «ι»}
    {R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) (Hh := H (own xm))
      site (own xm) j₀ met (law (own xm)) (body (own xm)) a xm}
    (E₀ : ReachedGaussianPartition (H := H) (law := law) (body := body) R)
    (stage order : ℕ) (scalar : ℝ) (par : PhysicalFeedbackParameters n stage)
    (step₀ : {t : ℝ // 0 < t}) :=
  fun i => E₀.chargedGridPrimary R order (nativeGridFeedbackDepth n stage - 520) scalar par
    (x := blockExponent stage) (Or.inl rfl) i (b0D0 stage site.positive : ℝ) step₀

private abbrev b0U0 {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    {«ι» : Type v} [Fintype «ι»] {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {H : «ι» → Type*} {law : ∀ i, H i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)}
    {a : ℝ} {own : M → «ι»}
    {R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) (Hh := H (own xm))
      site (own xm) j₀ met (law (own xm)) (body (own xm)) a xm}
    (E₀ : ReachedGaussianPartition (H := H) (law := law) (body := body) R)
    (stage order degree slots : ℕ) (scalar : ℝ) (par : PhysicalFeedbackParameters n stage)
    (step₀ : {t : ℝ // 0 < t})
    (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
    (layout : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀)) →
      RadialFixedMomentPacket (arity i) degree slots) :
    MixedPhysicalWeight (ℕ ⊕ ℕ) n M :=
  ⟨originalSiteLatticeWeight (b0Atoms E₀ order degree slots step₀ arity layout packets)
    (b0Prim E₀ stage order scalar par step₀) (fun _ => (b0D0 stage site.positive : ℝ) ^ 2),
    sampledPrimaryLabel⟩

private abbrev b0LayoutU {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    {«ι» : Type v} [Fintype «ι»] {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {H : «ι» → Type*} {law : ∀ i, H i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)}
    {a : ℝ} {own : M → «ι»}
    {R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) (Hh := H (own xm))
      site (own xm) j₀ met (law (own xm)) (body (own xm)) a xm}
    (E₀ : ReachedGaussianPartition (H := H) (law := law) (body := body) R)
    (order degree slots : ℕ) (step₀ : {t : ℝ // 0 < t})
    (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
    (layout : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀)) →
      RadialFixedMomentPacket (arity i) degree slots) : Type _ :=
  Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))),
    Fin 1 × Fin (b0Atoms E₀ order degree slots step₀ arity layout packets j.1 j.2).count

private abbrev b0VelocityEntry {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    {«ι» : Type v} [Fintype «ι»] [DecidableEq «ι»] {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {H : «ι» → Type*} {law : ∀ i, H i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)}
    {a0 : ℝ} {own : M → «ι»}
    {R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) (Hh := H (own xm))
      site (own xm) j₀ met (law (own xm)) (body (own xm)) a0 xm}
    (E₀ : ReachedGaussianPartition (H := H) (law := law) (body := body) R)
    (stage order degree slots : ℕ) (scalar : ℝ) (par : PhysicalFeedbackParameters n stage)
    (step₀ : {t : ℝ // 0 < t})
    (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
    (layout : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀)) →
      RadialFixedMomentPacket (arity i) degree slots)
    (other : (ℕ ⊕ ℕ) → M → ℝ) (later : (ℕ ⊕ ℕ) → ℝ)
    (lam valueFee : ℝ) (hLamPos : 0 < lam) (N : ℕ)
    (coverN : MixedPrimaryCover site (b0U0 E₀ stage order degree slots scalar par step₀ arity layout packets))
    (srcN : Fin (b0U0 E₀ stage order degree slots scalar par step₀ arity layout packets).weight.count →
      FixedGaussianMaterial site)
    (a : Fin (b0U0 E₀ stage order degree slots scalar par step₀ arity layout packets).weight.count) : Prop :=
  ∃ O : Set (E n), IsOpen O ∧ coverN.body a ⊆ O ∧ O ⊆ (site.chart (coverN.source a)).target ∧
    ForcingJet N (b0D0 stage site.positive) O (coverN.body a)
      (fun z => (fullIntegerVelocityOperators
        (WeightCarrierTable.integer
          (b0U0 E₀ stage order degree slots scalar par step₀ arity layout packets).weight
          (b0U0 E₀ stage order degree slots scalar par step₀ arity layout packets).label
          (fun key => (chargedPhaseRegister srcN other key) ∘ ((site.chart (coverN.source a)).symm : E n → M))
          (chargedWaveRegister (b0U0 E₀ stage order degree slots scalar par step₀ arity layout packets).weight.count
            (b0D0 stage site.positive) later))
        (site.chart (coverN.source a)) z (some a)).1)
      ((Real.sqrt ((b0Atoms E₀ order degree slots step₀ arity layout packets
            ((Fintype.equivFin (b0LayoutU E₀ order degree slots step₀ arity layout packets)).symm a).1.1
            ((Fintype.equivFin (b0LayoutU E₀ order degree slots step₀ arity layout packets)).symm a).1.2).weight
          ((Fintype.equivFin (b0LayoutU E₀ order degree slots step₀ arity layout packets)).symm a).2.2) *
        Real.sqrt ((((step₀ : ℝ) / (b0D0 stage site.positive : ℝ)) ^ n) *
          ((R ((Fintype.equivFin (b0LayoutU E₀ order degree slots step₀ arity layout packets)).symm a).1.1.val).packet.density
            ((Fintype.equivFin (E₀.chargedGridIndex R
              ((Fintype.equivFin (b0LayoutU E₀ order degree slots step₀ arity layout packets)).symm a).1.1 step₀)).symm
              ((Fintype.equivFin (b0LayoutU E₀ order degree slots step₀ arity layout packets)).symm a).1.2).1 : ℝ) *
          max 0 (E₀.actualStrength R order (nativeGridFeedbackDepth n stage - 520) scalar
            ((Fintype.equivFin (b0LayoutU E₀ order degree slots step₀ arity layout packets)).symm a).1.1
            ((Fintype.equivFin (E₀.chargedGridIndex R
              ((Fintype.equivFin (b0LayoutU E₀ order degree slots step₀ arity layout packets)).symm a).1.1 step₀)).symm
              ((Fintype.equivFin (b0LayoutU E₀ order degree slots step₀ arity layout packets)).symm a).1.2).1
            (b0D0 stage site.positive)
            (physicalLatticeSite (step₀ : ℝ)
              ((Fintype.equivFin (E₀.chargedGridIndex R
                ((Fintype.equivFin (b0LayoutU E₀ order degree slots step₀ arity layout packets)).symm a).1.1 step₀)).symm
                ((Fintype.equivFin (b0LayoutU E₀ order degree slots step₀ arity layout packets)).symm a).1.2).2.val)))) *
        ((2 : ℝ) ^ (N + 1) * materialNativeAmplitudePrice site.atlas (b0Geom site) (N + 1) *
          ((groundParameterMenu n lam valueFee hLamPos).positionPrice (N + 1) : ℝ)) *
        (1 + (2 : ℝ) ^ N * ‖(srcN a).frequency‖)) ∧
    ForcingJet N (b0D0 stage site.positive) O (coverN.body a)
      (fun z => (fullIntegerVelocityOperators
        (WeightCarrierTable.integer
          (b0U0 E₀ stage order degree slots scalar par step₀ arity layout packets).weight
          (b0U0 E₀ stage order degree slots scalar par step₀ arity layout packets).label
          (fun key => (chargedPhaseRegister srcN other key) ∘ ((site.chart (coverN.source a)).symm : E n → M))
          (chargedWaveRegister (b0U0 E₀ stage order degree slots scalar par step₀ arity layout packets).weight.count
            (b0D0 stage site.positive) later))
        (site.chart (coverN.source a)) z (some a)).2)
      ((Real.sqrt ((b0Atoms E₀ order degree slots step₀ arity layout packets
            ((Fintype.equivFin (b0LayoutU E₀ order degree slots step₀ arity layout packets)).symm a).1.1
            ((Fintype.equivFin (b0LayoutU E₀ order degree slots step₀ arity layout packets)).symm a).1.2).weight
          ((Fintype.equivFin (b0LayoutU E₀ order degree slots step₀ arity layout packets)).symm a).2.2) *
        Real.sqrt ((((step₀ : ℝ) / (b0D0 stage site.positive : ℝ)) ^ n) *
          ((R ((Fintype.equivFin (b0LayoutU E₀ order degree slots step₀ arity layout packets)).symm a).1.1.val).packet.density
            ((Fintype.equivFin (E₀.chargedGridIndex R
              ((Fintype.equivFin (b0LayoutU E₀ order degree slots step₀ arity layout packets)).symm a).1.1 step₀)).symm
              ((Fintype.equivFin (b0LayoutU E₀ order degree slots step₀ arity layout packets)).symm a).1.2).1 : ℝ) *
          max 0 (E₀.actualStrength R order (nativeGridFeedbackDepth n stage - 520) scalar
            ((Fintype.equivFin (b0LayoutU E₀ order degree slots step₀ arity layout packets)).symm a).1.1
            ((Fintype.equivFin (E₀.chargedGridIndex R
              ((Fintype.equivFin (b0LayoutU E₀ order degree slots step₀ arity layout packets)).symm a).1.1 step₀)).symm
              ((Fintype.equivFin (b0LayoutU E₀ order degree slots step₀ arity layout packets)).symm a).1.2).1
            (b0D0 stage site.positive)
            (physicalLatticeSite (step₀ : ℝ)
              ((Fintype.equivFin (E₀.chargedGridIndex R
                ((Fintype.equivFin (b0LayoutU E₀ order degree slots step₀ arity layout packets)).symm a).1.1 step₀)).symm
                ((Fintype.equivFin (b0LayoutU E₀ order degree slots step₀ arity layout packets)).symm a).1.2).2.val)))) *
        ((2 : ℝ) ^ (N + 1) * materialNativeAmplitudePrice site.atlas (b0Geom site) (N + 1) *
          ((groundParameterMenu n lam valueFee hLamPos).positionPrice (N + 1) : ℝ)) *
        (1 + (2 : ℝ) ^ N * ‖(srcN a).frequency‖))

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
      PurchasedNormalRowBounds (R xm).normal met (b0J n stage (blockGrade stage))
        (R xm).packet.window (b0T stage site.amplitude) rowCost inverseCost)
    (hRoomsAt :
      ∀ xm : M, (R xm).ground.cut = physicalGroundCutoff n ∧
        (R xm).packet.PolynomialGaussianBounds (radius * site.amplitude ^ par.β) quote.«λ»
          (radialMaterialValueFee n radius quote.gaussianValue) ∧
        ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real Set.univ ≤
            bank.productMassFee ∧
          ∀ a, ((R xm).packet.density a : ℝ) ≤ bank.productMassFee) ∧
        ∀ Z ⊆ (R xm).packet.window, (R xm).packet.JointCoefficientPrice
          (b0J n stage (blockGrade stage)) (b0W stage site.amplitude htPos) Z
          (radialMaterialJointFee n (b0J n stage (blockGrade stage)) radius quote.gaussianValue jointCost))
    (hJets :
      ∀ k ≤ b0J n stage (blockGrade stage), ∀ i : ↥E₀.labels,
        WeightedJetBound (b0J n stage (blockGrade stage) - k) (b0W stage site.amplitude htPos)
          (E₀.equation R i).domain
          (fun z => (b0W stage site.amplitude htPos : ℝ) ^ k •
            (E₀.sharedTargets R order scalar k).chartRead i z)
          (quote.radialStageSourceFees (b0Geom site) stage (b0J n stage (blockGrade stage))
            slow jointCost k).1 ∧
        ∀ a, WeightedJetBound (b0J n stage (blockGrade stage) - k) (b0W stage site.amplitude htPos)
          (E₀.equation R i).domain
          (fun z => (b0W stage site.amplitude htPos : ℝ) ^ k •
            (E₀.sharedTargets R order scalar k).densityRead R E₀ order k scalar i a z)
          (quote.radialStageSourceFees (b0Geom site) stage (b0J n stage (blockGrade stage))
            slow jointCost k).2)
    (hFloor :
      ∀ (i : ↥E₀.labels) a (z : (E₀.equation R i).domain),
        (1 / 2 : ℝ) ≤ ∑ k : Fin ((nativeGridFeedbackDepth n stage - 520) + 1),
          (Real.sqrt (site.amplitude ^ blockExponent stage)) ^ k.val *
          (E₀.sharedTargets R order scalar k.val).intensities R E₀ k.val scalar i z
            ((E₀.gaussian R order i).labels z a).1 ((E₀.gaussian R order i).labels z a).2)
    (hPrimaryBudget :
      quote.RadialPrimaryBudget (b0Geom site) par (nativeGridFeedbackDepth n stage - 520)
        (quarticFeedbackBase (blockGrade stage) (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc)
        (b0J n stage (blockGrade stage))
        (degrees stage) slow jointCost (angular stage) coord epsAt site.amplitude)
    (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
    (layout : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (step₀ : {t : ℝ // 0 < t})
    (hstep₀ : (step₀ : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ par.β)
    (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀)) →
      RadialFixedMomentPacket (arity i) (degrees stage) slots)
    (other : (ℕ ⊕ ℕ) → M → ℝ) (later : (ℕ ⊕ ℕ) → ℝ) :
    ∃ (raw : NativeGridSeedCosts),
      pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site.atlas (b0Geom site)
        stage (blockGrade stage) rates raw = par ∧
      raw.primaryCount.loss = (n : ℝ≥0) * 2 + finiteSpectralCalibration n dimension exponent ∧
      raw.primary.loss = ((n : ℝ≥0) * 2 + finiteSpectralCalibration n dimension exponent) +
        quarticFeedbackOrder (blockGrade stage) (nativeGridFeedbackDepth n stage) ∧
      (∀ i, (raw.mean i).loss = (costs.mean i).loss) ∧
      raw.meanError = costs.meanError ∧
      ∃ (src : Fin (b0U0 E₀ stage order (degrees stage) slots scalar par step₀ arity layout packets).weight.count →
          FixedGaussianMaterial site),
        ∃ (cover : MixedPrimaryCover
            (site.withMaterialPhases (chargedPhaseRegister src other)
              (chargedWaveRegister (b0U0 E₀ stage order (degrees stage) slots scalar par step₀ arity layout packets).weight.count
                (b0D0 stage site.positive) later))
            (b0U0 E₀ stage order (degrees stage) slots scalar par step₀ arity layout packets)),
          cover.countRate = raw.primaryCount.coefficient ∧
          cover.loss = ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩ ∧
          (cover.loss : ℝ) ≤ (raw.primaryCount.loss : ℝ) * (par.β + par.η) ∧
          E₀.ChargedBufferedLayout R cover src
            (E₀.chargedGridPhaseData R order step₀ (b0D0 stage site.positive)
              (b0Atoms E₀ order (degrees stage) slots step₀ arity layout packets))
            (E₀.chargedGridRoom R order step₀
              (b0Atoms E₀ order (degrees stage) slots step₀ arity layout packets)) ∧
          (b0U0 E₀ stage order (degrees stage) slots scalar par step₀ arity layout packets).weight.mean = 0 ∧
          (∀ a : Fin (b0U0 E₀ stage order (degrees stage) slots scalar par step₀ arity layout packets).weight.count,
            (b0U0 E₀ stage order (degrees stage) slots scalar par step₀ arity layout packets).label a =
              Finsupp.single (.inl a.val) 1) ∧
          (∃ mean₀ : MaterialGridMeanData (q := codim₁) j₀ dual normal site
              (chargedPhaseRegister src other)
              (chargedWaveRegister (b0U0 E₀ stage order (degrees stage) slots scalar par step₀ arity layout packets).weight.count
                (b0D0 stage site.positive) later)
              stage (blockGrade stage) rates raw
              (b0U0 E₀ stage order (degrees stage) slots scalar par step₀ arity layout packets)
              (b0U0 E₀ stage order (degrees stage) slots scalar par step₀ arity layout packets)
              (b0U0 E₀ stage order (degrees stage) slots scalar par step₀ arity layout packets)
              (0 : Fin 2).castSucc,
            ∀ a z, mean₀.value a z =
              ((((quarticFeedbackBase (blockGrade stage) (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + 3 : ℕ) : ℝ≥0) *
                (raw.mean 0).coefficient : ℝ≥0) : ℝ) *
                site.δ ^ (-3 / 2 : ℝ)) ∧
          (∀ j : Fin 3, ∀ y : ℝ, (y = blockExponent stage ∨ y = blockExponent stage + 2 * par.β) →
            ∀ o : «ι», ∀ z ∈ site.obs o,
              (site.withMaterialPhases (chargedPhaseRegister src other)
                (chargedWaveRegister (b0U0 E₀ stage order (degrees stage) slots scalar par step₀ arity layout packets).weight.count
                  (b0D0 stage site.positive) later)).observedVelocityWindow
                (b0U0 E₀ stage order (degrees stage) slots scalar par step₀ arity layout packets)
                o (quarticFeedbackSourceOrder (blockGrade stage) (nativeGridFeedbackDepth n stage) j)
                ⟨Real.sqrt (site.amplitude ^ y), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                ((prepaidGridBook (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := codim₁) (M := M) j₀ dual normal
                  (blockGrade stage) (nativeGridFeedbackDepth n stage)
                  (fun j => (rates j).buffered)
                  (raw.physicalAtlasPrices site.atlas site.window site.closed site.inside stage (blockGrade stage))
                  (nativeGridCountRate «ι» n)).2 0)
                (par.β + par.η) 0 z) ∧
          (∀ N : ℕ, ∃ coverN : MixedPrimaryCover site
              (b0U0 E₀ stage order (degrees stage) slots scalar par step₀ arity layout packets),
            coverN.countRate = (primaryGridCountRate n (physicalMaterialOverlap (n := n) M «ι» *
              (∑ o : «ι», Fintype.card (bank.Label o true)) * slots) 2 2).coefficient ∧
            coverN.loss = (primaryGridCountRate n (physicalMaterialOverlap (n := n) M «ι» *
              (∑ o : «ι», Fintype.card (bank.Label o true)) * slots) 2 2).loss * ⟨par.β, par.beta_pos.le⟩ ∧
            ∃ srcN : Fin (b0U0 E₀ stage order (degrees stage) slots scalar par step₀ arity layout packets).weight.count →
                FixedGaussianMaterial site,
              E₀.ChargedBufferedLayout R coverN srcN
                (E₀.chargedGridPhaseData R order step₀ (b0D0 stage site.positive)
                  (b0Atoms E₀ order (degrees stage) slots step₀ arity layout packets))
                (E₀.chargedGridRoom R order step₀
                  (b0Atoms E₀ order (degrees stage) slots step₀ arity layout packets)) ∧
              ∀ a : Fin (b0U0 E₀ stage order (degrees stage) slots scalar par step₀ arity layout packets).weight.count,
                b0VelocityEntry E₀ stage order (degrees stage) slots scalar par step₀ arity layout packets
                  other later quote.«λ» (radialMaterialValueFee n radius quote.gaussianValue)
                  quote.numbers.2.2.2.2.2.2.2.2.1 N coverN srcN a) := by
  subst par
  let depth := nativeGridFeedbackDepth n stage
  let p := depth - 520
  let m := blockGrade stage
  let grade := quarticFeedbackBase m depth (0 : Fin 2).castSucc
  let geometry : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
  let fixed := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site.atlas geometry stage m rates
    (calibratedSpatialMomentGaussianSeedCosts costs site.atlas geometry stage m 1 1 dimension exponent 1 1 1 1)
  let d₀ : {t : ℝ // 0 < t} := b0D0 stage site.positive
  let band₀ : blockExponent stage = blockExponent stage ∨
      blockExponent stage = blockExponent stage + 2 * fixed.β := Or.inl rfl
  let atoms := b0Atoms E₀ order (degrees stage) slots step₀ arity layout packets
  let prim := b0Prim E₀ stage order scalar fixed step₀
  let U₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := b0U0 E₀ stage order (degrees stage) slots scalar fixed step₀ arity layout packets
  let wave := chargedWaveRegister U₀.weight.count d₀ later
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
      hd₀LeW (weightedJetBound_le_order (hJmSub j.val hjLeP) ((hJets j.val (hjLeP.trans hpLeJ) i).2 a))
  have hGaussV : ∀ i : ↥E₀.labels, ∀ K ⊆ (R i.val).packet.window,
      (R i.val).packet.JointCoefficientPrice (Jₘ + 1) d₀ K jointFee := fun i K hK =>
    jointCoefficientPrice_mono_order_scale (R i.val).packet hJmLeJ hd₀LeW ((hRoomsAt i.val).2.2.2 K hK)
  have hCharge :
      ∀ (j : Fin (p + 1)) (i : ↥E₀.labels),
        originalMeanGeometryFee (h := criticalDim n - n) (E₀.equation R i).stress Jₘ rowCost 2 invFee *
          ((2 : ℝ) ^ (Jₘ + 1) * (2 ^ (Jₘ + 1) * A_amp * A_amp) * targetFee j +
            ‖integerFeedbackStressRead (E₀.equation R i).stress‖ * primaryFee j) ≤ meanFee j := by
    intro j i
    have hStress : (E₀.equation R i).stress = j₀ := (R i.val).tensor_eq
    rw [hStress]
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
    simp only [finiteNormalMean, ReachedGaussianPartition.triangleMean, means₀, materialScaledMean,
      Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
    rw [enum.sum_comp (fun a : I₁ =>
      (d₀ : ℝ) ^ a.1.val • (E₀.triangleFields R order p scalar a.1 a.2).field x)]
    exact Fintype.sum_prod_type (fun a : Fin (p + 1) × ↥E₀.labels =>
      (d₀ : ℝ) ^ a.1.val • (E₀.triangleFields R order p scalar a.1 a.2).field x)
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
        have hComp := hComponents o z hz k hk u vVec
        let hfirst := Classical.choice hComp.1
        let hsecond := Classical.choice hComp.2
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
        · dsimp only [MixedPhysicalSite.withMaterialPhases, hpow, size]
          exact ⟨by simpa only [Pi.sub_apply, ContinuousLinearMap.sub_apply,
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
          dsimp only [MixedPhysicalSite.withMaterialPhases]
          refine ⟨⟨V, hvo, hhere, ?_, ?_⟩⟩
          · exact (hsecondδ.reg.mono (show V ⊆ hsecondδ.window from inter_subset_left)).congr_of_mem
              (fun _ hy => hsame hy) hhere
          · change site.δ ^ k * ‖iteratedFDerivWithin ℝ k supplied V z‖ ≤ epsAt * hpow * size
            rw [hsame.iteratedFDerivWithin (𝕜 := ℝ) k hhere]
            exact hsecondδ.restrict_bound hvo hhere)
  -- 7. Arbitrary-order `N : ℕ` native velocity jets on Band 0 (zero `N`-loss in `h`-exponent!).
  refine Exists.intro raw (And.intro hActEq (And.intro hLosses.1 (And.intro hLosses.2.1
    (And.intro hLosses.2.2.1 (And.intro hLosses.2.2.2
      (Exists.intro src (Exists.intro cover (And.intro hCntEq (And.intro hLossEq
        (And.intro hLossLe (And.intro hLayout (And.intro rfl (And.intro (fun _ => rfl)
          (And.intro (Exists.intro mean₀ (fun _ _ => rfl)) (And.intro hVel ?_)))))))))))))))
  intro N
  have hArb :=
    E₀.charged_sitewise_native_velocities_on_buffer R order p N sheets slots scalar fixed band₀
      site.small step₀ hstep₀ w hd₀LeW hBumps site.smallScale (fun i => hCount i.val)
      (fun i => (hRoomsAt i.val).1) quote.«λ» valueFee hLamPos (fun i => (hRoomsAt i.val).2.1)
      (hAdmits (blockExponent stage) band₀) atoms hAtomCount other later
  let coverN := hArb.choose
  have hArbSpec := hArb.choose_spec
  let srcN := hArbSpec.2.2.choose
  have hSrcSpec := hArbSpec.2.2.choose_spec
  exact Exists.intro coverN (And.intro hArbSpec.1 (And.intro hArbSpec.2.1
    (Exists.intro srcN (And.intro hSrcSpec.1 (fun a => (hSrcSpec.2 a).2.2.2.2.2.2)))))

end Band0Stage0


end CriticalEmbedding.Feedback.Neon2Band0Stage0Closure
