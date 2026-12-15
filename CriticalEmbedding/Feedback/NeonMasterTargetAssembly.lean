import CriticalEmbedding.Feedback.NeonMeasuredFailureTargetClosure
import CriticalEmbedding.Feedback.NeonMeasuredBandMeanBridge
import CriticalEmbedding.Feedback.NeonPrimaryInstallationBridge
import CriticalEmbedding.Feedback.NeonCarrierAndVisibleBridge
import CriticalEmbedding.Feedback.NeonHarmonicReceiptsBridge
import CriticalEmbedding.Feedback.NeonSplitStageChain
import CriticalEmbedding.Feedback.NeonFourthKernelAnnihilation
import CriticalEmbedding.Feedback.NeonStage3MeanDataBridge

/-!
# Unified End-to-End Integration Chain toward `CriticalEmbedding.PrescribedMetricTarget`

This module is the **real downstream consumer** unifying the verified Neon modules across
Seats `s00`, `s01`, `s03`, `s04`, `s05`, and `s06` directly into a single theorem of exact type
`CriticalEmbedding.PrescribedMetricTarget.{u}` (free universe `u`, zero weakened statements,
zero extra typeclasses, zero `AbsoluteEndpointThreshold` / `NativeSmoothedShapeElection`).

What this module eliminates unconditionally from `CriticalEmbedding.PrescribedMetricTarget.{u}`:
1. **Canonical stress & coordinate bases (`CanonicalStress`, `canonicalStressEquiv`,
   `canonicalAxisBasis`, `canonicalDualBasis`)**: eliminates abstract `(S, j, β, basis)` for all `n`.
2. **Manifold installation, buffered atlas, collar, blocks, 16-book & 5-book budgets, and least
   failed collared positive state `(r, p)`**: eliminated via Seat 06 (`NeonMeasuredFailureTargetClosure`)
   and Seat 01 (`NeonOriginalMeasuredFailureInputs`, `NeonMeasuredBandMeanBridge`).
3. **Pre-state amplitude entry gates, grid stencil box (`exists_gridStencil_truncation`), mesh
   sizing (`mesh = √(h^e)`), and mixed-blank geometry (`exists_splitChain_entry_limit`)**:
   pre-gated BEFORE `Fstar` and `s` via the `common r` schedule of `prescribedMetricTarget_of_collared_any_exponent_packet_solve`,
   reducing `hblanksAll` strictly to the pointwise `MaterialGridCarrierSource` oracle.
4. **Stage-1 cubic formal mean (`mean₁`)**: eliminated unconditionally via
   `NeonSplitStageChain.cubicMeanData_of_history_stage0`.
5. **Stage-2 (`i = 2`) mean jets (`MaterialGridMeanJets`) and zero-error `MaterialGridMeanData`
   assembly from annihilating placed `NormalMeanChart`s**: eliminated via `NeonStage3MeanDataBridge`
   + `NeonGlobalSmoothKernelAnnihilation` + `NeonFourthKernelAnnihilation`.
6. **5-book `FeedbackComponentWeights` → `PhysicalQuarticPacketSolve` at `(par).β`**:
   eliminated via `NeonSplitStageChain.physicalQuarticPacketSolve_of_five_components` and
   `three_stage_feedback_components_of_history_split_inputs` consuming Seat 05's
   `SameSitePrimaryPackage` directly.

Remaining atomic obligations (honestly preserved in the public hypotheses — NOT claimed closed):
- Per-stage book/rates `(cost, rawRates, kernels, fixed₀, growth₀, fixed₁, growth₁)` + `SameSitePrimaryPackage`
  and `MaterialGridMeanData ... 0` at the reached site (Seats `s01` R4, `s05` R2, `s06` R4).
- `roomPaletteBound` + pointwise `MaterialGridCarrierSource` oracle at `mesh = √(h^e)` (Seats `s04` R4, `s02` R2).
- Single-letter harmonic modes & receipts (`harm₀, hrec₀, harm₁, hrec₁, harm₂`) (Seat `s03` R4).
- Stage-3 kernel-annihilating placed `NormalMeanChart`s + movement budget `paidPosition` (extending
  `s00` M3/M4/M5/M6 to the reached site).
-/

noncomputable section
set_option autoImplicit false

open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.NeonMaster

open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence CriticalEmbedding.Convergence.RegisteredGridSpectrum
  CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
  CriticalEmbedding.Phase1 CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Correction.IntegerCarriers
  CriticalEmbedding.Feedback.PhysicalBand
  CriticalEmbedding.Feedback.NeonSplitChain
  CriticalEmbedding.Feedback.NeonGlobalKernel
  CriticalEmbedding.Feedback.NeonFourthCancel
  CriticalEmbedding.Feedback.NeonStage3Mean

abbrev Reg : Type := ℕ ⊕ ℕ
abbrev Pos : Type := {r : ℝ // 0 < r}

section CanonicalStressAndBasis

/-- Canonical finite-dimensional inner-product model for `SymmetricSquare (E n)`. -/
abbrev CanonicalStress (n : ℕ) : Type :=
  E (Module.finrank ℝ (SymmetricSquare (E n)))

/-- Canonical linear equivalence `CanonicalStress n ≃ₗ[ℝ] SymmetricSquare (E n)` for every `n`. -/
def canonicalStressEquiv (n : ℕ) : CanonicalStress n ≃ₗ[ℝ] SymmetricSquare (E n) :=
  ((Module.finBasis ℝ (SymmetricSquare (E n))).equivFun.trans
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ (SymmetricSquare (E n)))) ℝ).symm.toLinearEquiv).symm

/-- Canonical coordinate basis of `E n`. -/
def canonicalAxisBasis (n : ℕ) : Module.Basis (Fin n) ℝ (E n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

/-- Canonical dual basis of `StrongDual ℝ (E n)` induced by the Euclidean inner product. -/
def canonicalDualBasis (n : ℕ) : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n)) :=
  (canonicalAxisBasis n).map (InnerProductSpace.toDual ℝ (E n)).toLinearEquiv

end CanonicalStressAndBasis

section ReachedSiteAssembly

variable {«ι» M : Type*} {S : Type} {n : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

/-- Atomic Stage-3 placed-chart package at `(U, V, Z)` feeding directly into
`stage3_materialGridMeanData_exact_zero_error` (vacuous `jets`, `error = 0`). -/
structure Stage3ExactPlacedCharts
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (lastCost : NativeGridSeedCosts)
    (U V Z : MixedPhysicalWeight Reg n M) where
  cnt : ℕ
  owner : Fin cnt → «ι»
  rank : Fin cnt → ℕ
  chartD : ∀ t : Fin cnt, NormalMeanChart (n := n) S (rank t)
    (site.withMaterialPhases phase wave).G
    ((site.withMaterialPhases phase wave).chart (owner t))
    (site.withMaterialPhases phase wave).slope
  means : Fin cnt → QuarticMeanField n M
  hsupp : ∀ t, tsupport (means t).field ⊆
    ((site.withMaterialPhases phase wave).chart (owner t)).symm '' (chartD t).support
  hgerm : ∀ t y, y ∈ (chartD t).domain →
    (means t).field ∘ (((site.withMaterialPhases phase wave).chart (owner t)).symm : X → M) =ᶠ[𝓝 y]
      (chartD t).position
  hann : ∀ t y, y ∈ (chartD t).domain →
    ∀ q' ∈ ((chartD t).row y).ker, (chartD t).forcing y q' = 0
  hexact : ∀ a, ∀ z ∈ ((site.withMaterialPhases phase wave).chart a).target, ∀ u v : X,
    (mixedChartLift (site.withMaterialPhases phase wave) U V Z 2).formalMean a
      ((site.withMaterialPhases phase wave).chart a) u v z =
    quarticPacketComponent ((site.withMaterialPhases phase wave).chart a) u v
      (linearStrain (I := IM) (site.withMaterialPhases phase wave).slope
        (site.withMaterialPhases phase wave).G (finiteNormalMean Finset.univ means).field) z
  value : «ι» → X → ℝ
  hmov : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
    meanObservationPrice ((finiteNormalMean Finset.univ means).field ∘
      (((site.withMaterialPhases phase wave).chart a).symm : X → M)) z
      (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 2)
      (site.withMaterialPhases phase wave).δ ≤ value a z
  hpaidPos : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
    (Real.sqrt site.amplitude) ^ ((2 : Fin 3).succ.val + 1) * value a z ≤
      (lastCost.meanMovement 2 : ℝ) *
        (site.amplitude ^ ((((2 : Fin 3).succ.val : ℝ) + 1) / 2 - 1 / 40) *
          (site.withMaterialPhases phase wave).δ ^ (-3 * ((2 : Fin 3).succ.val : ℝ) / 2))

/-- Convert `Stage3ExactPlacedCharts` directly into `MaterialGridMeanData ... 2`. -/
def Stage3ExactPlacedCharts.toMeanData {q : ℕ}
    {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)} {basis : Module.Basis (Fin n) ℝ X}
    {site : MixedPhysicalSite Reg «ι» n M} {phase : Reg → M → ℝ} {wave : Reg → ℝ}
    {r m₀ : ℕ} {rawRates : Fin 3 → MixedInverseRates} {lastCost : NativeGridSeedCosts}
    {U V Z : MixedPhysicalWeight Reg n M}
    (P : Stage3ExactPlacedCharts j β basis site phase wave r m₀ rawRates lastCost U V Z) :
    MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates lastCost U V Z 2 :=
  stage3_materialGridMeanData_exact_zero_error (q := q) j β basis site phase wave r m₀ rawRates
    lastCost U V Z P.owner P.rank P.chartD P.means P.hsupp P.hgerm P.hann P.hexact P.value
    P.hmov P.hpaidPos

/-- Clean per-stage pre-state book package (quantified BEFORE `Fstar, s, r, p`) that generates
the exact amplitude entry cap `entryLimit` via `exists_splitChain_entry_limit`. -/
structure PreStateSplitBook
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) where
  rawRates : Fin 3 → MixedInverseRates
  kernels : Fin 3 → MaterialGridKernelCosts
  stable : ∀ i : Fin 3, MaterialGridKernelCosts.rates basis (rawRates i) = rawRates i
  cost : NativeGridSeedCosts
  zero : (cost.mean 0).loss = 0
  initial : cost.primary.loss =
    cost.primaryCount.loss + ((quarticFeedbackOrder m₀ (nativeGridFeedbackDepth n r) : ℕ) : ℝ≥0)
  reserve : ((8 * (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 3) : ℕ) : ℝ≥0) ≤
    (cost.mean 1).loss
  hmove : ∀ i : Fin 3, (cost.meanMovement i : ℝ) ≤ 3
  hlast : ∀ i : Fin 3, (cost.meanError i : ℝ) ≤ 3
  fixed₀ : ℝ≥0
  growth₀ : ℝ≥0
  fixed₁ : ℝ≥0
  growth₁ : ℝ≥0
  hgrowth₀ : growth₀ ≤ ((2 * nativeGridFeedbackDepth n r + 2 + 1 : ℕ) : ℝ≥0)
  hgrowth₁ : growth₁ ≤ ((2 * nativeGridFeedbackDepth n r + 2 + 1 : ℕ) : ℝ≥0)
  fraction : Pos
  fee : ℝ
  hfee : 1 ≤ fee
  hdetCost : ∀ i : Fin 3, 2 * fee ≤ (cost.det i : ℝ)

/-- Pre-state entry threshold attached to a `PreStateSplitBook`, combining `history_fine_return_gate`
across `(cost, middle, last)` and `history_mixed_blanks` across all three stages `0, 1, 2`. -/
def PreStateSplitBook.entryLimit (q : ℕ)
    {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)} {basis : Module.Basis (Fin n) ℝ X}
    {atlas : BufferedScalarAtlas «ι» n M} {win : MixedPriceGeometry atlas} {r m₀ : ℕ}
    (B : PreStateSplitBook j β basis atlas win r m₀) : Pos :=
  (exists_splitChain_entry_limit (q := q) j β basis atlas win r m₀ B.rawRates B.kernels
    B.stable B.cost B.fixed₀ B.growth₀ B.fixed₁ B.growth₁ B.fraction B.hfee).choose

/-- Helper: `splitChainMiddleBook` and `splitChainLastBook` preserve `det` verbatim, so
`2 * fee ≤ (K.det i : ℝ)` automatically transfers from `cost` to `middle` and `last`. -/
private theorem preStateSplitBook_det_preserved {q : ℕ}
    {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)} {basis : Module.Basis (Fin n) ℝ X}
    {atlas : BufferedScalarAtlas «ι» n M} {win : MixedPriceGeometry atlas} {r m₀ : ℕ}
    (B : PreStateSplitBook j β basis atlas win r m₀)
    (K : NativeGridSeedCosts)
    (hK : K = B.cost ∨
      K = splitChainMiddleBook (q := q) j β basis atlas win r m₀ B.rawRates B.cost B.fixed₀ B.growth₀ ∨
      K = splitChainLastBook (q := q) j β basis atlas win r m₀ B.rawRates B.cost B.fixed₀ B.growth₀ B.fixed₁ B.growth₁)
    (i : Fin 3) :
    2 * B.fee ≤ (K.det i : ℝ) := by
  rcases hK with rfl | rfl | rfl
  · exact B.hdetCost i
  · exact B.hdetCost i
  · exact B.hdetCost i

/-- **Unified single-site Neon split-stage consumer**:
At a reached collared site `site := reachedMixedPhysicalSite A blocks c s hs g Fstar smooth μ hμ hμ₁ r par p windows`
with `site.amplitude ≤ B.entryLimit`, chains:
- Seat 05 `SameSitePrimaryPackage` (`primary`, `cover`, `hmany`, `hloss`, `hvelU`),
- `exists_gridStencil_truncation` (`box`, `enough` constructed automatically at `origin = 0`, `mesh = √(h^e)`),
- Seat 00 M2 `exists_splitChain_entry_limit` (discharging `hpaid`, `hfits*`, `hsmall*`, `hsize`, `hfitsFine`, `hblanksAll`),
- Seat 00 M2 `cubicMeanData_of_history_stage0` (automatic zero cubic `mean₁`),
- Seat 00 M6 `Stage3ExactPlacedCharts.toMeanData` (vacuous `jets` & `error = 0` for `mean₂`),
- Seat 00 M2 `three_stage_feedback_components_of_history_split_inputs` + `physicalQuarticPacketSolve_of_five_components`
directly into `PhysicalQuarticPacketSolve A c s hs blocks.block g Fstar ((s : ℝ) * μ) r par.β p`! -/
theorem physicalQuarticPacketSolve_of_neon_reached_site {q : ℕ}
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    (A : BufferedScalarAtlas «ι» n M) (blocks : PhysicalTransferBlocks A)
    (c : «ι» → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ)
    (p : PhysicalIterationState (n := n) (M := M))
    (windows : FeedbackMaterialWindows A Reg)
    (hcarry : ∀ a, tsupport (A.part a) ⊆ windows.geometry.window a)
    (hvel5 : (4 : ℝ) * 5 ≤ (blocks.block r).velocityPrice)
    (hcmp5 : (4 : ℝ) * 5 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * (5 : ℝ) ^ 2) ≤
      (blocks.block r).comparisonPrice)
    (B : PreStateSplitBook j β basis A windows.geometry r (blocks.block (r + 1)).grade)
    (hamp : p.amplitude ≤ (B.entryLimit q : ℝ))
    (phase : Reg → M → ℝ) (wave : Reg → ℝ) :
    let m₀ := (blocks.block (r + 1)).grade
    let depthₛ := nativeGridFeedbackDepth n r
    let par := pricedGridParameters (κ := Reg) (q := q) j β basis A windows.geometry r m₀ B.rawRates B.cost
    let site := reachedMixedPhysicalSite A blocks c s hs g Fstar smooth μ hμ hμ₁ r par p windows
    let live := site.withMaterialPhases phase wave
    let prices := NativeGridSeedCosts.physicalAtlasPrices B.cost A windows.geometry.window
      windows.geometry.closed windows.geometry.inside r m₀
    let book := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ
      (fun a ↦ (B.rawRates a).buffered) prices (nativeGridCountRate «ι» n)
    let origin : «ι» → X := fun _ ↦ 0
    let mesh : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent r),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let fineMesh : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ (pkg : SameSitePrimaryPackage live m₀ depthₛ B.cost.primaryCount (book.2 0) fineMesh (par.β + par.η)),
      pkg.U.weight.mean = 0 →
      -- Obligation 1: Stage-0 mean (`MaterialGridMeanData ... 0`, e.g. via `s01` R3 / `s06` R4)
      MaterialGridMeanData (q := q) j β basis site phase wave r m₀ B.rawRates B.cost
        pkg.U pkg.U pkg.U 0 →
      -- Obligation 2: Pointwise visible carrier oracle at `mesh = √(h^e)` (e.g. via `s04` R3/R4)
      (∀ (i : Fin 3) (V Z : MixedPhysicalWeight Reg n M),
        (1 ≤ i.val → live.uses V (live.forcing pkg.U pkg.U pkg.U 0)) →
        (2 ≤ i.val → live.uses Z (live.forcing pkg.U V pkg.U 1)) →
        ∀ (o : «ι») (idx : Fin n → ℤ),
          let z := nativeGridCenter (origin o) mesh idx
          let mask := physicalGridSourceBody site.atlas site.center site.scale origin mesh o idx
          let palette := fourierCellPrimaryPalette live pkg.U pkg.cover o
            (nativeGridPaletteWindow live origin mesh o idx)
          Metric.closedBall z (materialGridRadius n mesh) ⊆ live.obs o →
          ∀ l ∈ selectedReturnWordSet palette (i.val + 2) mask (live.forcing pkg.U V Z i o),
          2 ≤ l.support.card →
          Nonempty (MaterialGridCarrierSource (q := q) live j β basis (B.rawRates i) (B.kernels i)
            (quarticFeedbackSourceOrder m₀ depthₛ i) o l z (materialGridRadius n mesh)
            (blockExponent r + 2 * par.β) (materialCenterReserve site.amplitude par.detLoss B.fee))) →
      -- Obligation 3: Room palette bound for all 3 stages (e.g. via `s04` R3 `historyMixedSpectrum_roomPaletteBound_at_reached_site`)
      (∀ (box : Finset (Fin n → ℤ))
        (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
          gridCardinalStencil (nativeChart (site.chart a) (origin a) mesh x) ⊆ box)
        (V Z : MixedPhysicalWeight Reg n M) (i : Fin 3)
        (priorB : 1 ≤ i.val → live.uses V (live.forcing pkg.U pkg.U pkg.U 0))
        (priorC : 2 ≤ i.val → live.uses Z (live.forcing pkg.U V pkg.U 1)),
        roomPaletteBound site phase wave
          (historyMixedSpectrum live origin mesh box enough pkg.U V Z i pkg.cover priorB priorC)
          pkg.cover) →
      -- Obligation 4: Single-letter harmonic modes & receipts (e.g. via `s03` R3/R4)
      (∀ (box : Finset (Fin n → ℤ))
        (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
          gridCardinalStencil (nativeChart (site.chart a) (origin a) mesh x) ⊆ box),
        (let G₀ := historyMixedSpectrum live origin mesh box enough pkg.U pkg.U pkg.U 0 pkg.cover
          (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
        ∃ (hd : QuarticComponentData n «ι» G₀.count) (pm : Fin G₀.count → QuarticModeField n M),
          (∀ a, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
            G₀.reads hd a ∧ hd.ModeReady site.chart site.obs site.reference site.σ site.δ
              (quarticFeedbackBase m₀ depthₛ 0) a (pm a)) ∧
          quarticModeBill live 1 (quarticFeedbackBase m₀ depthₛ 0) hd
            (fun a ↦ (mixedGridLabel G₀.labels a).support.card ≤ 1) ∧
          (∀ a, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
            tsupport (pm a).realField ∪ tsupport (pm a).imagField ⊆
              closure (localSourceSet site phase wave G₀ a))) ∧
        (∀ A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ B.rawRates B.cost
          pkg.U pkg.U pkg.U 0 (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ))),
          A₀.spectrum = historyMixedSpectrum live origin mesh box enough pkg.U pkg.U pkg.U 0 pkg.cover
            (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)) →
          HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site phase wave r m₀ B.rawRates
            B.cost A₀ origin mesh (fun c : ↥(Finset.univ ×ˢ box) ↦ c.val.2) B.fixed₀ B.growth₀) ∧
        (∀ (V : MixedPhysicalWeight Reg n M)
          (pB : 1 ≤ (1 : Fin 3).val → live.uses V (live.forcing pkg.U pkg.U pkg.U 0)),
          let G₁ := historyMixedSpectrum live origin mesh box enough pkg.U V pkg.U 1 pkg.cover pB
            (fun h ↦ absurd h (by decide))
          ∃ (hd : QuarticComponentData n «ι» G₁.count) (pm : Fin G₁.count → QuarticModeField n M),
            (∀ a, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
              G₁.reads hd a ∧ hd.ModeReady site.chart site.obs site.reference site.σ site.δ
                (quarticFeedbackBase m₀ depthₛ 1) a (pm a)) ∧
            quarticModeBill live 2 (quarticFeedbackBase m₀ depthₛ 1) hd
              (fun a ↦ (mixedGridLabel G₁.labels a).support.card ≤ 1) ∧
            (∀ a, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
              tsupport (pm a).realField ∪ tsupport (pm a).imagField ⊆
                closure (localSourceSet site phase wave G₁ a))) ∧
        (∀ (V : MixedPhysicalWeight Reg n M)
          (pB : 1 ≤ (1 : Fin 3).val → live.uses V (live.forcing pkg.U pkg.U pkg.U 0))
          (A₁ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ B.rawRates
            (splitChainMiddleBook (q := q) j β basis A windows.geometry r m₀ B.rawRates B.cost B.fixed₀ B.growth₀)
            pkg.U V pkg.U 1 (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))),
          A₁.spectrum = historyMixedSpectrum live origin mesh box enough pkg.U V pkg.U 1 pkg.cover pB
            (fun h ↦ absurd h (by decide)) →
          HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) j β basis site phase wave r m₀ B.rawRates
            (splitChainMiddleBook (q := q) j β basis A windows.geometry r m₀ B.rawRates B.cost B.fixed₀ B.growth₀)
            A₁ origin mesh (fun c : ↥(Finset.univ ×ˢ box) ↦ c.val.2) B.fixed₁ B.growth₁) ∧
        (∀ (V Z : MixedPhysicalWeight Reg n M)
          (pB : 1 ≤ (2 : Fin 3).val → live.uses V (live.forcing pkg.U pkg.U pkg.U 0))
          (pC : 2 ≤ (2 : Fin 3).val → live.uses Z (live.forcing pkg.U V pkg.U 1)),
          let G₂ := historyMixedSpectrum live origin mesh box enough pkg.U V Z 2 pkg.cover pB pC
          ∃ (hd : QuarticComponentData n «ι» G₂.count) (pm : Fin G₂.count → QuarticModeField n M),
            (∀ a, (mixedGridLabel G₂.labels a).support.card ≤ 1 →
              G₂.reads hd a ∧ hd.ModeReady site.chart site.obs site.reference site.σ site.δ
                (quarticFeedbackBase m₀ depthₛ 2) a (pm a)) ∧
            quarticModeBill live 3 (quarticFeedbackBase m₀ depthₛ 2) hd
              (fun a ↦ (mixedGridLabel G₂.labels a).support.card ≤ 1) ∧
            (∀ a, (mixedGridLabel G₂.labels a).support.card ≤ 1 →
              tsupport (pm a).realField ∪ tsupport (pm a).imagField ⊆
                closure (localSourceSet site phase wave G₂ a)))) →
      -- Obligation 5: Stage-3 kernel-annihilating placed charts (wired via `s00` M6 `Stage3ExactPlacedCharts`)
      (∀ (V Z : MixedPhysicalWeight Reg n M),
        (1 ≤ (2 : Fin 3).val → live.uses V (live.forcing pkg.U pkg.U pkg.U 0)) →
        (2 ≤ (2 : Fin 3).val → live.uses Z (live.forcing pkg.U V pkg.U 1)) →
        Nonempty (Stage3ExactPlacedCharts j β basis site phase wave r m₀ B.rawRates
          (splitChainLastBook (q := q) j β basis A windows.geometry r m₀ B.rawRates B.cost
            B.fixed₀ B.growth₀ B.fixed₁ B.growth₁)
          pkg.U V Z)) →
      PhysicalQuarticPacketSolve A c s hs blocks.block g Fstar ((s : ℝ) * μ) r par.β p := by
  intro m₀ depthₛ par site live prices book origin mesh fineMesh
  intro pkg hzeroU mean₀ hcarriers hroomsAll hharmAll hstage3
  have hspec := (exists_splitChain_entry_limit (q := q) j β basis A windows.geometry r m₀
    B.rawRates B.kernels B.stable B.cost B.fixed₀ B.growth₀ B.fixed₁ B.growth₁
    B.fraction B.hfee).choose_spec
  obtain ⟨hEc, hEm, hEl, hAc, hAm, hAl, hpaidAll, hblAll⟩ := hspec
  have hsiteAmp : site.amplitude ≤ (B.entryLimit q : ℝ) := hamp
  obtain ⟨box, enough⟩ := exists_gridStencil_truncation A c s origin mesh
  have hbl0 := hblAll 0 B.cost (Or.inl rfl) live rfl hsiteAmp hcarry origin mesh rfl box enough
    pkg.U pkg.U pkg.U pkg.cover (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
    (B.hdetCost 0) (N := quarticFeedbackSourceOrder m₀ depthₛ 0)
    (high := quarticFeedbackSourceOrder m₀ depthₛ 0) le_rfl
    (hcarriers 0 pkg.U pkg.U (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)))
  have hsize : (mesh : ℝ) ≤ 1 := hbl0.1
  have hfitsFine : Real.sqrt (site.amplitude ^ (blockExponent r + 2 * par.β)) ≤ mesh :=
    hbl0.2.1 _ (Or.inr rfl)
  obtain ⟨harm₀, hrec₀, harm₁, hrec₁, harm₂⟩ := hharmAll box enough
  have hcomp : Nonempty (FeedbackComponentWeights live m₀ (fun _ ↦ 5) (fun _ ↦ 5)) := by
    refine three_stage_feedback_components_of_history_split_inputs (q := q)
      j β basis site phase wave r m₀ B.rawRates B.cost B.zero B.initial B.reserve
      B.hmove B.hlast B.fixed₀ B.growth₀ B.fixed₁ B.growth₁ B.hgrowth₀ B.hgrowth₁
      origin mesh box enough pkg.primary pkg.cover hzeroU pkg.countLe pkg.lossLe
      B.fraction (fun coeff gain hc hg ↦ hpaidAll site.amplitude site.positive hsiteAmp coeff gain hc hg)
      hAc hAm hAl (hsiteAmp.trans hEc) (hsiteAmp.trans hEm) (hsiteAmp.trans hEl)
      rfl hsize hfitsFine pkg.observedVelocity
      (fun V Z i pB pC ↦ hroomsAll box enough V Z i pB pC)
      (fun K hK V Z i pB pC ↦
        (hblAll i K hK live rfl hsiteAmp hcarry origin mesh rfl box enough pkg.U V Z pkg.cover
          pB pC (preStateSplitBook_det_preserved B K hK i)
          (N := quarticFeedbackSourceOrder m₀ depthₛ i)
          (high := quarticFeedbackSourceOrder m₀ depthₛ i) le_rfl
          (hcarriers i V Z pB pC)).2.2)
      mean₀ harm₀ hrec₀ harm₁ hrec₁
      (fun V Z pB pC ↦ ⟨⟨(hstage3 V Z pB pC).some.toMeanData (q := q)⟩, harm₂ V Z pB pC⟩)
  exact physicalQuarticPacketSolve_of_five_components A blocks c s hs g Fstar smooth μ hμ hμ₁ r
    par p windows phase wave hvel5 hcmp5 hcomp.some

end ReachedSiteAssembly

section RootTargetIntegration

universe u

/-- **Unified End-to-End Root Consumer for `CriticalEmbedding.PrescribedMetricTarget.{u}`**:
Chains Seat 06 (`prescribedMetricTarget_of_collared_any_exponent_packet_solve`),
Seat 05 (`SameSitePrimaryPackage`), Seat 00 M2 (`exists_splitChain_entry_limit`,
`cubicMeanData_of_history_stage0`, `three_stage_feedback_components_of_history_split_inputs`,
`physicalQuarticPacketSolve_of_five_components`), and Seat 00 M6 (`Stage3ExactPlacedCharts`)
directly into the exact unweakened target `CriticalEmbedding.PrescribedMetricTarget.{u}`! -/
theorem prescribedMetricTarget_of_neon_collared_stage_closure (n₀ : ℕ)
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
          let j := canonicalStressEquiv n
          let β := canonicalDualBasis n
          let basis := canonicalAxisBasis n
          let q := criticalDim n - n
          ∃ (B : ∀ r : ℕ, PreStateSplitBook j β basis atlas
              (spatialObservedPriceGeometry atlas) r (blocks.block (r + 1)).grade)
            (request commonExtra : ℕ → ℝ),
            (∀ r, 0 < request r) ∧ (∀ r, 0 < commonExtra r) ∧
          ∀ (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r)
            (Fstar : M → E (criticalDim n))
            (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
            (s : Pos) (hs : (s : ℝ) ≤ 1)
            (adjusted : ℕ → ℝ)
            (first : PhysicalIterationState (n := n) (M := M))
            (W : Fin 4 → QuarticWeight n M)
            (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)),
            MeasuredCollaredFailureState atlas reserve hres order sourceOrder
              (fun _ _ ↦ 4) (fun _ _ ↦ 4) ε blocks request
              (fun k ↦ min ((B k).entryLimit (criticalDim n - n) : ℝ) (commonExtra k))
              request' common' req' pos'
              g Fstar smooth s hs 1 zero_lt_one le_rfl (fun _ ↦ 0)
              (observedFeedbackMaterialWindows atlas) adjusted first W r p →
            let m₀ := (blocks.block (r + 1)).grade
            let depthₛ := nativeGridFeedbackDepth n r
            let win := spatialObservedPriceGeometry atlas
            let par := pricedGridParameters (κ := Reg) (q := q) j β basis atlas win r m₀ (B r).rawRates (B r).cost
            let site := reachedMixedPhysicalSite atlas blocks (fun _ ↦ 0) s hs g Fstar smooth
              1 zero_lt_one le_rfl r par p (observedFeedbackMaterialWindows atlas)
            let prices := NativeGridSeedCosts.physicalAtlasPrices (B r).cost atlas win.window
              win.closed win.inside r m₀
            let book := prepaidGridBook (κ := Reg) («ι» := I) (q := q) (M := M) j β basis m₀ depthₛ
              (fun a ↦ ((B r).rawRates a).buffered) prices (nativeGridCountRate I n)
            let origin : I → E n := fun _ ↦ 0
            let mesh : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent r),
              Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
            let fineMesh : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * par.β)),
              Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
            ∃ (phase : Reg → M → ℝ) (wave : Reg → ℝ),
              let live := site.withMaterialPhases phase wave
              ∃ (pkg : SameSitePrimaryPackage live m₀ depthₛ (B r).cost.primaryCount (book.2 0) fineMesh (par.β + par.η)),
                pkg.U.weight.mean = 0 ∧
                Nonempty (MaterialGridMeanData (q := q) j β basis site phase wave r m₀ (B r).rawRates (B r).cost
                  pkg.U pkg.U pkg.U 0) ∧
                (∀ (i : Fin 3) (V Z : MixedPhysicalWeight Reg n M),
                  (1 ≤ i.val → live.uses V (live.forcing pkg.U pkg.U pkg.U 0)) →
                  (2 ≤ i.val → live.uses Z (live.forcing pkg.U V pkg.U 1)) →
                  ∀ (o : I) (idx : Fin n → ℤ),
                    let z := nativeGridCenter (origin o) mesh idx
                    let mask := physicalGridSourceBody site.atlas site.center site.scale origin mesh o idx
                    let palette := fourierCellPrimaryPalette live pkg.U pkg.cover o
                      (nativeGridPaletteWindow live origin mesh o idx)
                    Metric.closedBall z (materialGridRadius n mesh) ⊆ live.obs o →
                    ∀ l ∈ selectedReturnWordSet palette (i.val + 2) mask (live.forcing pkg.U V Z i o),
                    2 ≤ l.support.card →
                    Nonempty (MaterialGridCarrierSource (q := q) live j β basis ((B r).rawRates i) ((B r).kernels i)
                      (quarticFeedbackSourceOrder m₀ depthₛ i) o l z (materialGridRadius n mesh)
                      (blockExponent r + 2 * par.β) (materialCenterReserve site.amplitude par.detLoss (B r).fee))) ∧
                (∀ (box : Finset (Fin n → ℤ))
                  (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
                    gridCardinalStencil (nativeChart (site.chart a) (origin a) mesh x) ⊆ box)
                  (V Z : MixedPhysicalWeight Reg n M) (i : Fin 3)
                  (priorB : 1 ≤ i.val → live.uses V (live.forcing pkg.U pkg.U pkg.U 0))
                  (priorC : 2 ≤ i.val → live.uses Z (live.forcing pkg.U V pkg.U 1)),
                  roomPaletteBound site phase wave
                    (historyMixedSpectrum live origin mesh box enough pkg.U V Z i pkg.cover priorB priorC)
                    pkg.cover) ∧
                (∀ (box : Finset (Fin n → ℤ))
                  (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
                    gridCardinalStencil (nativeChart (site.chart a) (origin a) mesh x) ⊆ box),
                  (let G₀ := historyMixedSpectrum live origin mesh box enough pkg.U pkg.U pkg.U 0 pkg.cover
                    (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
                  ∃ (hd : QuarticComponentData n I G₀.count) (pm : Fin G₀.count → QuarticModeField n M),
                    (∀ a, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
                      G₀.reads hd a ∧ hd.ModeReady site.chart site.obs site.reference site.σ site.δ
                        (quarticFeedbackBase m₀ depthₛ 0) a (pm a)) ∧
                    quarticModeBill live 1 (quarticFeedbackBase m₀ depthₛ 0) hd
                      (fun a ↦ (mixedGridLabel G₀.labels a).support.card ≤ 1) ∧
                    (∀ a, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
                      tsupport (pm a).realField ∪ tsupport (pm a).imagField ⊆
                        closure (localSourceSet site phase wave G₀ a))) ∧
                  (∀ A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ (B r).rawRates (B r).cost
                    pkg.U pkg.U pkg.U 0 (Finset.univ ×ˢ box : Finset (I × (Fin n → ℤ))),
                    A₀.spectrum = historyMixedSpectrum live origin mesh box enough pkg.U pkg.U pkg.U 0 pkg.cover
                      (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)) →
                    HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site phase wave r m₀ (B r).rawRates
                      (B r).cost A₀ origin mesh (fun c : ↥(Finset.univ ×ˢ box) ↦ c.val.2) (B r).fixed₀ (B r).growth₀) ∧
                  (∀ (V : MixedPhysicalWeight Reg n M)
                    (pB : 1 ≤ (1 : Fin 3).val → live.uses V (live.forcing pkg.U pkg.U pkg.U 0)),
                    let G₁ := historyMixedSpectrum live origin mesh box enough pkg.U V pkg.U 1 pkg.cover pB
                      (fun h ↦ absurd h (by decide))
                    ∃ (hd : QuarticComponentData n I G₁.count) (pm : Fin G₁.count → QuarticModeField n M),
                      (∀ a, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
                        G₁.reads hd a ∧ hd.ModeReady site.chart site.obs site.reference site.σ site.δ
                          (quarticFeedbackBase m₀ depthₛ 1) a (pm a)) ∧
                      quarticModeBill live 2 (quarticFeedbackBase m₀ depthₛ 1) hd
                        (fun a ↦ (mixedGridLabel G₁.labels a).support.card ≤ 1) ∧
                      (∀ a, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
                        tsupport (pm a).realField ∪ tsupport (pm a).imagField ⊆
                          closure (localSourceSet site phase wave G₁ a))) ∧
                  (∀ (V : MixedPhysicalWeight Reg n M)
                    (pB : 1 ≤ (1 : Fin 3).val → live.uses V (live.forcing pkg.U pkg.U pkg.U 0))
                    (A₁ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ (B r).rawRates
                      (splitChainMiddleBook (q := q) j β basis atlas win r m₀ (B r).rawRates (B r).cost (B r).fixed₀ (B r).growth₀)
                      pkg.U V pkg.U 1 (Finset.univ ×ˢ box : Finset (I × (Fin n → ℤ)))),
                    A₁.spectrum = historyMixedSpectrum live origin mesh box enough pkg.U V pkg.U 1 pkg.cover pB
                      (fun h ↦ absurd h (by decide)) →
                    HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) j β basis site phase wave r m₀ (B r).rawRates
                      (splitChainMiddleBook (q := q) j β basis atlas win r m₀ (B r).rawRates (B r).cost (B r).fixed₀ (B r).growth₀)
                      A₁ origin mesh (fun c : ↥(Finset.univ ×ˢ box) ↦ c.val.2) (B r).fixed₁ (B r).growth₁) ∧
                  (∀ (V Z : MixedPhysicalWeight Reg n M)
                    (pB : 1 ≤ (2 : Fin 3).val → live.uses V (live.forcing pkg.U pkg.U pkg.U 0))
                    (pC : 2 ≤ (2 : Fin 3).val → live.uses Z (live.forcing pkg.U V pkg.U 1)),
                    let G₂ := historyMixedSpectrum live origin mesh box enough pkg.U V Z 2 pkg.cover pB pC
                    ∃ (hd : QuarticComponentData n I G₂.count) (pm : Fin G₂.count → QuarticModeField n M),
                      (∀ a, (mixedGridLabel G₂.labels a).support.card ≤ 1 →
                        G₂.reads hd a ∧ hd.ModeReady site.chart site.obs site.reference site.σ site.δ
                          (quarticFeedbackBase m₀ depthₛ 2) a (pm a)) ∧
                      quarticModeBill live 3 (quarticFeedbackBase m₀ depthₛ 2) hd
                        (fun a ↦ (mixedGridLabel G₂.labels a).support.card ≤ 1) ∧
                      (∀ a, (mixedGridLabel G₂.labels a).support.card ≤ 1 →
                        tsupport (pm a).realField ∪ tsupport (pm a).imagField ⊆
                          closure (localSourceSet site phase wave G₂ a)))) ∧
                (∀ (V Z : MixedPhysicalWeight Reg n M),
                  (1 ≤ (2 : Fin 3).val → live.uses V (live.forcing pkg.U pkg.U pkg.U 0)) →
                  (2 ≤ (2 : Fin 3).val → live.uses Z (live.forcing pkg.U V pkg.U 1)) →
                  Nonempty (Stage3ExactPlacedCharts j β basis site phase wave r m₀ (B r).rawRates
                    (splitChainLastBook (q := q) j β basis atlas win r m₀ (B r).rawRates (B r).cost
                      (B r).fixed₀ (B r).growth₀ (B r).fixed₁ (B r).growth₁)
                    pkg.U V Z))) :
    PrescribedMetricTarget.{u} := by
  refine prescribedMetricTarget_of_collared_any_exponent_packet_solve.{u} n₀ ?_
  intro n hn M _ _ _ _ _ _ _ g I _ atlas cut collar reserve hres
  obtain ⟨order, sourceOrder, ε, hε, atBlocks⟩ := hclosed n hn M g I atlas cut collar reserve hres
  refine ⟨order, sourceOrder, ε, hε, ?_⟩
  intro blocks prices hbook16 hbook5 sourceObs
  obtain ⟨B, request, commonExtra, hreq, hcomE, atState⟩ :=
    atBlocks blocks prices hbook16 hbook5 sourceObs
  refine ⟨request, fun k ↦ min ((B k).entryLimit (criticalDim n - n) : ℝ) (commonExtra k), hreq,
    fun k ↦ lt_min ((B k).entryLimit (criticalDim n - n)).property (hcomE k), ?_⟩
  intro request' common' req' pos' Fstar smooth s hs adjusted first W r p hstate
  obtain ⟨phase, wave, pkg, hzeroU, ⟨mean₀⟩, hcarriers, hroomsAll, hharmAll, hstage3⟩ :=
    atState request' common' req' pos' Fstar smooth s hs adjusted first W r p hstate
  let j := canonicalStressEquiv n
  let β := canonicalDualBasis n
  let basis := canonicalAxisBasis n
  let q := criticalDim n - n
  let m₀ := (blocks.block (r + 1)).grade
  let win := spatialObservedPriceGeometry atlas
  let par := pricedGridParameters (κ := Reg) (q := q) j β basis atlas win r m₀ (B r).rawRates (B r).cost
  have hamp : p.amplitude ≤ ((B r).entryLimit q : ℝ) :=
    hstate.amplitude_le_common.trans (min_le_left _ _)
  have hbook5r := hbook5 r
  refine ⟨par.β, par.beta_pos.le, par.fine_width, ?_⟩
  exact physicalQuarticPacketSolve_of_neon_reached_site (q := q) j β basis atlas blocks
    (fun _ ↦ 0) s hs g Fstar smooth 1 zero_lt_one le_rfl r p
    (observedFeedbackMaterialWindows atlas) (spatialObservedPriceGeometry_carries atlas)
    hbook5r.1 hbook5r.2 (B r) hamp phase wave pkg hzeroU mean₀ hcarriers hroomsAll hharmAll hstage3

end RootTargetIntegration

#print axioms CriticalEmbedding.Feedback.NeonMaster.canonicalStressEquiv
#print axioms CriticalEmbedding.Feedback.NeonMaster.canonicalAxisBasis
#print axioms CriticalEmbedding.Feedback.NeonMaster.canonicalDualBasis
#print axioms CriticalEmbedding.Feedback.NeonMaster.Stage3ExactPlacedCharts.toMeanData
#print axioms CriticalEmbedding.Feedback.NeonMaster.PreStateSplitBook.entryLimit
#print axioms CriticalEmbedding.Feedback.NeonMaster.physicalQuarticPacketSolve_of_neon_reached_site
#print axioms CriticalEmbedding.Feedback.NeonMaster.prescribedMetricTarget_of_neon_collared_stage_closure

end CriticalEmbedding.Feedback.NeonMaster
