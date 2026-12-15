import CriticalEmbedding.Feedback.HistoryCompleteSplit
import CriticalEmbedding.Feedback.HistoryMixedBlanks
import CriticalEmbedding.Feedback.HistoryFineReturnRead
import CriticalEmbedding.Feedback.HistoryFineReturnTables
import CriticalEmbedding.Feedback.HistoryFineReturnGate
import CriticalEmbedding.Feedback.HistoryFineReturnGrowth
import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly

/-!
# End-to-end 3-stage `RegisteredSplitStage` chain on the physical history grid

This module wires together the verified history-grid leaves on `origin/main` into a
parameter-stripped, quantifier-order-clean 3-stage assembly targeting
`FeedbackComponentWeights` and `PhysicalQuarticPacketSolve`:

1. **Deterministic pre-state book upgrades (`splitChainExtra`, `splitChainMiddleBook`,
   `splitChainLastBook`)**: compute the exact stage-0 and stage-1 harmonic-upgraded
   `NativeGridSeedCosts` books before observing the state or installation, preserving
   `pricedGridParameters`, all loss invariants (`history_fine_return_loss`), and earlier
   velocity budgets.
2. **Unified pre-state amplitude entry gate (`exists_splitChain_entry_limit`)**: combines
   `history_fine_return_gate` (across `cost`, `middle`, `last`) and `history_mixed_blanks`
   (across stages `0, 1, 2`) into a single pre-state threshold `limit : Pos`.
3. **Automatic cubic (`i = 1`) zero formal-mean elimination (`cubicMeanData_of_history_stage0`)**:
   any stage-0 `RegisteredSplitStage` on `historyMixedSpectrum` automatically supplies
   `MaterialGridMeanData ... U A₀.output Z 1` with `count = 0` via `selectedQuadratic_cubicMeanData`
   whenever `U.weight.mean = 0`.
4. **Single-stage solver (`history_stage_step_of_blanks`)**: eliminates all grid
   partition, overlap, mask, box, mesh-size, and mixed-blank (`∃ geometry`) obligations via
   `history_mixed_spectrum` + `history_complete_split`, returning `A : RegisteredSplitStage`
   with `A.spectrum = G`, `(live).uses A.output ...`, and `HistoryFineReceipts ... A`.
5. **Automatic cross-stage velocity propagation (`history_stage_velocity_upgrade`)**: chains
   `history_fine_return_read` + `history_fine_return_book` + `history_fine_return_loss` to
   deliver `observedVelocityWindow A.output` at the exact upgraded book rate for all later stages.
6. **End-to-end 3-stage assembly (`three_stage_feedback_components_of_history_split_inputs` and
   `physicalQuarticPacketSolve_of_five_components`)**: composes stages `0 → 1 → 2` into
   `FeedbackComponentWeights live m (fun _ ↦ 5) (fun _ ↦ 5)` and directly into
   `PhysicalQuarticPacketSolve` at `(par).β` using `5`-book bounds.
-/

noncomputable section
set_option quotPrecheck false

open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.NeonSplitChain

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback.PhysicalBand

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section BookArithmetic

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
  (r m : ℕ) (raw : Fin 3 → MixedInverseRates)
local notation "X" => CriticalEmbedding.E n

/-- The exact harmonic-rate count factor at stage `t` on `cost`. -/
def splitChainHarmonicCount (cost : NativeGridSeedCosts) : ForcingSeedRate :=
  let prices := cost.physicalAtlasPrices atlas win.window win.closed win.inside r m
  historyFineCellRate «ι» n prices.primaryCount

/-- The exact harmonic single-mode rate at stage `t : Fin 2` on `cost`. -/
def splitChainHarmonicRate (cost : NativeGridSeedCosts) (t : Fin 2)
    (fixed growth : ℝ≥0) : ForcingSeedRate :=
  let depth := nativeGridFeedbackDepth n r
  let rates := fun a : Fin 3 ↦ (raw a).buffered
  let prices := cost.physicalAtlasPrices atlas win.window win.closed win.inside r m
  let cuts := nativeGridCountRate «ι» n
  let book := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M)
    j β basis m depth rates prices cuts
  let src := (book.1 t.castSucc).positiveRate
  let grade := quarticFeedbackBase m depth t.castSucc
  historyFineSingleRate src grade fixed growth

/-- Exact nonnegative chart-tariff upgrade coefficient added to `cost.mean t`. -/
def splitChainExtra (cost : NativeGridSeedCosts) (t : Fin 2)
    (fixed growth : ℝ≥0) : ℝ≥0 :=
  let prices := cost.physicalAtlasPrices atlas win.window win.closed win.inside r m
  let cnt := splitChainHarmonicCount atlas win r m cost
  let rate := splitChainHarmonicRate (q := q) j β basis atlas win r m raw cost t fixed growth
  prices.chart t * (cnt.times rate).coefficient

/-- Stage-1 (`middle`) upgraded seed cost book, determined strictly before the installation. -/
def splitChainMiddleBook (cost : NativeGridSeedCosts) (fixed₀ growth₀ : ℝ≥0) :
    NativeGridSeedCosts :=
  historyFineReturnBook cost 0
    (splitChainExtra (q := q) j β basis atlas win r m raw cost 0 fixed₀ growth₀)

/-- Stage-2 (`last`) upgraded seed cost book, determined strictly before the installation. -/
def splitChainLastBook (cost : NativeGridSeedCosts) (fixed₀ growth₀ fixed₁ growth₁ : ℝ≥0) :
    NativeGridSeedCosts :=
  let middle := splitChainMiddleBook (q := q) j β basis atlas win r m raw cost fixed₀ growth₀
  historyFineReturnBook middle 1
    (splitChainExtra (q := q) j β basis atlas win r m raw middle 1 fixed₁ growth₁)

private theorem harmonic_loss_le_of_growth_bound
    (cost : NativeGridSeedCosts)
    (zero : (cost.mean 0).loss = 0)
    (initial : cost.primary.loss =
      cost.primaryCount.loss + ((quarticFeedbackOrder m (nativeGridFeedbackDepth n r) : ℕ) : ℝ≥0))
    (reserve : ((8 * (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 3) : ℕ) : ℝ≥0) ≤
      (cost.mean 1).loss)
    (t : Fin 2) (fixed growth : ℝ≥0)
    (hgrowth : growth ≤ ((2 * nativeGridFeedbackDepth n r + 2 + 1 : ℕ) : ℝ≥0)) :
    let depth := nativeGridFeedbackDepth n r
    let rates := fun a : Fin 3 ↦ (raw a).buffered
    let prices := cost.physicalAtlasPrices atlas win.window win.closed win.inside r m
    let cuts := nativeGridCountRate «ι» n
    let book := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis m depth rates prices cuts
    let word := (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (rates t.castSucc) (quarticFeedbackBase m depth t.castSucc) depth
      (prices.det t.castSucc)).2
    let src := (book.1 t.castSucc).positiveRate
    let many := mixedActiveSeedRate (t.val + 2) prices.primaryCount (ForcingSeedRate.fixed cuts)
      (src.times word)
    let cnt := splitChainHarmonicCount atlas win r m cost
    let rate := splitChainHarmonicRate (q := q) j β basis atlas win r m raw cost t fixed growth
    (cnt.times rate).loss ≤ max (cost.mean t).loss many.loss := by
  intro depth rates prices cuts book word src many cnt rate
  have hloss := history_fine_return_loss (q := q) j β basis atlas win r m raw cost
    zero initial reserve t (s := 2 * nativeGridFeedbackDepth n r + 2) le_rfl
  dsimp only [depth, rates, prices, cuts, book, word, src, many, cnt, rate] at hloss ⊢
  have hcnt : cnt.loss = prices.primaryCount.loss := by
    change 0 + prices.primaryCount.loss = prices.primaryCount.loss
    exact zero_add _
  have hrate : rate.loss = src.loss + growth := rfl
  have hprod : (cnt.times rate).loss = prices.primaryCount.loss + (src.loss + growth) := by
    change cnt.loss + rate.loss = _
    rw [hcnt, hrate]
  rw [hprod]
  have hloss' :
      prices.primaryCount.loss + (src.loss + ((2 * nativeGridFeedbackDepth n r + 2 + 1 : ℕ) : ℝ≥0)) ≤
        max (cost.mean t).loss many.loss := hloss
  calc
    prices.primaryCount.loss + (src.loss + growth)
      ≤ prices.primaryCount.loss + (src.loss + ((2 * nativeGridFeedbackDepth n r + 2 + 1 : ℕ) : ℝ≥0)) := by
        gcongr
    _ ≤ max (cost.mean t).loss many.loss := hloss'

/-- Upgrading `cost` at stage `t` preserves `pricedGridParameters`, preserves all prior velocity
books, and identifies the new outgoing velocity book `(book raised).2 t.succ` with the exact
harmonic-plus-mixed fee of `history_fine_return_read`. -/
theorem splitChain_book_upgrade_spec
    (cost : NativeGridSeedCosts)
    (zero : (cost.mean 0).loss = 0)
    (initial : cost.primary.loss =
      cost.primaryCount.loss + ((quarticFeedbackOrder m (nativeGridFeedbackDepth n r) : ℕ) : ℝ≥0))
    (reserve : ((8 * (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 3) : ℕ) : ℝ≥0) ≤
      (cost.mean 1).loss)
    (t : Fin 2) (fixed growth : ℝ≥0)
    (hgrowth : growth ≤ ((2 * nativeGridFeedbackDepth n r + 2 + 1 : ℕ) : ℝ≥0)) :
    let depth := nativeGridFeedbackDepth n r
    let rates := fun a : Fin 3 ↦ (raw a).buffered
    let prices := cost.physicalAtlasPrices atlas win.window win.closed win.inside r m
    let cuts := nativeGridCountRate «ι» n
    let book := fun K : NativeGridSeedCosts ↦
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M)
        j β basis m depth rates (K.physicalAtlasPrices atlas win.window win.closed win.inside r m) cuts
    let par := fun K : NativeGridSeedCosts ↦
      pricedGridParameters (κ := Reg) (q := q) j β basis atlas win r m raw K
    let word := (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (rates t.castSucc) (quarticFeedbackBase m depth t.castSucc) depth
      (prices.det t.castSucc)).2
    let src := ((book cost).1 t.castSucc).positiveRate
    let many := mixedActiveSeedRate (t.val + 2) prices.primaryCount (ForcingSeedRate.fixed cuts)
      (src.times word)
    let cnt := splitChainHarmonicCount atlas win r m cost
    let rate := splitChainHarmonicRate (q := q) j β basis atlas win r m raw cost t fixed growth
    let fee := (cost.mean t).plus ((ForcingSeedRate.fixed (prices.chart t)).times ((cnt.times rate).plus many))
    let raised := historyFineReturnBook cost t
      (splitChainExtra (q := q) j β basis atlas win r m raw cost t fixed growth)
    par raised = par cost ∧
    (∀ a, a < t.succ → (book raised).2 a = (book cost).2 a) ∧
    (book raised).1 t.castSucc = (book cost).1 t.castSucc ∧
    (book raised).2 t.succ = fee ∧
    (raised.mean 0).loss = 0 ∧
    raised.primary.loss =
      raised.primaryCount.loss + ((quarticFeedbackOrder m depth : ℕ) : ℝ≥0) ∧
    ((8 * (quarticFeedbackBase m depth 0 + 3) : ℕ) : ℝ≥0) ≤ (raised.mean 1).loss := by
  intro depth rates prices cuts book par word src many cnt rate fee raised
  have hbook := history_fine_return_book (q := q) j β basis atlas win r m raw cost t cnt rate
  have hloss := harmonic_loss_le_of_growth_bound (q := q) j β basis atlas win r m raw cost
    zero initial reserve t fixed growth hgrowth
  refine ⟨hbook.1, hbook.2.1, hbook.2.2.1, hbook.2.2.2 hloss, ?_, ?_, ?_⟩
  · fin_cases t <;> simpa only [raised, historyFineReturnBook, Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq] using zero
  · exact initial
  · fin_cases t <;> simpa only [raised, historyFineReturnBook, Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq] using reserve

/-- Pre-state entry threshold unifying `history_fine_return_gate` across `(cost, middle, last)`
and `history_mixed_blanks` across all three stages `0, 1, 2`. Quantified strictly BEFORE the
installed map, scale, state, primary weight, phase table, and grid box. -/
theorem exists_splitChain_entry_limit
    (kernels : Fin 3 → MaterialGridKernelCosts)
    (stable : ∀ i : Fin 3, MaterialGridKernelCosts.rates basis (raw i) = raw i)
    (cost : NativeGridSeedCosts)
    (fixed₀ growth₀ fixed₁ growth₁ : ℝ≥0)
    (fraction : Pos) {fee : ℝ} (hfee : 1 ≤ fee) :
    let middle := splitChainMiddleBook (q := q) j β basis atlas win r m raw cost fixed₀ growth₀
    let last := splitChainLastBook (q := q) j β basis atlas win r m raw cost fixed₀ growth₀ fixed₁ growth₁
    let par := pricedGridParameters (κ := Reg) (q := q) j β basis atlas win r m raw cost
    let amount := historyFineWeightQuote (q := q) j β basis atlas win r m raw
    let entry := fun K ↦ pricedGridAmplitudeCap (κ := Reg) (q := q)
      j β basis atlas win r m raw K fraction
    let cap := max 1 (max (amount cost) (max (amount middle) (amount last)))
    ∃ limit : Pos,
      (limit : ℝ) ≤ entry cost ∧ (limit : ℝ) ≤ entry middle ∧ (limit : ℝ) ≤ entry last ∧
      amount cost ≤ cap ∧ amount middle ≤ cap ∧ amount last ≤ cap ∧
      (∀ h : ℝ, 0 < h → h ≤ limit →
        ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * h ^ gain ≤ 1) ∧
      (∀ (i : Fin 3) (K : NativeGridSeedCosts),
        (K = cost ∨ K = middle ∨ K = last) →
        ∀ site : MixedPhysicalSite Reg «ι» n M,
          site.atlas = atlas → site.amplitude ≤ (limit : ℝ) →
          (∀ a, tsupport (site.atlas.part a) ⊆ site.window a) →
          let h := site.amplitude
          let e := blockExponent r
          ∀ (origin : «ι» → X) (mesh : Pos), (mesh : ℝ) = Real.sqrt (h ^ e) →
          ∀ (box : Finset (Fin n → ℤ))
            (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
              gridCardinalStencil (nativeChart (site.chart a) (origin a) mesh x) ⊆ box)
            (U V Z : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover site U)
            (priorB : 1 ≤ i.val → site.uses V (site.forcing U U U 0))
            (priorC : 2 ≤ i.val → site.uses Z (site.forcing U V U 1)),
          2 * fee ≤ (K.det i : ℝ) →
          let G := historyMixedSpectrum site origin mesh box enough U V Z i cover priorB priorC
          let Cut := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
          let label := mixedGridLabel G.labels
          let cell := mixedGridCell G.labels
          let own := fun a ↦ G.origin (cell a)
          ∀ {N high : ℕ}, N ≤ high →
          (∀ (o : «ι») (idx : Fin n → ℤ),
            let z := nativeGridCenter (origin o) mesh idx
            let mask := physicalGridSourceBody site.atlas site.center site.scale origin mesh o idx
            let palette := fourierCellPrimaryPalette site U cover o
              (nativeGridPaletteWindow site origin mesh o idx)
            closedBall z (materialGridRadius n mesh) ⊆ site.obs o →
            ∀ l ∈ selectedReturnWordSet palette (i.val + 2) mask (site.forcing U V Z i o),
            2 ≤ l.support.card →
            Nonempty (MaterialGridCarrierSource (q := q) site j β basis (raw i) (kernels i) high o l z
              (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss fee))) →
          (mesh : ℝ) ≤ 1 ∧ (∀ x : ℝ, x = e ∨ x = e + 2 * par.β → Real.sqrt (h ^ x) ≤ mesh) ∧
          ((∀ a, (label a).support.card ≤ 1) ∨
            ∃ shape : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q,
              ∀ a, 2 ≤ (label a).support.card →
                let W := mixedGridWord site G.labels G.origin shape a
                (raw i).buffered.words j β basis ({W.blank with seed := 1})
                  (site.chart (own a)) site.G site.slope h N ∧
                W.domain ∩ tsupport (fun y ↦ G.partition (cell a) ((site.chart (own a)).symm y)) ⊆ W.outerBody ∧
                G.body (cell a) ⊆ W.domain ∧
                (site.chart (own a)).symm '' W.outerBody ⊆ site.window (own a) ∧
                W.exponent = e + 2 * par.β ∧
                h ^ par.detLoss ≤ (K.buffered.det i : ℝ) * W.determinant ∧
                W.samples = G.body (cell a))) := by
  intro middle last par amount entry cap
  let uOne : Pos := ⟨1, one_pos⟩
  obtain ⟨limGate, hEc, hEm, hEl, hAc, hAm, hAl, hGate⟩ :=
    history_fine_return_gate (q := q) j β basis atlas win r m raw cost middle last fraction uOne
  have hbl := fun (i : Fin 3) (K : NativeGridSeedCosts) ↦
    history_mixed_blanks (q := q) (stage := r) j β basis atlas par (raw i) (kernels i)
      (stable i) K hfee
  let lim0 := min (hbl 0 cost).choose (min (hbl 0 middle).choose (hbl 0 last).choose)
  let lim1 := min (hbl 1 cost).choose (min (hbl 1 middle).choose (hbl 1 last).choose)
  let lim2 := min (hbl 2 cost).choose (min (hbl 2 middle).choose (hbl 2 last).choose)
  let lim : Pos := ⟨min (limGate : ℝ) (min (lim0 : ℝ) (min (lim1 : ℝ) (lim2 : ℝ))), by
    have h0 : 0 < (lim0 : ℝ) := lt_min (hbl 0 cost).choose.property
      (lt_min (hbl 0 middle).choose.property (hbl 0 last).choose.property)
    have h1 : 0 < (lim1 : ℝ) := lt_min (hbl 1 cost).choose.property
      (lt_min (hbl 1 middle).choose.property (hbl 1 last).choose.property)
    have h2 : 0 < (lim2 : ℝ) := lt_min (hbl 2 cost).choose.property
      (lt_min (hbl 2 middle).choose.property (hbl 2 last).choose.property)
    exact lt_min limGate.property (lt_min h0 (lt_min h1 h2))⟩
  have hleGate : (lim : ℝ) ≤ (limGate : ℝ) := min_le_left _ _
  have hleBl (i : Fin 3) (K : NativeGridSeedCosts) (hK : K = cost ∨ K = middle ∨ K = last) :
      (lim : ℝ) ≤ ((hbl i K).choose : ℝ) := by
    have htail : (lim : ℝ) ≤ min (lim0 : ℝ) (min (lim1 : ℝ) (lim2 : ℝ)) := min_le_right _ _
    fin_cases i
    · have hi : (lim : ℝ) ≤ (lim0 : ℝ) := htail.trans (min_le_left _ _)
      rcases hK with rfl | rfl | rfl
      · exact hi.trans (min_le_left _ _)
      · exact hi.trans ((min_le_right _ _).trans (min_le_left _ _))
      · exact hi.trans ((min_le_right _ _).trans (min_le_right _ _))
    · have hi : (lim : ℝ) ≤ (lim1 : ℝ) := htail.trans ((min_le_right _ _).trans (min_le_left _ _))
      rcases hK with rfl | rfl | rfl
      · exact hi.trans (min_le_left _ _)
      · exact hi.trans ((min_le_right _ _).trans (min_le_left _ _))
      · exact hi.trans ((min_le_right _ _).trans (min_le_right _ _))
    · have hi : (lim : ℝ) ≤ (lim2 : ℝ) := htail.trans ((min_le_right _ _).trans (min_le_right _ _))
      rcases hK with rfl | rfl | rfl
      · exact hi.trans (min_le_left _ _)
      · exact hi.trans ((min_le_right _ _).trans (min_le_left _ _))
      · exact hi.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨lim, hleGate.trans hEc, hleGate.trans hEm, hleGate.trans hEl, hAc, hAm, hAl, ?_, ?_⟩
  · intro h hp hle
    exact hGate h hp (hle.trans hleGate)
  · intro i K hK site hA hle hcarry
    dsimp only
    intro origin mesh hmesh box enough U V Z cover priorB priorC hdet N high hN hsup
    exact (hbl i K).choose_spec site hA (hle.trans (hleBl i K hK)) hcarry origin mesh hmesh box enough
      U V Z i cover priorB priorC hdet hN hsup

end BookArithmetic

section SiteChain

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (site : MixedPhysicalSite Reg «ι» n M)
  (phase : Reg → M → ℝ) (wave : Reg → ℝ)
  (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
local notation "X" => CriticalEmbedding.E n

local notation "live" => site.withMaterialPhases phase wave
local notation "winₛ" => (⟨site.window, site.closed, site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "depthₛ" => nativeGridFeedbackDepth n r
local notation "ratesₛ" => (fun a : Fin 3 ↦ (rawRates a).buffered)
local notation "cutsₛ" => nativeGridCountRate «ι» n
local notation:max "pricesₛ" K:arg =>
  (NativeGridSeedCosts.physicalAtlasPrices K site.atlas site.window site.closed site.inside r m₀)
local notation:max "bookₛ" K:arg =>
  (prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesₛ K) cutsₛ)
local notation:max "parₛ" K:arg =>
  (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas winₛ r m₀ rawRates K)

/-- **Automatic cubic (`i = 1`) zero formal-mean elimination.**
Any stage-0 `RegisteredSplitStage` whose spectrum is `historyMixedSpectrum` automatically yields
`MaterialGridMeanData ... U A₀.output Z 1` with `count = 0` whenever `U.weight.mean = 0`. -/
def cubicMeanData_of_history_stage0
    {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
    (cost middle : NativeGridSeedCosts)
    (U Z : MixedPhysicalWeight Reg n M)
    (cover : MixedPrimaryCover (live) U) (hzero : U.weight.mean = 0)
    (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost
      U U U 0 Cut) :
    MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates middle
      U A₀.output Z 1 := by
  refine selectedQuadratic_cubicMeanData (q := q) j β basis site phase wave r m₀ rawRates middle
    U A₀.output Z cover hzero ?_
  intro a
  have hmem : mixedGridLabel A₀.spectrum.labels a ∈ A₀.spectrum.labels (mixedGridCell A₀.spectrum.labels a) :=
    (mixedGridIndex A₀.spectrum.labels a).2.property
  refine ⟨A₀.spectrum.origin (mixedGridCell A₀.spectrum.labels a),
    A₀.spectrum.palette (mixedGridCell A₀.spectrum.labels a),
    A₀.spectrum.body (mixedGridCell A₀.spectrum.labels a), ?_⟩
  change mixedGridLabel A₀.spectrum.labels a ∈
    selectedReturnWordSet (A₀.spectrum.palette (mixedGridCell A₀.spectrum.labels a)) 2
      (A₀.spectrum.body (mixedGridCell A₀.spectrum.labels a))
      ((live).forcing U U U 0 (A₀.spectrum.origin (mixedGridCell A₀.spectrum.labels a)))
  exact hmem

/-- Single-stage history split step: combines `history_mixed_spectrum` + `history_mixed_blanks`
output + `history_complete_split`, eliminating ALL grid-partition, mask, overlap, and mixed-word
blank obligations. Returns `A : RegisteredSplitStage` together with `uses` and
`HistoryFineReceipts`. -/
theorem history_stage_step_of_blanks
    (cost : NativeGridSeedCosts)
    (origin : «ι» → X) (mesh : Pos) (box : Finset (Fin n → ℤ))
    (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (origin a) mesh x) ⊆ box)
    (U V Z : MixedPhysicalWeight Reg n M) (i : Fin 3)
    (cover : MixedPrimaryCover (live) U)
    (priorB : 1 ≤ i.val → (live).uses V ((live).forcing U U U 0))
    (priorC : 2 ≤ i.val → (live).uses Z ((live).forcing U V U 1))
    (mean : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates cost U V Z i)
    (hmove : (cost.meanMovement i : ℝ) ≤ 3) (hlast : (cost.meanError i : ℝ) ≤ 3)
    (harm : QuarticComponentData n «ι»
      (historyMixedSpectrum (live) origin mesh box enough U V Z i cover priorB priorC).count)
    (pmode : Fin (historyMixedSpectrum (live) origin mesh box enough U V Z i cover priorB priorC).count →
      QuarticModeField n M)
    (hsingle : ∀ a,
      (mixedGridLabel (historyMixedSpectrum (live) origin mesh box enough U V Z i cover priorB priorC).labels a).support.card ≤ 1 →
      (historyMixedSpectrum (live) origin mesh box enough U V Z i cover priorB priorC).reads harm a ∧
      harm.ModeReady site.chart site.obs site.reference site.σ site.δ
        (quarticFeedbackBase m₀ depthₛ i) a (pmode a))
    (hone : quarticModeBill (live) i.succ (quarticFeedbackBase m₀ depthₛ i) harm
      (fun a ↦ (mixedGridLabel
        (historyMixedSpectrum (live) origin mesh box enough U V Z i cover priorB priorC).labels a).support.card ≤ 1))
    (hsupp : ∀ a,
      (mixedGridLabel (historyMixedSpectrum (live) origin mesh box enough U V Z i cover priorB priorC).labels a).support.card ≤ 1 →
      tsupport (pmode a).realField ∪ tsupport (pmode a).imagField ⊆
        closure (localSourceSet site phase wave
          (historyMixedSpectrum (live) origin mesh box enough U V Z i cover priorB priorC) a))
    (hmany : cover.countRate ≤ cost.primaryCount.coefficient)
    (hloss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) * ((parₛ cost).β + (parₛ cost).η))
    {cap : ℝ}
    (hpaid : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1)
    (hfits : historyFineWeightQuote (q := q) j β basis site.atlas winₛ r m₀ rawRates cost ≤ cap)
    (hwidth : site.exponent = blockExponent r + 2 * (parₛ cost).β)
    (fraction : Pos)
    (hsmall : site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q)
      j β basis site.atlas winₛ r m₀ rawRates cost fraction)
    (hsize : (mesh : ℝ) ≤ 1)
    (hfitsFine : Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ cost).β)) ≤ mesh)
    (hblanks :
      let G := historyMixedSpectrum (live) origin mesh box enough U V Z i cover priorB priorC
      let Cut := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
      let keep := fun a : Fin G.count ↦ 2 ≤ (mixedGridLabel G.labels a).support.card
      (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q, ∀ a, keep a →
        let W := mixedGridWord (live) G.labels G.origin geometry a
        let maskAt := fun y : X ↦ G.partition (mixedGridCell G.labels a)
          (((live).chart (G.origin (mixedGridCell G.labels a))).symm y)
        (ratesₛ i).words j β basis ({W.blank with seed := 1})
          (site.chart W.source) site.G site.slope site.amplitude
          (quarticFeedbackSourceOrder m₀ depthₛ i) ∧
        W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
        G.body (mixedGridCell G.labels a) ⊆ W.domain ∧
        (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
        W.exponent = blockExponent r + 2 * (parₛ cost).β ∧
        site.amplitude ^ (parₛ cost).detLoss ≤ (cost.buffered.det i : ℝ) * W.determinant ∧
        W.samples = G.body (mixedGridCell G.labels a))
    (hvelU : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow U a (quarticFeedbackSourceOrder m₀ depthₛ i)
        ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ cost).β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ((bookₛ cost).2 0) ((parₛ cost).β + (parₛ cost).η) 0 z)
    (hvelV : 1 ≤ i.val → ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow V a (quarticFeedbackSourceOrder m₀ depthₛ i)
        ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ cost).β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ((bookₛ cost).2 1) ((parₛ cost).β + (parₛ cost).η) 1 z)
    (hvelZ : 2 ≤ i.val → ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow Z a (quarticFeedbackSourceOrder m₀ depthₛ i)
        ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ cost).β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ((bookₛ cost).2 2) ((parₛ cost).β + (parₛ cost).η) 2 z) :
    let G := historyMixedSpectrum (live) origin mesh box enough U V Z i cover priorB priorC
    let Cut := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
    ∃ A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z i Cut,
      A.spectrum = G ∧
      A.mean = mean ∧
      A.output.hasLetterOrder (i.val + 2) ∧
      (live).uses A.output ((live).forcing U V Z i) ∧
      HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A := by
  intro G Cut
  have hsp := history_mixed_spectrum (live) origin mesh box enough U V Z i cover priorB priorC
  obtain ⟨A, hAspec, hAmean, hAord, _, hAuses, _, _, hAreceipts⟩ :=
    history_complete_split (q := q) j β basis site phase wave G r m₀ rawRates cost
      mean hmove hlast harm pmode hsingle hone cover (Or.inl ⟨priorB, priorC⟩)
      hmany hloss (cap := cap) (u := 1) le_rfl hpaid hfits hwidth fraction hsmall
      hsp.2.1 origin mesh (fun c ↦ c.val.2)
      (fun c ↦ (hsp.2.2 c).2.1) (fun c ↦ (hsp.2.2 c).2.2.1)
      hsize hfitsFine hblanks hvelU hvelV hvelZ
  exact ⟨A, hAspec, hAmean, hAord, hAuses hsupp, hAreceipts⟩

/-- Automatic cross-stage velocity-window propagation: upgrades `cost` to `raised` at stage
`t : Fin 2` and transfers `HistoryFineReceipts` + `HistoryHarmonicReceipts` into
`observedVelocityWindow A.output` at the exact upgraded book rate `(bookₛ raised).2 t.succ`
for every later stage `k > t.castSucc`. -/
theorem history_stage_velocity_upgrade
    (cost : NativeGridSeedCosts)
    (zero : (cost.mean 0).loss = 0)
    (initial : cost.primary.loss =
      cost.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0))
    (reserve : ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (cost.mean 1).loss)
    (t : Fin 2) (fixed growth : ℝ≥0)
    (hgrowth : growth ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (origin : «ι» → X) (mesh : Pos) (box : Finset (Fin n → ℤ))
    (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (origin a) mesh x) ⊆ box)
    (U V Z : MixedPhysicalWeight Reg n M)
    (cover : MixedPrimaryCover (live) U)
    (priorB : 1 ≤ t.castSucc.val → (live).uses V ((live).forcing U U U 0))
    (priorC : 2 ≤ t.castSucc.val → (live).uses Z ((live).forcing U V U 1))
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost
      U V Z t.castSucc (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ))))
    (hspec : A.spectrum =
      historyMixedSpectrum (live) origin mesh box enough U V Z t.castSucc cover priorB priorC)
    (hfine : HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A)
    (hrooms : roomPaletteBound site phase wave A.spectrum cover)
    (hmany : cover.countRate ≤ cost.primaryCount.coefficient)
    (hloss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) * ((parₛ cost).β + (parₛ cost).η))
    (hwidth : site.exponent = blockExponent r + 2 * (parₛ cost).β)
    (hharm : HistoryHarmonicReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A
      origin mesh (fun c : ↥(Finset.univ ×ˢ box) ↦ c.val.2) fixed growth) :
    let raised := historyFineReturnBook cost t
      (splitChainExtra (q := q) j β basis site.atlas winₛ r m₀ rawRates cost t fixed growth)
    let fineMesh : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ raised).β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    parₛ raised = parₛ cost ∧
    (∀ a, a < t.succ → (bookₛ raised).2 a = (bookₛ cost).2 a) ∧
    ∀ k : Fin 3, t.castSucc < k → ∀ b z, z ∈ site.obs b →
      (live).observedVelocityWindow A.output b (quarticFeedbackSourceOrder m₀ depthₛ k)
        fineMesh ((bookₛ raised).2 t.succ) ((parₛ raised).β + (parₛ raised).η) (t.val + 1) z := by
  intro raised fineMesh
  have hup := splitChain_book_upgrade_spec (q := q) j β basis site.atlas winₛ r m₀ rawRates
    cost zero initial reserve t fixed growth hgrowth
  have hsp := history_mixed_spectrum (live) origin mesh box enough U V Z t.castSucc cover priorB priorC
  have hread := history_fine_return_read (q := q) j β basis site phase wave r m₀ rawRates cost A
    hfine cover hrooms
    (by rw [hspec]; exact hsp.2.1)
    hmany hloss origin mesh (fun c ↦ c.val.2)
    (by rw [hspec]; exact hsp.1)
    (by rw [hspec]; exact fun c ↦ (hsp.2.2 c).1)
    hwidth fixed growth hharm
  refine ⟨hup.1, hup.2.1, ?_⟩
  intro k hk b z hz
  have hwin := hread k hk b z hz
  have hpar : parₛ raised = parₛ cost := hup.1
  have hbook : (bookₛ raised).2 t.succ =
      (cost.mean t).plus ((ForcingSeedRate.fixed ((pricesₛ cost).chart t)).times
        (((splitChainHarmonicCount site.atlas winₛ r m₀ cost).times
          (splitChainHarmonicRate (q := q) j β basis site.atlas winₛ r m₀ rawRates cost t fixed growth)).plus
          (mixedActiveSeedRate (t.val + 2) (pricesₛ cost).primaryCount (ForcingSeedRate.fixed cutsₛ)
            (((bookₛ cost).1 t.castSucc).positiveRate.times
              (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M)
                j β basis (ratesₛ t.castSucc) (quarticFeedbackBase m₀ depthₛ t.castSucc) depthₛ
                ((pricesₛ cost).det t.castSucc)).2)))) := hup.2.2.2.1
  rw [hbook]
  dsimp only [splitChainHarmonicCount, splitChainHarmonicRate]
  simpa only [fineMesh, hpar] using hwin

/-- **End-to-end 3-stage `FeedbackComponentWeights` assembly on the history grid.**
Composes stage 0 (`cost`), stage 1 (`middle`, with automatic zero cubic mean!), and stage 2
(`last`), discharging all grid geometry, mixed-blank words, cubic formal mean, and cross-stage
velocity-window propagation automatically. -/
theorem three_stage_feedback_components_of_history_split_inputs
    (cost : NativeGridSeedCosts)
    (zero : (cost.mean 0).loss = 0)
    (initial : cost.primary.loss =
      cost.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0))
    (reserve : ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (cost.mean 1).loss)
    (hmove : ∀ i : Fin 3, (cost.meanMovement i : ℝ) ≤ 3)
    (hlast : ∀ i : Fin 3, (cost.meanError i : ℝ) ≤ 3)
    (fixed₀ growth₀ fixed₁ growth₁ : ℝ≥0)
    (hgrowth₀ : growth₀ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (hgrowth₁ : growth₁ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (origin : «ι» → X) (mesh : Pos) (box : Finset (Fin n → ℤ))
    (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (origin a) mesh x) ⊆ box)
    (primary : PrimaryFeedbackComponents (live) m₀ 1 1)
    (cover : MixedPrimaryCover (live) primary.selected)
    (hzeroU : primary.selected.weight.mean = 0)
    (hmany : cover.countRate ≤ cost.primaryCount.coefficient)
    (hloss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) * ((parₛ cost).β + (parₛ cost).η))
    {cap : ℝ} (fraction : Pos)
    (hpaid : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1)
    (hfitsCost : historyFineWeightQuote (q := q) j β basis site.atlas winₛ r m₀ rawRates cost ≤ cap)
    (hfitsMid : historyFineWeightQuote (q := q) j β basis site.atlas winₛ r m₀ rawRates
      (splitChainMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀) ≤ cap)
    (hfitsLast : historyFineWeightQuote (q := q) j β basis site.atlas winₛ r m₀ rawRates
      (splitChainLastBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀ fixed₁ growth₁) ≤ cap)
    (hsmallCost : site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q)
      j β basis site.atlas winₛ r m₀ rawRates cost fraction)
    (hsmallMid : site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q)
      j β basis site.atlas winₛ r m₀ rawRates
      (splitChainMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀) fraction)
    (hsmallLast : site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q)
      j β basis site.atlas winₛ r m₀ rawRates
      (splitChainLastBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀ fixed₁ growth₁) fraction)
    (hwidth : site.exponent = blockExponent r + 2 * (parₛ cost).β)
    (hsize : (mesh : ℝ) ≤ 1)
    (hfitsFine : Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ cost).β)) ≤ mesh)
    (hvelU : ∀ i : Fin 3, ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow primary.selected a (quarticFeedbackSourceOrder m₀ depthₛ i)
        ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ cost).β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ((bookₛ cost).2 0) ((parₛ cost).β + (parₛ cost).η) 0 z)
    (hroomsAll : ∀ (V Z : MixedPhysicalWeight Reg n M) (i : Fin 3)
      (priorB : 1 ≤ i.val → (live).uses V ((live).forcing primary.selected primary.selected primary.selected 0))
      (priorC : 2 ≤ i.val → (live).uses Z ((live).forcing primary.selected V primary.selected 1)),
      roomPaletteBound site phase wave
        (historyMixedSpectrum (live) origin mesh box enough primary.selected V Z i cover priorB priorC)
        cover)
    (hblanksAll : ∀ (K : NativeGridSeedCosts)
      (_ : K = cost ∨
        K = splitChainMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀ ∨
        K = splitChainLastBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀ fixed₁ growth₁)
      (V Z : MixedPhysicalWeight Reg n M) (i : Fin 3)
      (priorB : 1 ≤ i.val → (live).uses V ((live).forcing primary.selected primary.selected primary.selected 0))
      (priorC : 2 ≤ i.val → (live).uses Z ((live).forcing primary.selected V primary.selected 1)),
      let G := historyMixedSpectrum (live) origin mesh box enough primary.selected V Z i cover priorB priorC
      let Cut := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
      (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q,
        ∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
          let W := mixedGridWord (live) G.labels G.origin geometry a
          let maskAt := fun y : X ↦ G.partition (mixedGridCell G.labels a)
            (((live).chart (G.origin (mixedGridCell G.labels a))).symm y)
          (ratesₛ i).words j β basis ({W.blank with seed := 1})
            (site.chart W.source) site.G site.slope site.amplitude
            (quarticFeedbackSourceOrder m₀ depthₛ i) ∧
          W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
          G.body (mixedGridCell G.labels a) ⊆ W.domain ∧
          (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
          W.exponent = blockExponent r + 2 * (parₛ cost).β ∧
          site.amplitude ^ (parₛ cost).detLoss ≤ (K.buffered.det i : ℝ) * W.determinant ∧
          W.samples = G.body (mixedGridCell G.labels a))
    -- Stage 0 supplies: primary mean + stage-0 single-letter harmonics + harmonic velocity receipts
    (mean₀ : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates cost
      primary.selected primary.selected primary.selected 0)
    (harm₀ :
      let G₀ := historyMixedSpectrum (live) origin mesh box enough
        primary.selected primary.selected primary.selected 0 cover
        (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
      ∃ (hd : QuarticComponentData n «ι» G₀.count) (pm : Fin G₀.count → QuarticModeField n M),
        (∀ a, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
          G₀.reads hd a ∧ hd.ModeReady site.chart site.obs site.reference site.σ site.δ
            (quarticFeedbackBase m₀ depthₛ 0) a (pm a)) ∧
        quarticModeBill (live) 1 (quarticFeedbackBase m₀ depthₛ 0) hd
          (fun a ↦ (mixedGridLabel G₀.labels a).support.card ≤ 1) ∧
        (∀ a, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
          tsupport (pm a).realField ∪ tsupport (pm a).imagField ⊆
            closure (localSourceSet site phase wave G₀ a)))
    (hrec₀ : ∀ A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost
      primary.selected primary.selected primary.selected 0
      (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ))),
      A₀.spectrum = historyMixedSpectrum (live) origin mesh box enough
        primary.selected primary.selected primary.selected 0 cover
        (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)) →
      HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site phase wave r m₀ rawRates cost A₀
        origin mesh (fun c : ↥(Finset.univ ×ˢ box) ↦ c.val.2) fixed₀ growth₀)
    -- Stage 1 supplies (mean₁ is AUTOMATICALLY ZERO!): single-letter harmonics + harmonic receipts
    (harm₁ : ∀ (V : MixedPhysicalWeight Reg n M)
      (pB : 1 ≤ (1 : Fin 3).val → (live).uses V ((live).forcing primary.selected primary.selected primary.selected 0)),
      let G₁ := historyMixedSpectrum (live) origin mesh box enough
        primary.selected V primary.selected 1 cover pB (fun h ↦ absurd h (by decide))
      ∃ (hd : QuarticComponentData n «ι» G₁.count) (pm : Fin G₁.count → QuarticModeField n M),
        (∀ a, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
          G₁.reads hd a ∧ hd.ModeReady site.chart site.obs site.reference site.σ site.δ
            (quarticFeedbackBase m₀ depthₛ 1) a (pm a)) ∧
        quarticModeBill (live) 2 (quarticFeedbackBase m₀ depthₛ 1) hd
          (fun a ↦ (mixedGridLabel G₁.labels a).support.card ≤ 1) ∧
        (∀ a, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
          tsupport (pm a).realField ∪ tsupport (pm a).imagField ⊆
            closure (localSourceSet site phase wave G₁ a)))
    (hrec₁ : ∀ (V : MixedPhysicalWeight Reg n M)
      (pB : 1 ≤ (1 : Fin 3).val → (live).uses V ((live).forcing primary.selected primary.selected primary.selected 0))
      (A₁ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates
        (splitChainMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀)
        primary.selected V primary.selected 1
        (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))),
      A₁.spectrum = historyMixedSpectrum (live) origin mesh box enough
        primary.selected V primary.selected 1 cover pB (fun h ↦ absurd h (by decide)) →
      HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) j β basis site phase wave r m₀ rawRates
        (splitChainMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀) A₁
        origin mesh (fun c : ↥(Finset.univ ×ˢ box) ↦ c.val.2) fixed₁ growth₁)
    -- Stage 2 supplies: quartic mean + stage-2 single-letter harmonics
    (stage₂ : ∀ (V Z : MixedPhysicalWeight Reg n M)
      (pB : 1 ≤ (2 : Fin 3).val → (live).uses V ((live).forcing primary.selected primary.selected primary.selected 0))
      (pC : 2 ≤ (2 : Fin 3).val → (live).uses Z ((live).forcing primary.selected V primary.selected 1)),
      let G₂ := historyMixedSpectrum (live) origin mesh box enough
        primary.selected V Z 2 cover pB pC
      Nonempty (MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates
        (splitChainLastBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀ fixed₁ growth₁)
        primary.selected V Z 2) ∧
      ∃ (hd : QuarticComponentData n «ι» G₂.count) (pm : Fin G₂.count → QuarticModeField n M),
        (∀ a, (mixedGridLabel G₂.labels a).support.card ≤ 1 →
          G₂.reads hd a ∧ hd.ModeReady site.chart site.obs site.reference site.σ site.δ
            (quarticFeedbackBase m₀ depthₛ 2) a (pm a)) ∧
        quarticModeBill (live) 3 (quarticFeedbackBase m₀ depthₛ 2) hd
          (fun a ↦ (mixedGridLabel G₂.labels a).support.card ≤ 1) ∧
        (∀ a, (mixedGridLabel G₂.labels a).support.card ≤ 1 →
          tsupport (pm a).realField ∪ tsupport (pm a).imagField ⊆
            closure (localSourceSet site phase wave G₂ a))) :
    Nonempty (FeedbackComponentWeights (live) m₀ (fun _ ↦ 5) (fun _ ↦ 5)) := by
  let U := primary.selected
  let middle := splitChainMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀
  let last := splitChainLastBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀ fixed₁ growth₁
  -- Stage 0 (quadratic)
  obtain ⟨hd₀, pm₀, hsingle₀, hone₀, hsupp₀⟩ := harm₀
  obtain ⟨A₀, hA₀spec, _, _, hA₀uses, hA₀fine⟩ :=
    history_stage_step_of_blanks (q := q) j β basis site phase wave r m₀ rawRates cost
      origin mesh box enough U U U 0 cover
      (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
      mean₀ (hmove 0) (hlast 0) hd₀ pm₀ hsingle₀ hone₀ hsupp₀
      hmany hloss hpaid hfitsCost hwidth fraction hsmallCost hsize hfitsFine
      (hblanksAll cost (Or.inl rfl) U U 0 (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)))
      (hvelU 0) (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
  -- Upgrade cost -> middle and propagate A₀.output velocity windows
  have hup₀ := splitChain_book_upgrade_spec (q := q) j β basis site.atlas winₛ r m₀ rawRates
    cost zero initial reserve 0 fixed₀ growth₀ hgrowth₀
  obtain ⟨hparMid, hbookMid0, hvelA₀⟩ :=
    history_stage_velocity_upgrade (q := q) j β basis site phase wave r m₀ rawRates cost
      zero initial reserve 0 fixed₀ growth₀ hgrowth₀ origin mesh box enough U U U cover
      (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
      A₀ hA₀spec hA₀fine (by rw [hA₀spec]; exact hroomsAll U U 0 _ _)
      hmany hloss hwidth (hrec₀ A₀ hA₀spec)
  -- Stage 1 (cubic): automatic zero formal mean!
  let mean₁ := cubicMeanData_of_history_stage0 (q := q) j β basis site phase wave r m₀ rawRates
    cost middle U U cover hzeroU A₀
  obtain ⟨hd₁, pm₁, hsingle₁, hone₁, hsupp₁⟩ := harm₁ A₀.output (fun _ ↦ hA₀uses)
  have hparMid' : parₛ middle = parₛ cost := hparMid
  have hbookMid0' : (bookₛ middle).2 0 = (bookₛ cost).2 0 := hbookMid0 0 (by decide)
  have hlossMid : (cover.loss : ℝ) ≤ (middle.primaryCount.loss : ℝ) * ((parₛ middle).β + (parₛ middle).η) := by
    change (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) * ((parₛ middle).β + (parₛ middle).η)
    rw [hparMid']; exact hloss
  have hwidthMid : site.exponent = blockExponent r + 2 * (parₛ middle).β := by
    rw [hparMid']; exact hwidth
  have hfitsFineMid : Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ middle).β)) ≤ mesh := by
    rw [hparMid']; exact hfitsFine
  have hblanks₁ := hblanksAll middle (Or.inr (Or.inl rfl)) A₀.output U 1 (fun _ ↦ hA₀uses)
    (fun h ↦ absurd h (by decide))
  rw [← hparMid'] at hblanks₁
  have hvelU₁ : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow U a (quarticFeedbackSourceOrder m₀ depthₛ 1)
        ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ middle).β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ((bookₛ middle).2 0) ((parₛ middle).β + (parₛ middle).η) 0 z := by
    rw [hbookMid0', hparMid']
    exact hvelU 1
  obtain ⟨A₁, hA₁spec, _, _, hA₁uses, hA₁fine⟩ :=
    history_stage_step_of_blanks (q := q) j β basis site phase wave r m₀ rawRates middle
      origin mesh box enough U A₀.output U 1 cover
      (fun _ ↦ hA₀uses) (fun h ↦ absurd h (by decide))
      mean₁ (hmove 1) (hlast 1) hd₁ pm₁ hsingle₁ hone₁ hsupp₁
      hmany hlossMid hpaid hfitsMid hwidthMid fraction hsmallMid hsize hfitsFineMid
      hblanks₁ hvelU₁ (fun _ ↦ hvelA₀ 1 (by decide)) (fun h ↦ absurd h (by decide))
  -- Upgrade middle -> last and propagate A₁.output velocity windows
  obtain ⟨hparLast, hbookLastPrior, hvelA₁⟩ :=
    history_stage_velocity_upgrade (q := q) j β basis site phase wave r m₀ rawRates middle
      hup₀.2.2.2.2.1 hup₀.2.2.2.2.2.1 hup₀.2.2.2.2.2.2 1 fixed₁ growth₁ hgrowth₁
      origin mesh box enough U A₀.output U cover
      (fun _ ↦ hA₀uses) (fun h ↦ absurd h (by decide))
      A₁ hA₁spec hA₁fine (by rw [hA₁spec]; exact hroomsAll A₀.output U 1 _ _)
      hmany hlossMid hwidthMid (hrec₁ A₀.output (fun _ ↦ hA₀uses) A₁ hA₁spec)
  -- Stage 2 (quartic)
  obtain ⟨⟨mean₂⟩, hd₂, pm₂, hsingle₂, hone₂, hsupp₂⟩ :=
    stage₂ A₀.output A₁.output (fun _ ↦ hA₀uses) (fun _ ↦ hA₁uses)
  have hparLast' : parₛ last = parₛ middle := hparLast
  have hparLastCost : parₛ last = parₛ cost := hparLast'.trans hparMid'
  have hbookLast0 : (bookₛ last).2 0 = (bookₛ middle).2 0 := hbookLastPrior 0 (by decide)
  have hbookLast1 : (bookₛ last).2 1 = (bookₛ middle).2 1 := hbookLastPrior 1 (by decide)
  have hlossLast : (cover.loss : ℝ) ≤ (last.primaryCount.loss : ℝ) * ((parₛ last).β + (parₛ last).η) := by
    change (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) * ((parₛ last).β + (parₛ last).η)
    rw [hparLastCost]; exact hloss
  have hwidthLast : site.exponent = blockExponent r + 2 * (parₛ last).β := by
    rw [hparLastCost]; exact hwidth
  have hfitsFineLast : Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ last).β)) ≤ mesh := by
    rw [hparLastCost]; exact hfitsFine
  have hblanks₂ := hblanksAll last (Or.inr (Or.inr rfl)) A₀.output A₁.output 2
    (fun _ ↦ hA₀uses) (fun _ ↦ hA₁uses)
  rw [← hparLastCost] at hblanks₂
  have hvelU₂ : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow U a (quarticFeedbackSourceOrder m₀ depthₛ 2)
        ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ last).β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ((bookₛ last).2 0) ((parₛ last).β + (parₛ last).η) 0 z := by
    rw [hbookLast0, hbookMid0', hparLastCost]
    exact hvelU 2
  have hvelV₂ : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow A₀.output a (quarticFeedbackSourceOrder m₀ depthₛ 2)
        ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ last).β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ((bookₛ last).2 1) ((parₛ last).β + (parₛ last).η) 1 z := by
    rw [hbookLast1, hparLast']
    exact hvelA₀ 2 (by decide)
  obtain ⟨A₂, _, _, _, _, _⟩ :=
    history_stage_step_of_blanks (q := q) j β basis site phase wave r m₀ rawRates last
      origin mesh box enough U A₀.output A₁.output 2 cover
      (fun _ ↦ hA₀uses) (fun _ ↦ hA₁uses)
      mean₂ (hmove 2) (hlast 2) hd₂ pm₂ hsingle₂ hone₂ hsupp₂
      hmany hlossLast hpaid hfitsLast hwidthLast fraction hsmallLast hsize hfitsFineLast
      hblanks₂ hvelU₂ (fun _ ↦ hvelV₂) (fun _ ↦ hvelA₁ 2 (by decide))
  obtain ⟨parts, _⟩ :=
    history_fine_return_components (q := q) j β basis r m₀ rawRates cost site phase wave
      (splitChainExtra (q := q) j β basis site.atlas winₛ r m₀ rawRates cost 0 fixed₀ growth₀)
      (splitChainExtra (q := q) j β basis site.atlas winₛ r m₀ rawRates middle 1 fixed₁ growth₁)
      primary A₀ A₁ A₂
  exact ⟨parts⟩

end SiteChain

section ReachedPacketEndpoint

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))

omit [CompactSpace M] [DecidableEq «ι»] in
/-- Wire `FeedbackComponentWeights live m (fun _ ↦ 5) (fun _ ↦ 5)` on a reached mixed site
directly into `PhysicalQuarticPacketSolve` at `(par).β` using `5`-book bounds
`4 * 5 ≤ velocityPrice` and `4 * 5 + 2^m * (10 * 5^2) ≤ comparisonPrice` (automatically
satisfied by Seat 06's `16`-book `QuarticBlockPrices`). -/
theorem physicalQuarticPacketSolve_of_five_components
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (c : «ι» → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ)
    (P : PhysicalFeedbackParameters n r) (p : PhysicalIterationState (n := n) (M := M))
    (windows : FeedbackMaterialWindows A Reg) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (hvel : (4 : ℝ) * 5 ≤ (B.block r).velocityPrice)
    (hcmp : (4 : ℝ) * 5 + (2 : ℝ) ^ (B.block (r + 1)).grade * (10 * (5 : ℝ) ^ 2) ≤
      (B.block r).comparisonPrice)
    (components : FeedbackComponentWeights
      ((reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r P p windows).withMaterialPhases phase wave)
      (B.block (r + 1)).grade (fun _ ↦ 5) (fun _ ↦ 5)) :
    PhysicalQuarticPacketSolve A c s hs B.block g Fstar ((s : ℝ) * μ) r P.β p := by
  let site := reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r P p windows
  let live := site.withMaterialPhases phase wave
  refine ⟨QuarticPacketFamily.ofWeights components.weights, ?_⟩
  intro b z hz
  change z ∈ live.obs b at hz
  refine ⟨quarticPacketPrices_of_weightPrices components.weights live.demand live.reference
    (live.chart b) z (B.block r) (B.block (r + 1)).grade (Real.sqrt live.amplitude)
    live.σ live.amplitude live.δ (5 : ℝ) (5 : ℝ) (by norm_num) hvel hcmp ?_⟩
  intro i
  exact (components.prices i b z hz).some

end ReachedPacketEndpoint

#print axioms CriticalEmbedding.Feedback.NeonSplitChain.splitChain_book_upgrade_spec
#print axioms CriticalEmbedding.Feedback.NeonSplitChain.exists_splitChain_entry_limit
#print axioms CriticalEmbedding.Feedback.NeonSplitChain.cubicMeanData_of_history_stage0
#print axioms CriticalEmbedding.Feedback.NeonSplitChain.history_stage_step_of_blanks
#print axioms CriticalEmbedding.Feedback.NeonSplitChain.history_stage_velocity_upgrade
#print axioms CriticalEmbedding.Feedback.NeonSplitChain.three_stage_feedback_components_of_history_split_inputs
#print axioms CriticalEmbedding.Feedback.NeonSplitChain.physicalQuarticPacketSolve_of_five_components

end CriticalEmbedding.Feedback.NeonSplitChain
