import CriticalEmbedding.Feedback.Neon2TwoScaleCrossResponse
import CriticalEmbedding.Feedback.Neon2StageAttenuationBridge

/-!
# Germ-Exposing Attenuated Cross-Response Stage (`Neon2CrossStageGerm`)

Zero-`Coefficients/` bridge upgrading `Neon2TwoScaleCrossResponse.exists_twoScale_cross_response_stage`
to use `Neon2TwoBandSplitWithGerm.exists_twoBand_split_stage_with_germ` and
`Neon2StageAttenuationBridge.stage_cross_attenuated_return_window`:

1. **`exists_twoScale_cross_response_stage_attenuated`**: given Band-0 `U` (left-register) and
   Band-1 `P` (right-register) carrying `LetterAttenuatedVelocityWindow` at `order₁`, fine width
   `meshFine`, and book rates `bookₛ.2 0` / `bookₛ.2 1`, produces the cross-response stage
   `A : RegisteredSplitStage ... U P U 1 Cuts` solving `-2 G(dU, dP)` with:
   - `A.spectrum = twoScaleCrossSpectrum ...`,
   - `A.output.weight.mean = 0`, `HasSomeRightLabel A.output`, `∀ a, 2 ≤ (A.output.label a).support.card`,
   - `A.output.hasLetterOrder 3`,
   - `A.output.carriedByRooms (fun c => tsupport (G.partition c)) G.palette`,
   - **`LetterAttenuatedVelocityWindow live A.output` at `order₂`, `meshFine`, and exact book rate
     `bookₛ.2 2`** (with pure pre-state attenuation factor `C_R`), AND
   - **`live.observedVelocityWindow A.output` at `order₂`, `meshFine`, and exact book rate `bookₛ.2 2`**
     (zero book change, zero single-letter harmonics!).
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

open Set Function Metric Manifold IsManifold Bundle Filter GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal Manifold

namespace CriticalEmbedding.Feedback.Neon2CrossStageGerm

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Phase1
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2TwoScaleCrossResponse
open CriticalEmbedding.Feedback.Neon2TwoBandSplitWithGerm
open CriticalEmbedding.Feedback.Neon2LetterAttenuation
open CriticalEmbedding.Feedback.Neon2StageAttenuationBridge

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance csgDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance csgDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance csgChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance csgChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section CrossStageAttenuated

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

local notation "X" => E n
local notation "Word" => MixedIntegerWord Reg «ι» S (E n) n q
local notation "Weight" => MixedPhysicalWeight Reg n M

private lemma transport_cross_mean_zero
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (U P : Weight)
    {M' mean0 : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates cost U P U 1}
    (hcount0 : mean0.count = 0) (heq : M' = mean0) :
    M'.count = 0 ∧ (finiteNormalMean Finset.univ M'.summands).field = 0 := by
  subst heq
  refine ⟨hcount0, ?_⟩
  change (∑ l ∈ (Finset.univ : Finset (Fin M'.count)), (M'.summands l).field) = 0
  exact Finset.sum_eq_zero fun i _ => False.elim (Nat.not_lt_zero i.val (lt_of_lt_of_eq i.isLt hcount0))

omit [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»] in
private lemma cross_spectrum_all_ge_two {Cut : Type*} [Fintype Cut]
    (live : MixedPhysicalSite Reg «ι» n M) (U P : Weight)
    (coverU : MixedPrimaryCover live U) (coverP : MixedPrimaryCover live P)
    (hzeroU : U.weight.mean = 0) (hzeroP : P.weight.mean = 0)
    (hleftU : ∀ a, ∃ k, coverU.primary a = Sum.inl k)
    (hrightP : ∀ b, ∃ j', coverP.primary b = Sum.inr j')
    (G : RegisteredGridSpectrum live U P U 1 Cut) :
    ∀ a : Fin G.count,
      2 ≤ (mixedGridLabel G.labels a).support.card ∧
      (∃ k, mixedGridLabel G.labels a (Sum.inl k) ≠ 0) ∧
      (∃ j', mixedGridLabel G.labels a (Sum.inr j') ≠ 0) := fun a =>
  twoScaleCross_selected_labels live U P coverU coverP hzeroU hzeroP hleftU hrightP
    (G.origin (mixedGridCell G.labels a)) (G.palette (mixedGridCell G.labels a))
    (G.body (mixedGridCell G.labels a)) (mixedGridIndex G.labels a).2.property

/-- **Germ-exposing, attenuated two-scale Cross-Response Stage (`R` solving `-2 G(dU, dP)`)**:
Constructs `A : RegisteredSplitStage ... U P U 1 Cuts` via `exists_twoBand_split_stage_with_germ`
(exposing multi-letter germs) and propagates `LetterAttenuatedVelocityWindow` across Cross Stage
via `stage_cross_attenuated_return_window`, yielding BOTH `LetterAttenuatedVelocityWindow` and
`observedVelocityWindow` for `A.output` at `order₂`, `meshFine`, and exact book rate `bookₛ.2 2`. -/
theorem exists_twoScale_cross_response_stage_attenuated
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (kernel : MaterialGridKernelCosts)
    (stable : MaterialGridKernelCosts.rates basis (rawRates 1) = rawRates 1)
    (hmove : (cost.meanMovement 1 : ℝ) ≤ 3) (hlast : (cost.meanError 1 : ℝ) ≤ 3)
    (origin : «ι» → X) (mesh : Pos) (box : Finset (Fin n → ℤ))
    (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (origin a) mesh x) ⊆ box)
    (U P : Weight)
    (coverU : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (coverP : MixedPrimaryCover (site.withMaterialPhases phase wave) P)
    (hzeroU : U.weight.mean = 0) (hzeroP : P.weight.mean = 0)
    (hleftU : ∀ a, ∃ k, coverU.primary a = Sum.inl k)
    (hrightP : ∀ b, ∃ j', coverP.primary b = Sum.inr j')
    (CU CP LU LP C L' : ℝ≥0)
    (hroomU : ∀ x : M, ∃ PU : Finset Reg,
      (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
      ∀ t : ↥(Finset.univ ×ˢ box),
        x ∈ tsupport (physicalGridPartition site.atlas site.center site.scale origin mesh box enough t) →
        fourierCellPrimaryPalette (site.withMaterialPhases phase wave) U coverU t.val.1
          (nativeGridPaletteWindow (site.withMaterialPhases phase wave) origin mesh t.val.1 t.val.2) ⊆ PU)
    (hroomP : ∀ x : M, ∃ PP : Finset Reg,
      (PP.card : ℝ) ≤ (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) ∧
      ∀ t : ↥(Finset.univ ×ˢ box),
        x ∈ tsupport (physicalGridPartition site.atlas site.center site.scale origin mesh box enough t) →
        fourierCellPrimaryPalette (site.withMaterialPhases phase wave) P coverP t.val.1
          (nativeGridPaletteWindow (site.withMaterialPhases phase wave) origin mesh t.val.1 t.val.2) ⊆ PP)
    (hCU : coverU.countRate ≤ C) (hLU : coverU.loss ≤ L')
    (hCsum : CU + CP ≤ C) (hLU' : LU ≤ L') (hLP' : LP ≤ L')
    (hmany : C ≤ cost.primaryCount.coefficient)
    {cap : ℝ} (fraction : Pos)
    (hpaid : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1)
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (hmeshSize : (mesh : ℝ) ≤ 1)
    (hcollar : 2 * materialGridRadius n mesh ≤ site.atlas.radius)
    {fee : ℝ} (hfee : 1 ≤ fee) (hdetCharge : 2 * fee ≤ (cost.det 1 : ℝ))
    {high : ℕ} (hOrder : quarticFeedbackSourceOrder m₀ (nativeGridFeedbackDepth n r) 1 ≤ high)
    (keyOwner : Reg → «ι») (keyCenter : Reg → E n) (keyScale : Reg → Pos) (P_mom : ℕ)
    {C_U C_P : ℝ} (hCU0 : 0 ≤ C_U) (hCP0 : 0 ≤ C_P) :
    let live := site.withMaterialPhases phase wave
    let winₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let depthₛ := nativeGridFeedbackDepth n r
    let grade₁ := quarticFeedbackBase m₀ depthₛ 1
    let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
    let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
    let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
    let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let par := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas winₛ r m₀ rawRates cost
    let bk := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n)
    let offer₁ := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ 1) grade₁ depthₛ (pricesₛ.det 1)
    let ret := subsetGermReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ 1) grade₁ depthₛ (pricesₛ.det 1)
    let C_R := stageAttenuationFactor C_U C_P 0 ret.2.coefficient offer₁.2.coefficient
    let fine := blockExponent r + 2 * par.β
    let τ := par.β + par.η
    let vFine : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
    let G := twoScaleCrossSpectrum live origin mesh box enough U P coverU coverP
    (L' : ℝ) ≤ (cost.primaryCount.loss : ℝ) * τ →
    historyFineWeightQuote (q := q) j β basis site.atlas winₛ r m₀ rawRates cost ≤ cap →
    site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas
      winₛ r m₀ rawRates cost fraction →
    site.exponent = fine →
    Real.sqrt (site.amplitude ^ fine) ≤ (mesh : ℝ) →
    ret.1 * ((pricesₛ.det 1 : ℝ) * site.amplitude ^ (physicalFeedbackGain r)) ≤ 1 →
    (∀ Δ : ℝ,
      site.amplitude ^ par.detLoss ≤ (commonMaterialDeterminantPrice cost.determinant : ℝ) * Δ →
      materialGridRadius n mesh ≤
        (commonMaterialSpectralFraction
          (fun _ : Fin 3 => kernel.spectralFraction j β basis (rawRates 1)) : ℝ) * Δ) →
    (∀ (o : «ι») (idx : Fin n → ℤ),
      let z := nativeGridCenter (origin o) mesh idx
      let mask := physicalGridSourceBody site.atlas site.center site.scale origin mesh o idx
      let sec := nativeGridPaletteWindow live origin mesh o idx
      let pal := fourierCellPrimaryPalette live U coverU o sec ∪
        fourierCellPrimaryPalette live P coverP o sec
      closedBall z (materialGridRadius n mesh) ⊆ site.obs o →
      ∀ l ∈ selectedReturnWordSet pal 3 mask (live.forcing U P U 1 o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) live j β basis (rawRates 1) kernel high o l z
        (materialGridRadius n mesh) fine (materialCenterReserve site.amplitude par.detLoss fee))) →
    (∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live U a order₁ P_mom vFine (bk.2 0) τ 0
        keyOwner keyCenter keyScale key C_U z) →
    (∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live P a order₁ P_mom vFine (bk.2 1) τ 1
        keyOwner keyCenter keyScale key C_P z) →
    ∃ A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U P U 1 Cuts,
      A.spectrum = G ∧
      A.output.weight.mean = 0 ∧
      Neon2TwoScale.HasSomeRightLabel A.output ∧
      (∀ a, 2 ≤ (A.output.label a).support.card) ∧
      A.output.hasLetterOrder 3 ∧
      A.output.carriedByRooms (fun c : Cuts => tsupport (G.partition c)) G.palette ∧
      (∀ key : Reg, ∀ b z, z ∈ site.obs b →
        LetterAttenuatedVelocityWindow live A.output b order₂ P_mom vFine (bk.2 2) τ 2
          keyOwner keyCenter keyScale key C_R z) ∧
      (∀ b z, z ∈ site.obs b →
        live.observedVelocityWindow A.output b order₂ vFine (bk.2 2) τ 2 z) := by
  classical
  intro live winₛ depthₛ grade₁ order₁ order₂ ratesₛ pricesₛ par bk offer₁ ret C_R fine τ vFine
    Cuts G hloss hfits hsmall hwidth hfitsFine hgainSubCap hdetRadius hcarrier hUatt hPatt
  have hspec := twoScaleCrossSpectrum_spec live origin mesh box enough U P coverU coverP
  let coverXP := enlargePrimaryCover live coverU C L' hCU hLU
  have hrooms : roomPaletteBound site phase wave G coverXP :=
    twoScaleCross_roomPaletteBound site phase wave origin mesh box enough U P coverU coverP
      CU CP LU LP hroomU hroomP hCU hLU hCsum hLU' hLP'
  have hallGeTwo : ∀ a : Fin G.count,
      2 ≤ (mixedGridLabel G.labels a).support.card ∧
      (∃ k, mixedGridLabel G.labels a (Sum.inl k) ≠ 0) ∧
      (∃ j', mixedGridLabel G.labels a (Sum.inr j') ≠ 0) :=
    cross_spectrum_all_ge_two live U P coverU coverP hzeroU hzeroP hleftU hrightP G
  have hnoSingle : ∀ a : Fin G.count, ¬ ((mixedGridLabel G.labels a).support.card ≤ 1) :=
    fun a hle => Nat.not_succ_le_self 1 ((hallGeTwo a).1.trans hle)
  let mean0 := twoScaleCross_zero_mean_data (q := q) j β basis site phase wave r m₀ rawRates cost
    U P coverU coverP hzeroU hzeroP hleftU hrightP
  have hmean0Count : mean0.count = 0 := rfl
  let dummyHarm : QuarticComponentData n «ι» G.count :=
    { wavelength := fun _ => 1
      carrier := fun _ _ _ => 0
      principal := fun _ _ _ _ _ => 0
      meanValue := fun _ _ => 0
      packetValue := fun _ _ _ => 0
      meanError := fun _ _ _ => 0
      packetError := fun _ _ _ _ => 0 }
  let dummyMode : Fin G.count → QuarticModeField n M :=
    fun _ => { realField := 0, imagField := 0, realSmooth := contMDiff_const }
  have hsingle : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads dummyHarm a ∧
      dummyHarm.ModeReady site.chart site.obs site.reference site.σ site.δ grade₁ a (dummyMode a) :=
    fun a ha => False.elim (hnoSingle a ha)
  have hfiltEmpty : Finset.univ.filter (fun a : Fin G.count => (mixedGridLabel G.labels a).support.card ≤ 1) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact hnoSingle a (Finset.mem_filter.mp ha).2
  have hone : quarticModeBill live (1 : Fin 3).succ grade₁ dummyHarm
      (fun a => (mixedGridLabel G.labels a).support.card ≤ 1) := by
    intro b z _
    constructor
    · rw [hfiltEmpty, Finset.sum_empty, mul_zero]
      exact mul_nonneg (Real.rpow_nonneg site.positive.le _)
        (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _)
    · intro k _
      rw [hfiltEmpty, Finset.sum_empty, mul_zero]
      exact Real.rpow_nonneg site.positive.le _
  have hvelU : ∀ a z, z ∈ site.obs a → live.observedVelocityWindow U a order₁ vFine (bk.2 0) τ 0 z :=
    fun a z hz => (hUatt (Sum.inl 0) a z hz).to_observedVelocityWindow
  have hvelP : ∀ a z, z ∈ site.obs a → live.observedVelocityWindow P a order₁ vFine (bk.2 1) τ 1 z :=
    fun a z hz => (hPatt (Sum.inl 0) a z hz).to_observedVelocityWindow
  -- Build fine-band carrier words at `x = fine`
  have hres := materialCenterReserve_spec site.positive site.small
    (show 0 ≤ par.detLoss from add_nonneg par.eta_pos.le
      (mul_nonneg (by positivity) par.beta_pos.le)) hfee
  have hfloor : site.amplitude ^ par.detLoss ≤
      (cost.det 1 : ℝ) * materialCenterReserve site.amplitude par.detLoss fee :=
    hres.2.2.1.le.trans (mul_le_mul_of_nonneg_right hdetCharge hres.1.le)
  have hwords := twoBand_words_of_carrier (q := q) G j β basis
    (fun _ => rawRates 1) (fun _ => kernel) cost par fine origin mesh (fun c => c.val.2)
    (fun c => (hspec.2.2 c).2.1) (fun c => (hspec.2.2 c).2.2.1)
    hcarry hcollar hdetRadius hOrder (by
      intro a ha hseen
      have hsel : mixedGridLabel G.labels a ∈ G.labels (mixedGridCell G.labels a) :=
        (mixedGridIndex G.labels a).2.property
      unfold RegisteredGridSpectrum.labels at hsel
      refine ⟨materialCenterReserve site.amplitude par.detLoss fee, hres.2.1, hfloor, ?_⟩
      exact hcarrier (G.origin (mixedGridCell G.labels a)) (mixedGridCell G.labels a).val.2
        hseen (mixedGridLabel G.labels a) hsel ha)
  -- Helper to extract cross-label properties on any `A` with `A.spectrum = G`
  have extractLabels : ∀ (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U P U 1 Cuts),
      A.spectrum = G →
      ∀ a : Fin A.output.weight.count,
        2 ≤ (A.output.label a).support.card ∧
        (∃ k, A.output.label a (Sum.inl k) ≠ 0) ∧
        (∃ j', A.output.label a (Sum.inr j') ≠ 0) :=
    fun A _ a => cross_spectrum_all_ge_two live U P coverU coverP hzeroU hzeroP hleftU hrightP A.spectrum a
  rcases hwords with hpure | ⟨geometry, hshape⟩
  · -- Degenerate empty-spectrum branch (`G.count = 0`)
    have hblanksPure :
        (∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
        ∃ geometry : Cuts → (Reg →₀ ℤ) → Word, ∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
          let W := mixedGridWord live G.labels G.origin geometry a
          let maskAt := fun y : X => G.partition (mixedGridCell G.labels a)
            ((live.chart (G.origin (mixedGridCell G.labels a))).symm y)
          (ratesₛ 1).words j β basis ({W.blank with seed := 1})
            (site.chart W.source) site.G site.slope site.amplitude order₁ ∧
          W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
          G.body (mixedGridCell G.labels a) ⊆ W.domain ∧
          (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
          W.exponent = fine ∧
          site.amplitude ^ par.detLoss ≤ (cost.buffered.det 1 : ℝ) * W.determinant ∧
          W.samples = G.body (mixedGridCell G.labels a) := Or.inl hpure
    obtain ⟨A, hAspec, hAmean, hAord, _, _, _, _, _⟩ :=
      history_complete_split (q := q) j β basis site phase wave G r m₀ rawRates cost
        mean0 hmove hlast dummyHarm dummyMode hsingle hone coverXP (Or.inr hrooms)
        hmany hloss (cap := cap) (u := 1) le_rfl hpaid hfits hwidth fraction hsmall
        hspec.2.1 origin mesh (fun c => c.val.2)
        (fun c => (hspec.2.2 c).2.1) (fun c => (hspec.2.2 c).2.2.1)
        hmeshSize hfitsFine hblanksPure hvelU (fun _ => hvelP) (fun h => absurd h (by decide))
    obtain ⟨hAcount, hAmeanZero⟩ :=
      transport_cross_mean_zero j β basis site phase wave r m₀ rawRates cost U P hmean0Count hAmean
    have hAlabels := extractLabels A hAspec
    have hApure : ∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 := by
      have hT : ∀ (G' : RegisteredGridSpectrum live U P U 1 Cuts), G' = G →
          ∀ a : Fin G'.count, (mixedGridLabel G'.labels a).support.card ≤ 1 := by
        rintro _ rfl; exact hpure
      exact hT A.spectrum hAspec
    have hAcar : A.output.carriedByRooms (fun c : Cuts => tsupport (G.partition c)) G.palette := by
      intro a
      exact False.elim (Nat.not_succ_le_self 1 ((hAlabels a).1.trans (hApure a)))
    have hAtt := stage_cross_attenuated_return_window (q := q) (Cut := Cuts)
      j β basis site phase wave r m₀ rawRates cost U P A hAcount
      (fun a => (hAlabels a).1) origin mesh (fun c => c.val.2) hmeshSize hfitsFine
      (by rw [hAspec]; exact fun c => (hspec.2.2 c).2.1)
      (by rw [hAspec]; exact fun c => (hspec.2.2 c).2.2.1)
      (Or.inl hApure) coverXP
      (by rw [hAspec]; exact hrooms)
      (by rw [hAspec]; exact hspec.2.1)
      hmany hloss hwidth keyOwner keyCenter keyScale P_mom hCU0 hCP0
      hgainSubCap hUatt hPatt
    exact ⟨A, hAspec, hAmeanZero, fun a => (hAlabels a).2.2, fun a => (hAlabels a).1,
      hAord, hAcar, hAtt, fun b z hz => (hAtt (Sum.inl 0) b z hz).to_observedVelocityWindow⟩
  · -- Genuine multi-letter branch via `exists_twoBand_split_stage_with_germ`
    have hshape' : ∀ a : Fin G.count, 2 ≤ (mixedGridLabel G.labels a).support.card →
        let W := mixedGridWord live G.labels G.origin geometry a
        let maskAt := fun y : X => G.partition (mixedGridCell G.labels a)
          ((live.chart (G.origin (mixedGridCell G.labels a))).symm y)
        (ratesₛ 1).words j β basis ({W.blank with seed := 1} : Word)
          (site.chart W.source) site.G site.slope site.amplitude order₁ ∧
        W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
        G.body (mixedGridCell G.labels a) ⊆ W.domain ∧
        (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
        W.exponent = fine ∧
        site.amplitude ^ par.detLoss ≤ (pricesₛ.det 1 : ℝ) * W.determinant ∧
        W.samples = G.body (mixedGridCell G.labels a) := by
      intro a ha
      have hrow := hshape a ha
      refine ⟨?_, hrow.2.1, hrow.2.2.1, hrow.2.2.2.1, hrow.2.2.2.2.1, hrow.2.2.2.2.2.1, hrow.2.2.2.2.2.2⟩
      have h1 := hrow.1
      rw [stable] at h1
      exact h1
    have hpts := twoBand_tables_of_words j β basis G origin mesh (fun c => c.val.2)
      (fun c => (hspec.2.2 c).2.1) (fun c => (hspec.2.2 c).2.2.1)
      fine hmeshSize hfitsFine geometry (ratesₛ 1) order₁
      (fun a ha => (hshape' a ha).1)
      (fun a ha => (hshape' a ha).2.2.2.2.1)
      (fun a ha => (hshape' a ha).2.2.2.2.2.2)
      order₁ (bk.2 0) (bk.2 1) (bk.2 2) τ
      hvelU (fun _ => hvelP) (fun h2 => absurd h2 (by decide))
    obtain ⟨A, hAspec, hAmean, hAord, hAcarFn, _, hAgerm⟩ :=
      exists_twoBand_split_stage_with_germ (q := q) (Cut := Cuts) (i := (1 : Fin 3))
        j β basis site phase wave G geometry r m₀ rawRates cost
        mean0 hmove hlast dummyHarm dummyMode hsingle hone coverXP hrooms
        hmany hloss (cap := cap) (u := 1) le_rfl hpaid hfits hwidth fraction hsmall hspec.2.1
        (fun a ha => (hshape' a ha).1)
        (fun a ha => (hshape' a ha).2.1)
        hpts
        (fun a ha => (hshape' a ha).2.2.1)
        (fun a ha => (hshape' a ha).2.2.2.1)
        (fun a ha => Or.inr (hshape' a ha).2.2.2.2.1)
        (fun a ha => (hshape' a ha).2.2.2.2.2.1)
    obtain ⟨hAcount, hAmeanZero⟩ :=
      transport_cross_mean_zero j β basis site phase wave r m₀ rawRates cost U P hmean0Count hAmean
    have hAlabels := extractLabels A hAspec
    have hAcar : A.output.carriedByRooms (fun c : Cuts => tsupport (G.partition c)) G.palette :=
      hAcarFn (fun c => tsupport (G.partition c)) (fun _ => Subset.rfl)
        (fun a ha => False.elim (hnoSingle a ha))
    have hshapeA : ∀ (G' : RegisteredGridSpectrum live U P U 1 Cuts), G' = G →
        ∀ a : Fin G'.count, 2 ≤ (mixedGridLabel G'.labels a).support.card →
          let base := mixedGridWord live G'.labels G'.origin geometry a
          let mask := fun y : X => G'.partition (mixedGridCell G'.labels a)
            ((site.chart base.source).symm y)
          (ratesₛ 1).words j β basis ({base.blank with seed := 1} : Word)
            (site.chart base.source) site.G site.slope site.amplitude order₁ ∧
          base.domain ∩ tsupport mask ⊆ base.outerBody ∧
          (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
          base.exponent = fine ∧
          site.amplitude ^ par.detLoss ≤ (pricesₛ.det 1 : ℝ) * base.determinant ∧
          base.samples = G'.body (mixedGridCell G'.labels a) := by
      rintro _ rfl a ha
      have hr := hshape' a ha
      exact ⟨hr.1, hr.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2⟩
    have hAtt := stage_cross_attenuated_return_window (q := q) (Cut := Cuts)
      j β basis site phase wave r m₀ rawRates cost U P A hAcount
      (fun a => (hAlabels a).1) origin mesh (fun c => c.val.2) hmeshSize hfitsFine
      (by rw [hAspec]; exact fun c => (hspec.2.2 c).2.1)
      (by rw [hAspec]; exact fun c => (hspec.2.2 c).2.2.1)
      (Or.inr ⟨geometry, fun a ha => ⟨hshapeA A.spectrum hAspec a ha, hAgerm a ha⟩⟩)
      coverXP
      (by rw [hAspec]; exact hrooms)
      (by rw [hAspec]; exact hspec.2.1)
      hmany hloss hwidth keyOwner keyCenter keyScale P_mom hCU0 hCP0
      hgainSubCap hUatt hPatt
    exact ⟨A, hAspec, hAmeanZero, fun a => (hAlabels a).2.2, fun a => (hAlabels a).1,
      hAord, hAcar, hAtt, fun b z hz => (hAtt (Sum.inl 0) b z hz).to_observedVelocityWindow⟩

end CrossStageAttenuated

#print axioms exists_twoScale_cross_response_stage_attenuated

end CriticalEmbedding.Feedback.Neon2CrossStageGerm
