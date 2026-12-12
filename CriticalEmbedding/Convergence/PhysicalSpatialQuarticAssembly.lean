import CriticalEmbedding.Convergence.PhysicalCommonMaterialPurchase
import CriticalEmbedding.Convergence.PhysicalNormalMeanJets
import CriticalEmbedding.Convergence.PhysicalSpatialPrimaryFamilies
import CriticalEmbedding.Convergence.PhysicalPrimaryGrowingProfiles

/-! A single spatial law supplies the actual quadrature at weight one
and all three successive material solves. The velocity window of the
first field uses the polynomial Gaussian menu, including its cutoff
on the growing offset ball. Only the local lattice count is charged
in the early block price. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

variable {«ι» J S F M : Type*} {n q : ℕ} [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
set_option quotPrecheck false
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Site" => MixedPhysicalSite Key «ι» n M
local notation "Pos" => {t : ℝ // 0 < t}
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 140000

/-- Set the original primary velocity tariff and its local count
before the spatial atoms, their mass and their late supports are
known. The early price of one square-root coefficient is independent
of the total mass of the law. -/
def NativeGridSeedCosts.withSpatialGaussian (K : NativeGridSeedCosts) (A : BufferedScalarAtlas «ι» n M)
    (windows : MixedPriceGeometry A) (r m : ℕ) (count : ForcingSeedRate) (atom shape freq : ℝ≥0) : NativeGridSeedCosts :=
  let d := nativeGridFeedbackDepth n r
  let chart := returnedVelocityAtlasBudget A windows.window windows.closed windows.inside m d
  {K with primaryCount := count, primary := sampledPrimarySeedRate count atom shape freq chart (quarticFeedbackOrder m d)}

/-- The three mixed prices are fixed by the atlas windows and the seed
costs before observing a state or selecting a spatial box. -/
def spatialFeedbackPrices (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (u : Module.Basis J ℝ F) (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)
    (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts) : Fin 3 → ℝ × ℝ :=
  let rates := fun i : Fin 3 ↦ MaterialGridKernelCosts.rates u (inverse i)
  let buffered := fun i : Fin 3 ↦ (rates i).buffered
  let prices := cost.physicalAtlasPrices A windows.window windows.closed windows.inside r m
  let pars := pricedGridParameters (κ := Key) (q := q) j β u A windows r m rates cost
  let depth := nativeGridFeedbackDepth n r
  let stageRates := prepaidGridRates (κ := Key) («ι» := «ι») (q := q) (M := M) j β u
    r m depth buffered prices (nativeGridCountRate «ι» n) pars
  earlyMixedWeightPrices (κ := Key) (q := q) j β u A windows m depth buffered stageRates
    cost.primaryCount.coefficient

section Stages
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (u : Module.Basis J ℝ F)
  (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (phase : Key → M → ℝ) (wave : Key → ℝ) (r m : ℕ)
  (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts) (rawCost : NativeGridSeedCosts)
  (o : «ι» → (E n)) (b : Pos) (box : Finset (Fin n → ℤ))
local notation "L" => site.withMaterialPhases phase wave
local notation "d" => nativeGridFeedbackDepth n r
local notation "rates" => (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates u (inverse i))
local notation "buf" => (fun i : Fin 3 ↦ (rates i).buffered)
local notation "Q" => rawCost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "win" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "P" => pricedGridParameters (κ := Key) (q := q) j β u site.atlas win r m rates rawCost
local notation "c" => prepaidGridRates (κ := Key) («ι» := «ι») (q := q) (M := M) j β u r m d buf Q (nativeGridCountRate «ι» n) P
local notation "I" => (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
variable (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
local notation "stage" => (fun (i : Fin 3) (V Z : Weight) ↦ MixedStageInput (Cut := I) (q := q)
  j β u L (buf i) (c i) (quarticFeedbackBase m d i) d U V Z i cover)
local notation "receipt" => MaterialGridReturn j β u site phase wave r m rates rawCost box U cover

/-- The chosen weight-two, weight-three, and weight-four steps with
their common-grid history. Every later type refers to the preceding
step's actual selected fields. -/
structure SpatialQuarticHistory where
  second : stage 0 U U
  secondReturn : receipt second
  third : stage 1 (second.output j β u) U
  thirdReturn : receipt third
  fourth : stage 2 (second.output j β u) (third.output j β u)
  fourthReturn : receipt fourth

local notation "History" => SpatialQuarticHistory (q := q) j β u site phase wave r m inverse rawCost box U cover

def SpatialQuarticHistory.family (history : History) : QuarticPacketFamily n M :=
  QuarticPacketFamily.ofWeights ![U.weight,(history.second.output j β u).weight,
    (history.third.output j β u).weight,(history.fourth.output j β u).weight]

theorem SpatialQuarticHistory.family_fields (history : History) :
    (history.family j β u site phase wave r m inverse rawCost box U cover).field 0 = U.weight.field ∧
    (history.family j β u site phase wave r m inverse rawCost box U cover).field 1 = (history.second.output j β u).weight.field ∧
    (history.family j β u site phase wave r m inverse rawCost box U cover).field 2 = (history.third.output j β u).weight.field ∧
    (history.family j β u site phase wave r m inverse rawCost box U cover).field 3 = (history.fourth.output j β u).weight.field :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- Register the chosen grid cells in a common cut type for all reached
states. The three prices use the preselected occupancy bound, so they
are independent of the late finite box and its representatives. -/
def SpatialQuarticHistory.feedbackHistory (history : History) {K₀ E₀ : ℝ≥0}
    (primary : PrimaryFeedbackComponents L m K₀ E₀) (same : primary.selected = U)
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient) :
    let book := spatialFeedbackPrices (q := q) j β u site.atlas win r m inverse rawCost
    MixedFeedbackHistory (Cut := «ι» × (Fin n → ℤ)) (q := q) j β u L m d
      (Fin.cases K₀ (fun i ↦ (book i).1.toNNReal))
      (Fin.cases E₀ (fun i ↦ (book i).2.toNNReal)) := by
  subst U
  intro book
  let embed : I ↪ «ι» × (Fin n → ℤ) := Function.Embedding.subtype _
  refine ⟨primary, cover, buf, c, ?_, MixedStageInput.registerCuts history.second embed,
    MixedStageInput.registerCuts history.third embed, MixedStageInput.registerCuts history.fourth embed⟩
  intro i amount
  have bound : amount.1 ≤ (book i).1 ∧ amount.2 ≤ (book i).2 := by
    dsimp only [amount, book, spatialFeedbackPrices, earlyMixedWeightPrices]
    rw [mixedChainPrices_eq_early j β u site.atlas win L rfl rfl]
    exact earlyMixedPrice_monotone (κ := Key) (q := q) j β u site.atlas win
      (buf i) (c i) (quarticFeedbackBase m d i) d (i.val+2) many
  exact ⟨bound.1.trans (Real.le_coe_toNNReal _), bound.2.trans (Real.le_coe_toNNReal _)⟩

/-- Read the actual mean and modal components of each selected weight.
The returned quadruple agrees as global weights, including both
quadratures, with the original spatial history. -/
theorem SpatialQuarticHistory.componentWeights (history : History) {K₀ E₀ : ℝ≥0}
    (primary : PrimaryFeedbackComponents L m K₀ E₀) (same : primary.selected = U)
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient) :
    let book := spatialFeedbackPrices (q := q) j β u site.atlas win r m inverse rawCost
    let K : Fin 4 → ℝ≥0 := Fin.cases K₀ (fun i ↦ (book i).1.toNNReal)
    let fee : Fin 4 → ℝ≥0 := Fin.cases E₀ (fun i ↦ (book i).2.toNNReal)
    ∃ parts : FeedbackComponentWeights L m K fee, parts.weights =
      ![U.weight,(history.second.output j β u).weight,(history.third.output j β u).weight,
        (history.fourth.output j β u).weight] := by
  classical
  intro book K fee
  subst U
  let U := primary.selected
  let B := history.second.output j β u
  let C := history.third.output j β u
  let W : Fin 4 → QuarticWeight n M :=
    ![U.weight,B.weight,C.weight,(history.fourth.output j β u).weight]
  let paid := history.feedbackHistory j β u site phase wave r m inverse rawCost box U cover primary rfl many
  have narrow (i : Fin 3) (V Z : Weight)
      (st : MixedStageInput (Cut := I) (q := q) j β u L (buf i) (c i)
        (quarticFeedbackBase m d i) d U V Z i cover)
      (priorB : 1 ≤ i.val → (L).uses V ((L).forcing U U U 0))
      (priorC : 2 ≤ i.val → (L).uses Z ((L).forcing U V U 1)) :
      QuarticComponentSolve (L).chart (L).obs i.succ (mixedLowerForcing (L).demand U.weight V.weight Z.weight i)
        (L).reference m (Real.sqrt (L).amplitude) (L).σ (L).amplitude (L).δ (K i.succ) (fee i.succ)
        {(st.output j β u).weight} :=
    quarticComponentSolve_retain_field (componentSolve_of_mixed_stage j β u st priorB priorC)
      (quarticFeedbackBase_ge m d i) (L).positive.le (Real.rpow_nonneg (L).positive.le _)
      (paid.paid i).1 (paid.paid i).2 rfl
  have solved (i : Fin 4) : QuarticComponentSolve (L).chart (L).obs i
      ((QuarticPacketFamily.ofWeights W).forcing (L).demand i) (L).reference m (Real.sqrt (L).amplitude)
      (L).σ (L).amplitude (L).δ (K i) (fee i) {W i} := by
    fin_cases i
    · exact primary.componentSolve
    · exact narrow 0 U U history.second (fun no ↦ by omega) (fun no ↦ by omega)
    · exact narrow 1 B U history.third (fun _ ↦ history.second.uses_source j β u) (fun no ↦ by omega)
    · exact narrow 2 B C history.fourth (fun _ ↦ history.second.uses_source j β u)
        (fun _ ↦ history.third.uses_source j β u)
  choose count «D» means modes singleton movement comparison first modesReady using solved
  choose meansChosen inMean meanReady using first
  choose modesChosen inModes modeReady using fun i ↦ modesReady i (meansChosen i) (inMean i) (meanReady i)
  have exactWeights : (fun i ↦ QuarticWeight.fromComponents («D» i).wavelength (meansChosen i) (modesChosen i)) = W :=
    funext fun i ↦ singleton i ⟨meansChosen i,inMean i,modesChosen i,inModes i,rfl⟩
  refine ⟨{ count := count, data := «D», mean := meansChosen, modes := modesChosen, meanReady := ?_, modeReady := modeReady,
            movement := movement, comparison := comparison },exactWeights⟩
  intro i
  change («D» i).MeanReady (L).chart (L).obs ((QuarticPacketFamily.ofWeights
    (fun t ↦ QuarticWeight.fromComponents («D» t).wavelength (meansChosen t) (modesChosen t))).forcing (L).demand i)
    (L).reference (L).σ (L).δ m (meansChosen i)
  rw [exactWeights]
  exact meanReady i

/-- Evaluate the three purchased rows without asking for a cubic mean or
for a fourth source on an unrelated pair of weights. The selected primary
and all three returns are the fields in the resulting component equations. -/
theorem CommonGridFourthSourceStages.spatial_components
    {K₀ E₀ : ℝ≥0} (primary : PrimaryFeedbackComponents L m K₀ E₀)
    (same : primary.selected = U)
    (data : CommonGridFourthSourceStages (q := q) j β u inverse kernel rawCost site phase wave
      r m o b box U cover)
    (stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box)
    (purchase : ∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) L o b box j β u (inverse i) (kernel i)
      (quarticFeedbackSourceOrder m d i) (site.amplitude^(P).detLoss) (rawCost.det i) stencil)
    (small : (b:ℝ) ≤ 1)
    (fits : ∀ y, y = blockExponent r ∨ y = blockExponent r + 2*(P).β → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = blockExponent r + 2*(P).β)
    (cap : site.amplitude ≤ commonMaterialGridCap (κ := Key) (q := q) j β u inverse kernel rawCost
      site.atlas win r m)
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*((P).β+(P).η))
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (velocity : ∀ (i : Fin 3) (y : ℝ), (y = blockExponent r ∨ y = blockExponent r + 2*(P).β) →
      ∀ a z, z ∈ (L).obs a →
        let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
        let prices := prepaidGridBook (κ := Key) («ι» := «ι») (q := q) (M := M) j β u m d buf Q
          (nativeGridCountRate «ι» n)
        (L).observedVelocityWindow U a (quarticFeedbackSourceOrder m d i) w (prices.2 0) ((P).β+(P).η) 0 z)
    (zero : U.weight.mean = 0) :
    let book := spatialFeedbackPrices (q := q) j β u site.atlas win r m inverse rawCost
    let K : Fin 4 → ℝ≥0 := Fin.cases K₀ (fun i ↦ (book i).1.toNNReal)
    let fee : Fin 4 → ℝ≥0 := Fin.cases E₀ (fun i ↦ (book i).2.toNNReal)
    ∃ history : History, (history.third.output j β u).weight.mean = 0 ∧
      ∃ parts : FeedbackComponentWeights L m K fee, parts.weights =
        ![U.weight,(history.second.output j β u).weight,(history.third.output j β u).weight,
          (history.fourth.output j β u).weight] := by
  intro book K fee
  obtain ⟨s,t,v,hs,ht,hv,cubic,_⟩ := data.exists_paid_history j β u inverse kernel rawCost
    site phase wave r m o b box U cover stencil purchase small fits width cap many loss carry velocity zero
  let history : History := ⟨s,hs,t,ht,v,hv⟩
  exact ⟨history,cubic,history.componentWeights j β u site phase wave r m inverse rawCost box U cover
    primary same many⟩

#print axioms CommonGridFourthSourceStages.spatial_components

end Stages

/-- Supply the continuation's actual windows and component weights
from the selected spatial history. Only the material phase and wave
readings change when the original reached window is registered. -/
theorem reached_feedback_components_of_spatial_history
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F)
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A) (center : «ι» → X) (s : Pos) (hs : (s:ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ) (sampling : PhysicalFeedbackParameters n r)
    (windows : FeedbackMaterialWindows A Key) (inverse : Fin 3 → MixedInverseRates)
    (cost : NativeGridSeedCosts) (K₀ E₀ : ℝ≥0) :
    let m := (B.block (r+1)).grade
    let book := spatialFeedbackPrices (q := q) j β u A windows.geometry r m inverse cost
    let K : Fin 4 → ℝ≥0 := Fin.cases K₀ (fun i ↦ (book i).1.toNNReal)
    let fee : Fin 4 → ℝ≥0 := Fin.cases E₀ (fun i ↦ (book i).2.toNNReal)
    ∀ (p : PhysicalIterationState (n := n) (M := M)),
    let site := reachedMixedPhysicalSite A B center s hs g Fstar smooth μ hμ hμ₁ r sampling p windows
    ∀ (phase : Key → M → ℝ) (wave : Key → ℝ) (box : Finset (Fin n → ℤ))
      (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m K₀ E₀)
      (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) primary.selected),
      cover.countRate ≤ cost.primaryCount.coefficient →
      ∀ hist : SpatialQuarticHistory (q := q) j β u site phase wave r m inverse cost box primary.selected cover,
      ∃ actual : FeedbackMaterialWindows A Key, actual.geometry = windows.geometry ∧
        ∃ parts : FeedbackComponentWeights
          (reachedMixedPhysicalSite A B center s hs g Fstar smooth μ hμ hμ₁ r sampling p actual) m K fee,
          parts.weights = ![primary.selected.weight,(hist.second.output j β u).weight,
            (hist.third.output j β u).weight,(hist.fourth.output j β u).weight] := by
  intro m book K fee p site phase wave box primary cover many hist
  let material := site.withMaterialPhases phase wave
  let actual : FeedbackMaterialWindows A Key := ⟨windows.geometry,material.phase,material.wavelength⟩
  refine ⟨actual,rfl,?_⟩
  exact hist.componentWeights j β u site phase wave r m inverse cost box primary.selected cover primary rfl many

/-- Apply the selected history at the state and smoothed reference used
by the physical component solver. Its global material phases determine
the chart phase readings on the same geometric windows. -/
theorem reached_quartic_components_of_spatial_history
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F)
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A) (center : «ι» → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ) (sampling : PhysicalFeedbackParameters n r)
    (windows : FeedbackMaterialWindows A Key) (inverse : Fin 3 → MixedInverseRates)
    (cost : NativeGridSeedCosts) (K₀ E₀ : ℝ≥0) :
    let m := (B.block (r+1)).grade
    let book := spatialFeedbackPrices (q := q) j β u A windows.geometry r m inverse cost
    let K : Fin 4 → ℝ≥0 := Fin.cases K₀ (fun i ↦ (book i).1.toNNReal)
    let fee : Fin 4 → ℝ≥0 := Fin.cases E₀ (fun i ↦ (book i).2.toNNReal)
    ∀ (p : PhysicalIterationState (n := n) (M := M)),
    let site := reachedMixedPhysicalSite A B center s hs g Fstar smooth μ hμ hμ₁ r sampling p windows
    ∀ (phase : Key → M → ℝ) (wave : Key → ℝ) (box : Finset (Fin n → ℤ))
      (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m K₀ E₀)
      (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) primary.selected),
      cover.countRate ≤ cost.primaryCount.coefficient →
      SpatialQuarticHistory (q := q) j β u site phase wave r m inverse cost box primary.selected cover →
      ∃ selected, PhysicalQuarticComponentSolves A center s hs B.block g Fstar ((s : ℝ)*μ)
        r sampling.β p K fee selected := by
  intro m book K fee p site phase wave box primary cover many history
  let material := site.withMaterialPhases phase wave
  let actual : FeedbackMaterialWindows A Key := ⟨windows.geometry, material.phase, material.wavelength⟩
  apply reached_quartic_components_of_history (Cut := «ι» × (Fin n → ℤ)) (q := q) j β u A B
    center s hs g Fstar smooth μ hμ hμ₁ r (nativeGridFeedbackDepth n r) sampling p K fee actual
  exact history.feedbackHistory j β u site phase wave r m inverse cost box primary.selected cover primary rfl many

section FiniteLaw
variable {Θ Param I₀ : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup Param] [NormedSpace ℝ Param] [FiniteDimensional ℝ Param] [Fintype I₀]
variable (A : GrowingPrimaryMenu I₀ Param n) (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (ν : ℝ) (hν : 0 ≤ ν)
local notation "ρ₀" => (⟨site.amplitude^ν, Real.rpow_pos_of_pos site.positive _⟩ : Pos)
local notation "χ₀" => (fun y : E n ↦ A.cutoff ((site.amplitude^ν : ℝ) • y))
variable (source : Θ → «ι») (center : Θ → (E n)) (spatial : Θ → Pos) (parameter : Θ → Param)
variable   (target : ∀ t, primaryCutoffBody (fun y : E n ↦ A.cutoff ((site.amplitude^ν : ℝ) • y)) (center t) (spatial t) ⊆ (site.chart (source t)).target)
  (window : ∀ t, (site.chart (source t)).symm '' primaryCutoffBody (fun y : E n ↦ A.cutoff ((site.amplitude^ν : ℝ) • y)) (center t) (spatial t) ⊆ site.window (source t))
local notation "origin₀" => (fun t ↦ A.material site (source t) (parameter t) (center t) (spatial t) ρ₀ (target t) (window t))
variable {radius : ℝ} (cells : MeanSamplingCells Θ radius) (law : Measure Θ) [IsFiniteMeasure law]
  (pick : Fin cells.count → Θ) (intensity : Θ → ℝ) (phase : Key → M → ℝ) (wave : Key → ℝ)
local notation "L₀" => site.withMaterialPhases phase wave
local notation "wave₀" => (fun i : Fin cells.count ↦ ((spatial (pick i)):ℝ)^2)
local notation "G₀" => ((FixedGaussianMaterial.family origin₀).reweight intensity)
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (u : Module.Basis J ℝ F)
variable (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts) (cost : NativeGridSeedCosts)
  (count : ForcingSeedRate) (atom freq : ℝ≥0)
local notation "d₀" => nativeGridFeedbackDepth n r
local notation "ord₀" => quarticFeedbackOrder m d₀
local notation "win₀" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "raw₀" => cost.withSpatialGaussian site.atlas win₀ r m count atom (A.positionPrice (ord₀+1)) freq
local notation "rates₀" => (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates u (inverse i))
local notation "buf₀" => (fun i : Fin 3 ↦ (rates₀ i).buffered)
local notation "Q₀" => (raw₀).physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "P₀" => pricedGridParameters (κ := Key) (q := q) j β u site.atlas win₀ r m rates₀ raw₀
local notation "c₀" => prepaidGridRates (κ := Key) («ι» := «ι») (q := q) (M := M) j β u r m d₀ buf₀ Q₀ (nativeGridCountRate «ι» n) P₀
local notation "book₀" => prepaidGridBook (κ := Key) («ι» := «ι») (q := q) (M := M) j β u m d₀ buf₀ Q₀ (nativeGridCountRate «ι» n)
local notation "f₀" => commonMaterialMeshFraction j β u inverse kernel raw₀ site.atlas
local notation "limit₀" => commonMaterialGridCap (κ := Key) (q := q) j β u inverse kernel raw₀ site.atlas win₀ r m

variable {B : ℕ → TransferBlock} {metric : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _)}
  {Fstar : M → (E (criticalDim n))} {σ : ℝ} {p : PhysicalIterationState (n := n) (M := M)}

include hν in
/-- Buy the three successive solves from one reached standard state
and the same finitely measured spatial family. The original sampling
operator and its primary coefficient bounds are those of this law
and its cell representatives. The actual lattice cover provides its
count and overlap loss. No probability mass conversion is used. -/
theorem PhysicalIterationStandard.exists_spatial_quartic_of_finite_law
    {K₀ E₀ : ℝ} (primary : SampledPrimaryCosts cells law pick G₀ wave₀ L₀ m d₀ K₀ E₀)
    (cover : MixedPrimaryCover L₀ ((primary.components cells law pick G₀ wave₀).selected))
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale B metric Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (cap : site.amplitude ≤ limit₀) (width : site.exponent = blockExponent r+2*(P₀).β)
    (carried : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (owner : ∀ i, cover.source i = source (pick i)) (bodies : ∀ i, cover.body i = (origin₀ (pick i)).body)
    (letters : ∀ i, phase (.inl i.val) = (origin₀ (pick i)).extension.phase)
    (waves : ∀ i, wave (.inl i.val) = wave₀ i)
    (x : Fin cells.count → ℝ) (radii : ∀ i, ((spatial (pick i)):ℝ) = Real.sqrt (site.amplitude^(x i)))
    (bands : ∀ i, x i = blockExponent r ∨ x i = blockExponent r+2*(P₀).β)
    (membership : ∀ i, parameter (pick i) ∈ A.parameters)
    (many : cover.countRate ≤ count.coefficient) (loss : (cover.loss:ℝ) ≤ (count.loss:ℝ)*((P₀).β+(P₀).η))
    (mass : ∀ i, cells.weight law i*intensity (pick i) ≤ (atom:ℝ)^2)
    (frequency : ∀ i, ‖(A.mark (parameter (pick i))).frequency‖ ≤ freq)
    (block : TransferBlock) :
    let total := earlyMixedTotals (κ := Key) (q := q) j β u site.atlas win₀ m d₀ buf₀ c₀ count.coefficient K₀ E₀
    (4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice) →
    ∃ b : Pos, (b:ℝ) = physicalGridSpacing site.amplitude p.width (B r).ε (P₀).detLoss f₀ ∧
      ∀ o : «ι» → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
      (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤ Fintype.card «ι»*2^n) ∧
      (CommonGridPrimitiveStages (q := q) j β u inverse kernel raw₀ site phase wave r m o b box ((primary.components cells law pick G₀ wave₀).selected) cover →
        ∃ H : SpatialQuarticHistory (q := q) j β u site phase wave r m inverse raw₀ box ((primary.components cells law pick G₀ wave₀).selected) cover,
          let pack := H.family j β u site phase wave r m inverse raw₀ box ((primary.components cells law pick G₀ wave₀).selected) cover
          pack.field 0 = (cells.weightField law pick G₀ wave₀).field ∧
          ∀ a z, z ∈ (L₀).obs a → Nonempty (QuarticPacketPrices pack (L₀).demand (L₀).reference
            ((L₀).chart a) z block m (Real.sqrt site.amplitude) (L₀).σ site.amplitude (L₀).δ)) := by
  intro total budget
  obtain ⟨b,equal,small,fit,chooseBox⟩ := std.exists_common_material_grid j β u inverse kernel raw₀ L₀ m same exp cap
  refine ⟨b,equal,?_⟩
  intro o
  obtain ⟨box,stencil,purchase⟩ := chooseBox o
  refine ⟨box,stencil,(physicalGridPartition_spec site.atlas site.center site.scale o b box stencil).2.2.1,?_⟩
  intro «D»
  have first (i : Fin 3) (y : ℝ) (hy : y = blockExponent r ∨ y = blockExponent r+2*(P₀).β)
      (a : «ι») (z : X) (hz : z ∈ (L₀).obs a) :
      let v : Pos := ⟨Real.sqrt (site.amplitude^y), Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      (L₀).observedVelocityWindow ((primary.components cells law pick G₀ wave₀).selected) a (quarticFeedbackSourceOrder m d₀ i) v ((book₀).2 0) ((P₀).β+(P₀).η) 0 z :=
    A.window_of_cover site ν hν source center spatial parameter target window cells law pick intensity phase wave primary
      cover owner bodies letters waves ord₀ _ (quarticFeedbackSourceOrder_le m d₀ i)
      (blockExponent r) (P₀).β (P₀).η (blockExponent_pos r).le (P₀).beta_pos.le (P₀).eta_pos.le x radii bands y hy
      membership count atom freq _ many loss mass frequency (returnedVelocityAtlasBudget_covers L₀ m d₀ i) a z hz
  have limits := commonMaterialGridCap_spec (κ := Key) (q := q) j β u inverse kernel raw₀ site.atlas win₀ r m
  have build (V Z : Weight) (i : Fin 3)
      (M₀ : CommonGridMaterialData (q := q) j β u inverse kernel raw₀ site phase wave r m o b box ((primary.components cells law pick G₀ wave₀).selected) cover V Z i) :=
    CommonGridMaterialData.install j β u inverse kernel raw₀ site phase wave r m o b box ((primary.components cells law pick G₀ wave₀).selected) cover V Z i M₀ stencil (purchase i)
  obtain ⟨s,hs,t,ht,v,hv⟩ := exists_selected_material_grid_history j β u site phase wave r m rates₀ raw₀ o b box
    stencil ((primary.components cells law pick G₀ wave₀).selected) cover small fit width (cap.trans limits.2.2.2) many loss carried first
    (build _ _ _ «D».first) (fun h hh ↦ («D».second h hh).map (build _ _ _))
    (fun h k hh hk ↦ («D».third h k hh hk).map (build _ _ _))
  let H : SpatialQuarticHistory (q := q) j β u site phase wave r m inverse raw₀ box ((primary.components cells law pick G₀ wave₀).selected) cover := ⟨s,hs,t,ht,v,hv⟩
  obtain ⟨W,chosen,price⟩ := QuarticComponentSolve.exists_weight ((primary.components cells law pick G₀ wave₀)).componentSolve
  have samePrimary : W = (((primary.components cells law pick G₀ wave₀).selected)).weight := chosen
  subst W
  exact ⟨H,rfl,quarticPackets_of_prepaid_grid_history j β u site phase wave r m rates₀ raw₀ box ((primary.components cells law pick G₀ wave₀).selected) cover
    s t v block K₀ E₀ price many budget⟩

end FiniteLaw

section Register
/-- Overwrite exactly the keys belonging to the chosen center/node
product. The fallback applies to every other key and also to all
keys when the spatial truncation is empty. -/
def spatialPrimaryRegister {T : Type*} {N : ℕ} (marked : Fin N → T) (old : Key → T) : Key → T
  | .inl i => if h : i < N then marked ⟨i,h⟩ else old (.inl i)
  | .inr i => old (.inr i)

@[simp] theorem spatialPrimaryRegister_hit {T : Type*} {N : ℕ} (marked : Fin N → T) (old : Key → T) (i : Fin N) :
    spatialPrimaryRegister marked old (.inl i.val) = marked i := by
  simp only [spatialPrimaryRegister,dif_pos i.isLt]

end Register

section Centers
private local instance spatialQuarticFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

variable {C Tag Θ V₁ I₁ Param : Type*} {N : ℕ} [Fintype C] [Fintype Tag] [Fintype I₁]
  [MeasurableSpace Θ] [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup Param] [NormedSpace ℝ Param] [FiniteDimensional ℝ Param]
  {μ : C → Measure Θ} {φ : C → Θ → V₁}
variable (R : ∀ c, PositiveMomentRule (μ c) (φ c) N)
local notation "index₁" => spatialPrimaryIndex C N
local notation "K₁" => Fintype.card (C × Fin N)

/-- A lattice atom with its original intensity is bounded without
summing over the other centers. Positivity and total mass one are
used only inside the single angular rule at that center. -/
theorem spatialPrimary_atom_intensity {h δ : ℝ} (positive : 0 < h) (small : h ≤ 1) (hd : 0 ≤ δ)
    (intensity : C → Θ → ℝ) (atom : ℝ≥0)
    (cap : ∀ c j, intensity c ((R c).node j) ≤ (atom:ℝ)^2) (i : Fin K₁) :
    let p := index₁ i
    (fixedLabelCells K₁).weight (spatialPrimaryLaw R (fun _ ↦ h^((n:ℝ)*δ))) i*intensity p.1 ((R p.1).node p.2) ≤
      (atom:ℝ)^2 := by
  intro p
  have hspace : 0 ≤ h^((n:ℝ)*δ) := Real.rpow_nonneg positive.le _
  have one : h ^ ((n : ℝ) * δ) ≤ 1 := Real.rpow_le_one positive.le small (mul_nonneg (Nat.cast_nonneg n) hd)
  have weight : (R p.1).weight p.2 ≤ 1 :=
    (Finset.single_le_sum (f := (R p.1).weight) (fun j _ ↦ ((R p.1).positive j).le) (Finset.mem_univ p.2)).trans_eq (R p.1).total
  rw [spatialPrimary_cell_weight R _ (fun _ ↦ hspace)]
  change (h^((n:ℝ)*δ)*(R p.1).weight p.2)*intensity p.1 ((R p.1).node p.2) ≤ _
  have scalar : h^((n:ℝ)*δ)*(R p.1).weight p.2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right one ((R p.1).positive p.2).le).trans (by simpa only [one_mul] using weight)
  exact (mul_le_mul_of_nonneg_left (cap p.1 p.2) (mul_nonneg hspace ((R p.1).positive p.2).le)).trans
    (mul_le_of_le_one_left (sq_nonneg _) scalar)

variable (A : GrowingPrimaryMenu I₁ Param n) (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (ν δ : ℝ)
local notation "ρ₁" => (⟨site.amplitude^ν, Real.rpow_pos_of_pos site.positive _⟩ : Pos)
local notation "space₁" => (fun _ : C ↦ site.amplitude^((n:ℝ)*δ))
local notation "χ₁" => (fun y : E n ↦ A.cutoff ((site.amplitude^ν : ℝ) • y))
variable (source : C → «ι») (center : C → (E n)) (radius : C → Pos) (param : C → Θ → Param)
local notation "body₁" => (fun c : C ↦ primaryCutoffBody χ₁ (center c) (radius c))
variable (target : ∀ c, primaryCutoffBody (fun y : E n ↦ A.cutoff ((site.amplitude^ν : ℝ) • y)) (center c) (radius c) ⊆ (site.chart (source c)).target)
  (window : ∀ c, (site.chart (source c)).symm '' primaryCutoffBody (fun y : E n ↦ A.cutoff ((site.amplitude^ν : ℝ) • y)) (center c) (radius c) ⊆ site.window (source c))
local notation "D₁" => (fun (c : C) (θ : Θ) ↦ A.material site (source c) (param c θ) (center c) (radius c) ρ₁ (target c) (window c))
variable (intensity : C → Θ → ℝ) (other : Key → M → ℝ) (oldWave : Key → ℝ)
local notation "G₁" => (fun c : C ↦ (FixedGaussianMaterial.family (D₁ c)).reweight (intensity c))
local notation "cells₁" => fixedLabelCells K₁
local notation "law₁" => spatialPrimaryLaw R space₁
local notation "rawField₁" => spatialPrimaryRaw R G₁
local notation "width₁" => (fun (c : C) (_ : Fin N) ↦ (radius c:ℝ)^2)
local notation "chosenWave₁" => (fun i : Fin K₁ ↦ width₁ (index₁ i).1 (index₁ i).2)
local notation "node₁" => (fun i : Fin K₁ ↦ (R (index₁ i).1).node (index₁ i).2)
local notation "letters₁" => spatialPrimaryRegister (fun i : Fin K₁ ↦ (D₁ (index₁ i).1 (node₁ i)).extension.phase) other
local notation "waves₁" => spatialPrimaryRegister chosenWave₁ oldWave
local notation "L₁" => site.withMaterialPhases letters₁ waves₁
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (u : Module.Basis J ℝ F)
  (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts) (cost : NativeGridSeedCosts)
  (haloPrice overlapLoss atom freq : ℝ≥0)
local notation "d₁" => nativeGridFeedbackDepth n r
local notation "count₁" => primaryGridCountRate n (Fintype.card (Tag × Fin N)) haloPrice overlapLoss
local notation "win₁" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "raw₁" => cost.withSpatialGaussian site.atlas win₁ r m count₁ atom (A.positionPrice (quarticFeedbackOrder m d₁+1)) freq
local notation "rates₁" => (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates u (inverse i))
local notation "buf₁" => (fun i : Fin 3 ↦ (rates₁ i).buffered)
local notation "Q₁" => (raw₁).physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "P₁" => pricedGridParameters (κ := Key) (q := q) j β u site.atlas win₁ r m rates₁ raw₁
local notation "c₁" => prepaidGridRates (κ := Key) («ι» := «ι») (q := q) (M := M) j β u r m d₁ buf₁ Q₁ (nativeGridCountRate «ι» n) P₁
local notation "τ₁" => (⟨(P₁).β+(P₁).η,add_nonneg (P₁).beta_pos.le (P₁).eta_pos.le⟩ : ℝ≥0)
local notation "f₁" => commonMaterialMeshFraction j β u inverse kernel raw₁ site.atlas
local notation "limit₁" => commonMaterialGridCap (κ := Key) (q := q) j β u inverse kernel raw₁ site.atlas win₁ r m

/-- The root spatial cover, specialized to the two true zero extensions
and the same cutoff used by the growing Gaussian profiles. This does
not require a global support assertion about a reconstructed quartic. -/
def spatialGrowingPrimaryCover
    {K₀ E₀ : ℝ} (primary : SampledPrimaryCosts cells₁ law₁ id rawField₁ chosenWave₁ L₁ m d₁ K₀ E₀)
    (tag : C → Tag) (owner : Tag → «ι») (owners : ∀ c, source c = owner (tag c))
    (gridOrigin : Tag → X) (mesh : Tag → Pos) (latticeIndex : C → Fin n → ℤ)
    (unique : Injective fun c ↦ (tag c,latticeIndex c))
    (halo : ∀ c, ∀ y ∈ body₁ c, ∀ i, |(y-nativeGridCenter (gridOrigin (tag c)) (mesh (tag c)) (latticeIndex c)) i| ≤
        (mesh (tag c):ℝ)*((haloPrice:ℝ)*site.amplitude^(-(overlapLoss:ℝ)*(τ₁:ℝ)))) : MixedPrimaryCover L₁ ((primary.components cells₁ law₁ id rawField₁ chosenWave₁).selected) := by
  apply spatialPrimary_gridCover R space₁ (fun _ ↦ Real.rpow_nonneg site.positive.le _) G₁ width₁ L₁ m d₁ K₀ E₀ primary
    source body₁ tag owner owners gridOrigin mesh latticeIndex unique target _ _ haloPrice overlapLoss τ₁ site.positive site.small halo
  · intro c
    exact ((primaryCutoffBody_compact χ₁ (growingPrimary_cutoff_compact A.compactCutoff (ρ₁).property) (center c) (radius c)).image_of_continuousOn
      ((site.chart (source c)).symm.continuousOn.mono (target c))).isClosed
  · intro c a x off
    let «D» := D₁ c ((R c).node a)
    have real := image_eq_zero_of_notMem_tsupport (fun hit ↦ off («D».real_spec.2.1 hit))
    have imag := image_eq_zero_of_notMem_tsupport (fun hit ↦ off («D».imag_spec.2.1 hit))
    change Real.sqrt (intensity c ((R c).node a)) • «D».onManifold «D».nativeReal x = 0 ∧
      Real.sqrt (intensity c ((R c).node a)) • «D».onManifold «D».nativeImag x = 0
    exact ⟨by rw [real,smul_zero],by rw [imag,smul_zero]⟩

variable {B : ℕ → TransferBlock} {metric : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _)}
  {Fstar : M → (E (criticalDim n))} {σ : ℝ} {p : PhysicalIterationState (n := n) (M := M)}

/-- Use the actual spatial mass at each center and the actual angular
rule at that center. The common nonlinear mesh is selected once for
all three grades after the grid count and primary tariff. The weight
one field is identified with the unnormalized center sum. -/
theorem PhysicalIterationStandard.exists_spatial_lattice_quartic
    {K₀ E₀ : ℝ} (primary : SampledPrimaryCosts cells₁ law₁ id rawField₁ chosenWave₁ L₁ m d₁ K₀ E₀)
    (tag : C → Tag) (owner : Tag → «ι») (owners : ∀ c, source c = owner (tag c))
    (gridOrigin : Tag → X) (mesh : Tag → Pos) (latticeIndex : C → Fin n → ℤ)
    (unique : Injective fun c ↦ (tag c,latticeIndex c))
    (halo : ∀ c, ∀ y ∈ body₁ c, ∀ i, |(y-nativeGridCenter (gridOrigin (tag c)) (mesh (tag c)) (latticeIndex c)) i| ≤
        (mesh (tag c):ℝ)*((haloPrice:ℝ)*site.amplitude^(-(overlapLoss:ℝ)*(τ₁:ℝ))))
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale B metric Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (cap : site.amplitude ≤ limit₁) (width : site.exponent = blockExponent r+2*(P₁).β)
    (carried : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (x : C → ℝ)
    (radii : ∀ c, (radius c:ℝ) = Real.sqrt (site.amplitude^(x c)))
    (bands : ∀ c, x c = blockExponent r ∨ x c = blockExponent r+2*(P₁).β)
    (members : ∀ c l, param c ((R c).node l) ∈ A.parameters)
    (intensities : ∀ c l, intensity c ((R c).node l) ≤ (atom:ℝ)^2)
    (directions : ∀ c l, ‖(A.mark (param c ((R c).node l))).frequency‖ ≤ freq)
    (block : TransferBlock) :
    let total := earlyMixedTotals (κ := Key) (q := q) j β u site.atlas win₁ m d₁ buf₁ c₁ (count₁).coefficient K₀ E₀
    (4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice) →
    ∃ b : Pos, (b:ℝ) = physicalGridSpacing site.amplitude p.width (B r).ε (P₁).detLoss f₁ ∧
      ∀ o : «ι» → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
      (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤ Fintype.card «ι»*2^n) ∧
      (CommonGridPrimitiveStages (q := q) j β u inverse kernel raw₁ site letters₁ waves₁ r m o b box ((primary.components cells₁ law₁ id rawField₁ chosenWave₁).selected) (spatialGrowingPrimaryCover (q := q) R A site ν δ source center radius param target window
          intensity other oldWave j β u r m inverse cost haloPrice overlapLoss atom freq primary tag owner owners gridOrigin mesh latticeIndex unique halo) →
        ∃ H : SpatialQuarticHistory (q := q) j β u site letters₁ waves₁ r m inverse raw₁ box ((primary.components cells₁ law₁ id rawField₁ chosenWave₁).selected) (spatialGrowingPrimaryCover (q := q) R A site ν δ source center radius param target window
          intensity other oldWave j β u r m inverse cost haloPrice overlapLoss atom freq primary tag owner owners gridOrigin mesh latticeIndex unique halo),
          let pack := H.family j β u site letters₁ waves₁ r m inverse raw₁ box ((primary.components cells₁ law₁ id rawField₁ chosenWave₁).selected) (spatialGrowingPrimaryCover (q := q) R A site ν δ source center radius param target window
          intensity other oldWave j β u r m inverse cost haloPrice overlapLoss atom freq primary tag owner owners gridOrigin mesh latticeIndex unique halo)
          pack.field 0 = ∑ c,Real.sqrt (space₁ c) • ((R c).weightField (G₁ c) (width₁ c)).field ∧
          ∀ a z, z ∈ (L₁).obs a → Nonempty (QuarticPacketPrices pack (L₁).demand (L₁).reference
            ((L₁).chart a) z block m (Real.sqrt site.amplitude) (L₁).σ site.amplitude (L₁).δ)) := by
  intro total budget
  let s := fun i : Fin K₁ ↦ source (index₁ i).1
  let ctr := fun i : Fin K₁ ↦ center (index₁ i).1
  let rad := fun i : Fin K₁ ↦ radius (index₁ i).1
  let par := fun i : Fin K₁ ↦ param (index₁ i).1 (node₁ i)
  let strength := fun i : Fin K₁ ↦ intensity (index₁ i).1 (node₁ i)
  have many : ((spatialGrowingPrimaryCover (q := q) R A site ν δ source center radius param target window
          intensity other oldWave j β u r m inverse cost haloPrice overlapLoss atom freq primary tag owner owners gridOrigin mesh latticeIndex unique halo)).countRate ≤ (count₁).coefficient := le_rfl
  have loss : (((spatialGrowingPrimaryCover (q := q) R A site ν δ source center radius param target window
          intensity other oldWave j β u r m inverse cost haloPrice overlapLoss atom freq primary tag owner owners gridOrigin mesh latticeIndex unique halo)).loss:ℝ) ≤ ((count₁).loss:ℝ)*((P₁).β+(P₁).η) := le_rfl
  obtain ⟨b,hb,all⟩ := PhysicalIterationStandard.exists_spatial_quartic_of_finite_law
    (q := q) A site ν hν s ctr rad par (fun i ↦ target (index₁ i).1) (fun i ↦ window (index₁ i).1)
    cells₁ law₁ id strength letters₁ waves₁ j β u r m inverse kernel cost count₁ atom freq primary (spatialGrowingPrimaryCover (q := q) R A site ν δ source center radius param target window
          intensity other oldWave j β u r m inverse cost haloPrice overlapLoss atom freq primary tag owner owners gridOrigin mesh latticeIndex unique halo)
    std same exp cap width carried (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun i ↦ spatialPrimaryRegister_hit _ _ i) (fun i ↦ spatialPrimaryRegister_hit _ _ i)
    (fun i ↦ x (index₁ i).1) (fun i ↦ radii _) (fun i ↦ bands _) (fun i ↦ members _ _)
    many loss (spatialPrimary_atom_intensity R site.positive site.small hδ intensity atom intensities)
    (fun i ↦ directions _ _) block budget
  refine ⟨b,hb,?_⟩
  intro o
  obtain ⟨box,stencil,card,solve⟩ := all o
  refine ⟨box,stencil,card,?_⟩
  intro primitive
  obtain ⟨H,field,prices⟩ := solve primitive
  refine ⟨H,field.trans ?_,prices⟩
  exact spatialPrimaryWeight_field R space₁ (fun _ ↦ Real.rpow_nonneg site.positive.le _) G₁ width₁

end Centers

section NormalSources
variable {κ : Type*} [DecidableEq κ]
local notation "Siteₙ" => MixedPhysicalSite κ «ι» n M
local notation "Weightₙ" => MixedPhysicalWeight κ n M
variable (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis J ℝ F)
  (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ)
  (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
local notation "Lₙ" => site.withMaterialPhases phase wave
local notation "winₙ" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "Pₙ" => pricedGridParameters (κ := κ) (q := q) j β basis site.atlas winₙ r m rates raw
local notation "gₙ" => quarticFeedbackBase m (nativeGridFeedbackDepth n r)
local notation "vₙ" => (⟨Real.sqrt (site.amplitude^(blockExponent r)), Real.sqrt_pos.2
  (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
variable (U V Z : MixedPhysicalWeight κ n M) (i : Fin 3)
variable (count : ℕ) (means : Fin count → QuarticMeanField n M)

/-- Original rows, kernel compatibility and germ of each physical
normal summand at one earlier grade. Its local scalar sum charges only
members of the closed support body at the given observation. -/
structure SpatialNormalMeanSources (l : Fin 2) where
  owner : Fin count → «ι»
  rank : Fin count → ℕ
  chart : ∀ a, NormalMeanChart S (rank a) (Lₙ).G ((Lₙ).chart (owner a)) (Lₙ).slope
  body : ∀ a, ((Lₙ).chart (owner a)).symm '' (chart a).support ⊆ (Lₙ).window (owner a)
  support : ∀ a, tsupport (means a).field ⊆ ((Lₙ).chart (owner a)).symm '' (chart a).support
  kernel : ∀ a z, z ∈ (chart a).domain → ∀ x ∈ ((chart a).row z).ker, (chart a).forcing z x = 0
  germ : ∀ a z, z ∈ (chart a).domain →
    (means a).field ∘ (((Lₙ).chart (owner a)).symm : X → M) =ᶠ[𝓝 z] (chart a).position
  source : ∀ a, RealizedNormalMean.SourcePrices (chart a) (gₙ i+2) vₙ
  price : ∀ b z, z ∈ (Lₙ).obs b →
    ∑ a,normalMeanOccupiedPrice (((Lₙ).chart (owner a)).symm '' (chart a).support) (((Lₙ).chart b).symm z)
        ((normalMeanChartPrice Lₙ (gₙ i+2):ℝ)*(source a).positionPrice (chart a)) ≤
      ((raw.mean l).coefficient:ℝ)*site.amplitude^(-((raw.mean l).loss:ℝ)*((Pₙ).β+(Pₙ).η))*
        (Lₙ).δ^((1-3*((l.val+1:ℕ):ℝ))/2)

/-- C's original two comparison errors and absolute movement are read
on the same mean fields as the true normal sources. Only earlier
grades have later readers. No velocity table or later dummy chart is
needed to install the resulting mean data. -/
def MaterialGridMeanData.of_spatialNormalSources
    (width : site.exponent = blockExponent r+2*(Pₙ).β)
    (sources : ∀ (l : Fin 2), l.castSucc = i →
      Nonempty (SpatialNormalMeanSources (q := q) j β basis site phase wave r m rates raw i count means l))
    (value : «ι» → X → ℝ) (error : «ι» → X → ℕ → ℝ)
    (movement : ∀ a z, z ∈ (Lₙ).obs a →
      meanObservationPrice ((finiteNormalMean Finset.univ means).field ∘ (((Lₙ).chart a).symm : X → M)) z (gₙ i) (Lₙ).δ ≤ value a z)
    (remaining : ∀ a z, z ∈ (Lₙ).obs a → ∀ k ≤ gₙ i, ∀ u t : X,
      ∃ (O : Set X) (read : Fin count → X → X → X → ℝ) (continuum : X → ℝ) (left right : ℝ),
        IsOpen O ∧ z ∈ O ∧
        (∀ k ∈ Finset.univ, NormalMeanReading (Lₙ).G ((Lₙ).chart a) (Lₙ).slope (means k) O (read k)) ∧
        left+right ≤ error a z k*(‖u‖*‖t‖) ∧
        Nonempty (QuarticComponentJet (fun y ↦ (mixedChartLift Lₙ U V Z i).formalMean a ((Lₙ).chart a) u t y-continuum y)
          z k (Lₙ).δ left) ∧ Nonempty (QuarticComponentJet (fun y ↦ continuum y-∑ k,read k u t y) z k (Lₙ).δ right))
    (position : ∀ a z, z ∈ (Lₙ).obs a → (Real.sqrt site.amplitude)^(i.succ.val+1)*value a z ≤
      (raw.meanMovement i:ℝ)*(site.amplitude^(((i.succ.val:ℝ)+1)/2-1/40)*(Lₙ).δ^(-3*(i.succ.val:ℝ)/2)))
    (comparison : ∀ a z, z ∈ (Lₙ).obs a → ∀ k ≤ gₙ i, (Real.sqrt site.amplitude)^(i.succ.val+1)*error a z k ≤
      (raw.meanError i:ℝ)*site.amplitude^(2+1/8:ℝ)) :
    MaterialGridMeanData (q := q) j β basis site phase wave r m rates raw U V Z i := by
  refine ⟨count,means,value,error,movement,remaining,position,comparison,?_⟩
  intro l hl
  obtain ⟨«D»⟩ := sources l hl
  have jets := materialGridMeanJets_of_normalSources (q := q) j β basis site phase wave r m rates raw i means
    «D».owner «D».rank «D».chart width «D».body «D».support «D».kernel «D».germ (fun _ _ ↦ «D».source)
    (fun l' hl' b z hz ↦ by
      have eq : l' = l := Fin.ext (congrArg (fun a : Fin 3 ↦ a.val) (hl'.trans hl.symm))
      subst l'
      exact «D».price b z hz)
  exact jets l hl

end NormalSources

#print axioms SpatialQuarticHistory.family_fields
#print axioms PhysicalIterationStandard.exists_spatial_quartic_of_finite_law
#print axioms spatialGrowingPrimaryCover
#print axioms PhysicalIterationStandard.exists_spatial_lattice_quartic
#print axioms MaterialGridMeanData.of_spatialNormalSources
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 140000

variable {κ «ι» J S F Cut M : Type*} {n q : ℕ} [DecidableEq κ] [DecidableEq Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
variable [Fintype J] [DecidableEq J] [Fintype «ι»] [T2Space M]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)

/-- Singleton outputs ensure that the selected means and modes recover the
original four weights, including those used in the forcing tensors. -/
theorem feedbackComponents_of_fixed_weights
    {L : MixedPhysicalSite κ «ι» n M} {m : ℕ} {K fee : Fin 4 → ℝ≥0}
    (W : Fin 4 → QuarticWeight n M)
    (solved : ∀ i, QuarticComponentSolve L.chart L.obs i
      ((QuarticPacketFamily.ofWeights W).forcing L.demand i) L.reference m
      (Real.sqrt L.amplitude) L.σ L.amplitude L.δ (K i) (fee i) {W i}) :
    ∃ parts : FeedbackComponentWeights L m K fee, parts.weights = W := by
  classical
  choose count «D» means modes singleton movement comparison first modesReady using solved
  choose meansChosen inMean meanReady using first
  choose modesChosen inModes modeReady using fun i ↦ modesReady i (meansChosen i) (inMean i) (meanReady i)
  have exactWeights : (fun i ↦ QuarticWeight.fromComponents («D» i).wavelength (meansChosen i) (modesChosen i)) = W :=
    funext fun i ↦ singleton i ⟨meansChosen i,inMean i,modesChosen i,inModes i,rfl⟩
  refine ⟨{ count := count, data := «D», mean := meansChosen, modes := modesChosen, meanReady := ?_, modeReady := modeReady,
            movement := movement, comparison := comparison },exactWeights⟩
  intro i
  change («D» i).MeanReady L.chart L.obs ((QuarticPacketFamily.ofWeights
    (fun t ↦ QuarticWeight.fromComponents («D» t).wavelength (meansChosen t) (modesChosen t))).forcing L.demand i)
    L.reference L.σ L.δ m (meansChosen i)
  rw [exactWeights]
  exact meanReady i

/-- Charge the extra factor to the unused part of the seed exponent. -/
private theorem spatial_mode_sums_at_unit_price {h A g B K E₀ S₀ velocity error loss : ℝ} {L r : ℕ}
    (hh : 0 < h) (h1 : h ≤ 1) (hA : 0 ≤ A) (smallA : A ≤ 1/100)
    (hr : r ≤ 2) (hB : 0 ≤ B) (hK : 0 ≤ K) (hE : 0 ≤ E₀)
    (reserve : loss ≤ 1/160) (depth : 3 ≤ g*((L+1 : ℕ) : ℝ))
    (move : K*B*h^(3/160:ℝ) ≤ 1) (last : E₀*B*h^(3/160:ℝ) ≤ 1) :
    let v := h^A
    let i := r+1
    S₀ ≤ B*h^(-loss)*v^(-3*(r : ℝ)/2) →
    velocity ≤ K*v^(-3/2 : ℝ)*S₀ →
    error ≤ E₀*h^(g*((L+1 : ℕ) : ℝ))*S₀ →
    (Real.sqrt h)^(i+1)*velocity ≤ 1 * (h^(((i : ℝ)+1)/2-1/40)*v^(-3*(i : ℝ)/2)) ∧
    (Real.sqrt h)^(i+1)*error ≤ 1*h^(2+1/8 : ℝ) := by
  intro v i active movement residual
  have charged : S₀ ≤ (B*h^(3/160:ℝ))*h^(-(loss+3/160))*v^(-3*(r : ℝ)/2) := by
    rw [mul_assoc B,←Real.rpow_add hh,show (3:ℝ)/160 + -(loss+3/160) = -loss by ring]
    exact active
  have entered : loss+3/160 ≤ 1/40 := by linarith only [reserve]
  have paid := integerReturn_quartic_purchase (r:=r) (L:=L) hh h1 hA smallA hr
    (mul_nonneg hB (Real.rpow_nonneg hh.le _)) hK hE entered depth charged movement residual
  rw [mul_assoc] at move last
  have vv : 0 < v := Real.rpow_pos_of_pos hh _
  exact ⟨paid.1.trans (mul_le_mul_of_nonneg_right move
      (mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg vv.le _))),
    paid.2.trans (mul_le_mul_of_nonneg_right last (Real.rpow_nonneg hh.le _))⟩

section ReturnPrices

variable {L : MixedPhysicalSite κ «ι» n M} {R : MixedInverseRates} {c : MixedStageRates} {m depth : ℕ}
  {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3} {cover : MixedPrimaryCover L U}

/-- The two mean charges cost at most three each. The amplitude gain
pays for the modes at this return's own depth. -/
def mixedReturnFitsFour (L : MixedPhysicalSite κ «ι» n M) (R : MixedInverseRates)
    (c : MixedStageRates) (m depth : ℕ) (i : Fin 3) (rate loss : ℝ) : Prop :=
  let bill := mixedChainPrices (q:=q) j β basis L R c m depth (i.val+2) rate
  c.cutLoss+((i.val+2:ℕ):ℝ)*loss+c.seedLoss ≤ 1/160 ∧
  (c.meanMovement:ℝ) ≤ 3 ∧ (c.meanError:ℝ) ≤ 3 ∧
  bill.1*L.amplitude^(3/160:ℝ) ≤ 1 ∧ bill.2*L.amplitude^(3/160:ℝ) ≤ 1

/-- Retain the chosen finite normal mean and both quadratures at price four.
The previous outputs in the forcing are unchanged. -/
theorem componentSolve_of_discounted_return
    (S₀ : MixedStageInput (Cut:=Cut) (q:=q) j β basis L R c m depth U V Z i cover)
    (paid : mixedReturnFitsFour (q:=q) j β basis L R c m depth i cover.countRate cover.loss)
    (priorB : 1 ≤ i.val → L.uses V (L.forcing U U U 0))
    (priorC : 2 ≤ i.val → L.uses Z (L.forcing U V U 1)) :
    QuarticComponentSolve L.chart L.obs i.succ (mixedLowerForcing L.demand U.weight V.weight Z.weight i)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 4 4 {(S₀.output j β basis).weight} := by
  obtain ⟨tight,move,last,discount⟩ := paid
  let fees := mixedUnitFees (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis R m depth
  let «D» := S₀.data j β basis
  let H := mixedLowerForcing L.demand U.weight V.weight Z.weight i
  let P := finiteNormalMean Finset.univ S₀.summands
  let modes := fun a ↦ (S₀.piece j β basis a).paid.mode
  have physicalMean := QuarticComponentData.MeanReady.of_normalized_reference «D» L.chart L.obs H L.scale L.reference
    L.smooth L.slope L.δ m P (S₀.paidMean j β basis)
  have sums (b : «ι») (z : E n) (hz : z ∈ L.obs b) (k : ℕ) (hk : k ≤ m) := by
    have spec := mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
    have C₀ : 0 ≤ fees.1 := zero_le_one.trans spec.1
    have K₀ : 0 ≤ fees.2 := spec.2.1
    have hT : 0 ≤ L.transition m := zero_le_one.trans (L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside m).1
    have hv : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
    have nonnegM : 0 ≤ mixedMovementPrice (L.transition m) c.determinant fees.2 m depth := by
      dsimp only [mixedMovementPrice,packetTransitionPrice]; positivity
    have nonnegE : 0 ≤ mixedLastPrice (L.transition m) fees.1 c.determinant fees.2 m depth := by
      dsimp only [mixedLastPrice,packetTransportPrice]; positivity
    have bound := mixedComponentData_charges S₀.words j L.chart depth m L.positive L.slope_le hv spec.1 K₀
      c.determinant.2 hT S₀.smallGain (fun a ↦ (S₀.geometry a).seed_pos.le) S₀.band S₀.meanValue S₀.meanError b z
    let B := (c.cut:ℝ)*(1+2*(cover.countRate:ℝ))^(i.val+2)*c.seed
    have discounted (a x : ℝ) (ha : 0 ≤ a) (hf : (a+x)*L.amplitude^(3/160:ℝ) ≤ 1) :
        x*L.amplitude^(3/160:ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha)
        (Real.rpow_nonneg L.positive.le _)).trans hf
    exact spatial_mode_sums_at_unit_price (r := i.val) (L := depth) L.positive L.small
      L.exponent_nonneg L.exponent_small (by omega)
      (show 0 ≤ B by dsimp only [B]; positivity)
      nonnegM nonnegE tight S₀.depthGain
      (discounted _ _ c.meanMovement.property discount.1)
      (discounted _ _ c.meanError.property discount.2)
      (S₀.seedSum j β basis b z hz priorB priorC) bound.1 (bound.2 k hk)
  have hv : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have combined (x : ℝ) : 3*x + 1*x = 4*x := by ring
  refine ⟨S₀.count,«D»,{P},fun _ a ↦ {modes a},?_,?_,?_,⟨P,rfl,physicalMean⟩,?_⟩
  · rintro W ⟨P',hp,V',hv',eq⟩
    have ep : P' = P := hp
    have ev : V' = modes := funext fun a ↦ hv' a
    subst P' V'
    exact eq
  · intro b z hz
    have bound := (S₀.meanMovement b z hz).trans (mul_le_mul_of_nonneg_right move
      (mul_nonneg (Real.rpow_nonneg L.positive.le _) (Real.rpow_nonneg hv.le _)))
    rw [abs_of_nonneg (Real.sqrt_nonneg _),mul_add]
    exact (add_le_add bound (sums b z hz 0 (Nat.zero_le m)).1).trans_eq
      (combined _)
  · intro b z hz k hk
    have bound := (S₀.meanLast b z hz k hk).trans
      (mul_le_mul_of_nonneg_right last (Real.rpow_nonneg L.positive.le _))
    rw [abs_of_nonneg (Real.sqrt_nonneg _),mul_add]
    exact (add_le_add bound (sums b z hz k hk).2).trans_eq
      (combined _)
  · intro _ _ _ a
    exact ⟨modes a,rfl,(S₀.paidModes j β basis a).1⟩

end ReturnPrices

/-- The quadratic, cubic and quartic returns may have different depths.
Restrict each solved field to the common observation grade only after
paying for its own modes. All four mean equations then use the same family. -/
theorem feedbackComponents_of_discounted_returns
    {L : MixedPhysicalSite κ «ι» n M} {m d d₂ d₃ d₄ : ℕ}
    {U : MixedPhysicalWeight κ n M} {cover : MixedPrimaryCover L U}
    {R₂ R₃ R₄ : MixedInverseRates} {c₂ c₃ c₄ : MixedStageRates}
    (primary : PrimaryFeedbackComponents L m 1 1) (same : primary.selected = U)
    (second : MixedStageInput (Cut:=Cut) (q:=q) j β basis L R₂ c₂ (quarticFeedbackBase m d 0) d₂ U U U 0 cover)
    (third : MixedStageInput (Cut:=Cut) (q:=q) j β basis L R₃ c₃ (quarticFeedbackBase m d 1) d₃
      U (second.output j β basis) U 1 cover)
    (fourth : MixedStageInput (Cut:=Cut) (q:=q) j β basis L R₄ c₄ (quarticFeedbackBase m d 2) d₄
      U (second.output j β basis) (third.output j β basis) 2 cover)
    (pay₂ : mixedReturnFitsFour (q:=q) j β basis L R₂ c₂ (quarticFeedbackBase m d 0) d₂ 0 cover.countRate cover.loss)
    (pay₃ : mixedReturnFitsFour (q:=q) j β basis L R₃ c₃ (quarticFeedbackBase m d 1) d₃ 1 cover.countRate cover.loss)
    (pay₄ : mixedReturnFitsFour (q:=q) j β basis L R₄ c₄ (quarticFeedbackBase m d 2) d₄ 2 cover.countRate cover.loss) :
    ∃ parts : FeedbackComponentWeights L m (fun _ ↦ 4) (fun _ ↦ 4),
      parts.weights = ![U.weight,(second.output j β basis).weight,(third.output j β basis).weight,
        (fourth.output j β basis).weight] := by
  subst U
  have width : 0 ≤ L.δ := Real.rpow_nonneg L.positive.le _
  have use₂ := second.uses_source j β basis
  have use₃ := third.uses_source j β basis
  have s₂ := componentSolve_of_discounted_return j β basis second pay₂ (fun h ↦ by omega) (fun h ↦ by omega)
  have s₃ := componentSolve_of_discounted_return j β basis third pay₃ (fun _ ↦ use₂) (fun h ↦ by omega)
  have s₄ := componentSolve_of_discounted_return j β basis fourth pay₄ (fun _ ↦ use₂) (fun _ ↦ use₃)
  have one : ((1:ℝ≥0):ℝ) ≤ ((4:ℝ≥0):ℝ) := by norm_num
  have four : (4:ℝ) ≤ ((4:ℝ≥0):ℝ) := by norm_num
  apply feedbackComponents_of_fixed_weights
  intro i
  fin_cases i
  · exact quarticComponentSolve_retain_field primary.componentSolve le_rfl L.positive.le width
      one one rfl
  · exact quarticComponentSolve_retain_field s₂ (quarticFeedbackBase_ge m d 0) L.positive.le width four four rfl
  · exact quarticComponentSolve_retain_field s₃ (quarticFeedbackBase_ge m d 1) L.positive.le width four four rfl
  · exact quarticComponentSolve_retain_field s₄ (quarticFeedbackBase_ge m d 2) L.positive.le width four four rfl

#print axioms feedbackComponents_of_fixed_weights
#print axioms mixedReturnFitsFour
#print axioms componentSolve_of_discounted_return
#print axioms feedbackComponents_of_discounted_returns

end CriticalEmbedding.Convergence
end


noncomputable section
namespace CriticalEmbedding.Endpoint

open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Phase1 Correction.Phase1 Convergence Convergence.Smoothing Installation
open scoped BigOperators ContDiff Topology NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {n q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- Insert an arbitrary smooth stress covector on an already funded room.
Only the forcing changes. Projecting it to the row space leaves the placed
position unchanged and gives an active reading with the exact kernel remainder. -/
theorem NormalMeanChart.exists_funded_row_placement
    {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    (N : NormalMeanChart S q F e σ) (chart : e ∈ maximalAtlas IM ∞ M)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (hσ : σ ≠ 0)
    (mask : M → ℝ) (reg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask)
    (src : tsupport mask ⊆ e.source) (mapped : N.support = e '' tsupport mask)
    (ψ : X → StrongDual ℝ S) (hψ : ContDiffOn ℝ ∞ ψ N.domain) :
    let force := fun z ↦ mask (e.symm z) • ψ z
    let read := fun u v z ↦
      let t := N.stress.symm (symmetricSquareProduct X u v)
      force z t - force z (N.kernelPart z t)
    ∃ P : QuarticMeanField n M, tsupport P.field ⊆ tsupport mask ∧
      (∀ z ∈ N.domain, P.field ∘ (e.symm : X → M) =ᶠ[𝓝 z] fun y ↦
        N.frame y ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm
          ((-1/2 : ℝ) • metricRowCoefficient (N.metric y) (N.row y) (force y)))) ∧
      NormalMeanReading F e σ P N.domain read ∧
      ∀ z ∈ N.domain, ∀ u v : X,
        let t := N.stress.symm (symmetricSquareProduct X u v)
        quarticPacketComponent e u v (linearStrain (I:=IM) σ F P.field) z +
          force z (N.kernelPart z t) = force z t := by
  intro force read
  have cut : ContDiffOn ℝ ∞ (fun z ↦ mask (e.symm z)) N.domain :=
    ((reg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas chart)).contDiffOn).mono N.inside
  let actual : NormalMeanChart S q F e σ := { N with
    forcing := force
    forcingSmooth := cut.smul hψ
    vanishes := by
      intro z hz off
      have away : e.symm z ∉ tsupport mask := by
        intro hit
        apply off
        rw [mapped]
        exact ⟨e.symm z,hit,e.right_inv (N.inside hz)⟩
      change mask (e.symm z) • ψ z = 0
      rw [image_eq_zero_of_notMem_tsupport away,zero_smul] }
  obtain ⟨P,support,germ⟩ := actual.exists_placed chart
  have reading : NormalMeanReading F e σ P N.domain read := by
    refine NormalMeanReading.active (RealizedNormalMean.rowPartChart actual) Subset.rfl ?_ ?_
    · intro z hz
      exact (germ z hz).self_of_nhds.trans (RealizedNormalMean.rowPartChart_position actual z hz).symm
    · intro z _ t ht
      exact RealizedNormalMean.rowPartChart_annihilates actual (z:=z) t ht
  refine ⟨P,?_,germ,reading,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := support hx
    change y ∈ N.support at hy
    rw [mapped] at hy
    obtain ⟨p,hp,rfl⟩ := hy
    rw [e.left_inv (src hp)]
    exact hp
  intro z hz u v t
  rw [reading.eq_strain smooth chart hσ N.openDomain z hz u v]
  exact sub_add_cancel _ _

#print axioms CriticalEmbedding.Endpoint.NormalMeanChart.exists_funded_row_placement

end CriticalEmbedding.Endpoint
end


noncomputable section
namespace CriticalEmbedding.Convergence

open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Correction.Phase1 Installation Smoothing
open scoped ContDiff Topology BigOperators

variable {n : ℕ} {κ idx M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype idx]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)

/-- The discrepancy at weight two splits between the kernel contribution
and the sampled primary metric. The intermediate scalar is shared by both
estimates, whose open neighborhoods may be different. -/
theorem secondMeanReady_of_kernel_estimates
    (site : MixedPhysicalSite κ idx n M) (W : Fin 4 → QuarticWeight n M)
    {m N : ℕ} (data : QuarticComponentData n idx N) (mean : QuarticMeanField n M)
    (residual : idx → X → X → X → ℝ)
    (balance : ∀ b z, z ∈ (site.chart b).target → ∀ u v,
      quarticPacketComponent (site.chart b) u v site.demand.val z -
        quarticPacketComponent (site.chart b) u v (linearStrain (I:=IM) site.σ site.reference mean.field) z =
        residual b u v z)
    (value : ∀ b z, z ∈ site.obs b →
      meanObservationPrice (mean.field ∘ ((site.chart b).symm : X → M)) z m site.δ ≤ data.meanValue b z)
    (estimates : ∀ b z, z ∈ site.obs b → ∀ k ≤ m, ∀ u v : X,
      ∃ (continuum : X → ℝ) (slow fast : ℝ), slow + fast ≤ data.meanError b z k * (‖u‖*‖v‖) ∧
        Nonempty (QuarticComponentJet (fun y ↦ residual b u v y - continuum y) z k site.δ slow) ∧
        Nonempty (QuarticComponentJet (fun y ↦
          quarticPacketComponent (site.chart b) u v (inducedMetric (I:=IM) (W 0).field) y +
            (∑ a, (data.carrier b a y * data.principal b a u v y).re) - continuum y) z k site.δ fast)) :
    data.MeanReady site.chart site.obs ((QuarticPacketFamily.ofWeights W).forcing site.demand 1)
      site.reference site.σ site.δ m mean := by
  intro b z hz
  have target : z ∈ (site.chart b).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz
  have hδ : 0 ≤ site.δ := Real.rpow_nonneg site.positive.le _
  have native := nativePacketBound_meanObservation mean (site.chart b) z target m site.δ hδ
  refine ⟨⟨native.1.trans (value b z hz),fun i hi ↦ (native.2 i hi).trans (value b z hz)⟩,?_⟩
  intro k hk u v
  obtain ⟨a,slow,fast,paid,⟨p⟩,⟨q⟩⟩ := estimates b z hz k hk u v
  let e := site.chart b
  let O := p.window ∩ q.window ∩ e.target
  have hO : IsOpen O := (p.isOpen.inter q.isOpen).inter e.open_target
  have hit : z ∈ O := ⟨⟨p.mem,q.mem⟩,target⟩
  let f := fun y ↦ residual b u v y - a y
  let g := fun y ↦ quarticPacketComponent e u v (inducedMetric (I:=IM) (W 0).field) y +
    (∑ t, (data.carrier b t y * data.principal b t u v y).re) - a y
  have fp : ContDiffWithinAt ℝ k f O z := p.reg.mono fun _ hy ↦ hy.1.1
  have gq : ContDiffWithinAt ℝ k g O z := q.reg.mono fun _ hy ↦ hy.1.2
  let err := fun y ↦ quarticPacketComponent e u v (quarticSecondForcing site.demand (W 0)) y -
    quarticPacketComponent e u v (linearStrain (I:=IM) site.σ site.reference mean.field) y -
    ∑ t, (data.carrier b t y * data.principal b t u v y).re
  have eq : EqOn err (f - g) O := by
    intro y hy
    have sub : quarticPacketComponent e u v (quarticSecondForcing site.demand (W 0)) y =
        quarticPacketComponent e u v site.demand.val y -
        quarticPacketComponent e u v (inducedMetric (I:=IM) (W 0).field) y := rfl
    simp only [err,f,g,Pi.sub_apply,sub,← balance b y hy.2 u v,e]
    ring
  change Nonempty (QuarticComponentJet err z k site.δ (data.meanError b z k * (‖u‖*‖v‖)))
  refine ⟨⟨O,hO,hit,(fp.sub gq).congr_of_mem (fun _ hy ↦ eq hy) hit,?_⟩⟩
  change site.δ^k * ‖iteratedFDerivWithin ℝ k err O z‖ ≤ _
  rw [eq.iteratedFDerivWithin (𝕜:=ℝ) k hit,iteratedFDerivWithin_sub_apply fp gq hO.uniqueDiffOn hit]
  apply le_trans _ paid
  calc
    _ ≤ site.δ^k * (_ + _) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg hδ _)
    _ ≤ slow+fast := by rw [mul_add]; exact add_le_add (p.restrict_bound hO hit) (q.restrict_bound hO hit)

#print axioms secondMeanReady_of_kernel_estimates
end CriticalEmbedding.Convergence
end

noncomputable section
namespace CriticalEmbedding.Convergence

open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Correction.Phase1 Installation Smoothing
open scoped ContDiff Topology BigOperators Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {κ idx M I : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M] [Fintype idx] [Fintype I]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)

/-- One finite price for each observed room position and its derivatives.
This compactness estimate is for the already chosen fields at one site. -/
theorem exists_funded_mean_room_bound (site : MixedPhysicalSite κ idx n M)
    (means : I → QuarticMeanField n M) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b z, z ∈ site.obs b → ∀ l : I, ∀ k ≤ m+3,
      site.δ^(k-1) * ‖iteratedFDeriv ℝ k ((means l).field ∘ ((site.chart b).symm : X → M)) z‖ ≤ C := by
  let T := fun a : idx × I ↦ site.obs a.1
  let f := fun a : idx × I ↦ (means a.2).field ∘ ((site.chart a.1).symm : X → M)
  have compact (a : idx × I) : IsCompact (T a) :=
    nativeOuterCutoff_hasCompactSupport (site.atlas.compactCutoff a.1) _ _
  have regular (a : idx × I) (z : X) (hz : z ∈ T a) : ContDiffAt ℝ ∞ (f a) z := by
    have target : z ∈ (site.chart a.1).target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a.1) _ _ hz
    have chart : site.chart a.1 ∈ maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart a.1) (site.center a.1) site.scale
    exact ((means a.2).smooth.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas chart target)).contDiffAt
  obtain ⟨C,nn,price⟩ := exists_compact_coefficient_jet_price T compact f regular 0 (m+3)
  refine ⟨C,nn,?_⟩
  intro b z hz l k hk
  have pos : 0 ≤ site.δ := Real.rpow_nonneg site.positive.le _
  have small : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ pos small)).trans (price (b,l) k hk z hz)

/-- Only rooms whose masks meet the observer contribute. All derivative
orders in the price belong to the same finite sum of placed fields. -/
theorem funded_mean_value_of_room_jets (site : MixedPhysicalSite κ idx n M)
    (means : I → QuarticMeanField n M) (mask : I → M → ℝ)
    (supp : ∀ l, tsupport (means l).field ⊆ tsupport (mask l))
    (m : ℕ) (cost : I → idx → X → ℝ)
    (jets : ∀ b z, z ∈ site.obs b → ∀ l, (site.chart b).symm z ∈ tsupport (mask l) →
      ∀ k ≤ m+3, site.δ^(k-1) * ‖iteratedFDeriv ℝ k
        ((means l).field ∘ ((site.chart b).symm : X → M)) z‖ ≤ cost l b z) :
    ∀ b z, z ∈ site.obs b →
      meanObservationPrice ((finiteNormalMean Finset.univ means).field ∘ ((site.chart b).symm : X → M)) z m site.δ ≤
        ((m+3:ℕ):ℝ) * ∑ l, if (site.chart b).symm z ∈ tsupport (mask l) then cost l b z else 0 := by
  intro b z hz
  let ob := site.chart b
  let x := ob.symm z
  let f := fun l ↦ (means l).field ∘ (ob.symm : X → M)
  let C := fun l ↦ if x ∈ tsupport (mask l) then cost l b z else 0
  have target : z ∈ ob.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz
  have chart : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
  have regular (l : I) : ContDiffAt ℝ ∞ (f l) z :=
    ((means l).smooth.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas chart target)).contDiffAt
  have positive : 0 ≤ site.δ := Real.rpow_nonneg site.positive.le _
  have oneRoom (l : I) (k : ℕ) (hk : k ≤ m+3) :
      site.δ^(k-1) * ‖iteratedFDeriv ℝ k (f l) z‖ ≤ C l := by
    by_cases live : x ∈ tsupport (mask l)
    · rw [show C l = cost l b z from if_pos live]
      exact jets b z hz l live k hk
    · have off : x ∉ tsupport (means l).field := fun hit ↦ live (supp l hit)
      rw [show C l = 0 from if_neg live]
      cases k with
      | zero =>
        rw [norm_iteratedFDeriv_zero,show f l z = 0 from (show (means l).field x = 0 from image_eq_zero_of_notMem_tsupport off),
          norm_zero,mul_zero]
      | succ k =>
        rw [show iteratedFDeriv ℝ (k+1) (f l) z = 0 from placedNormalMean_zero_off site (means l) b z hz off k,
          norm_zero,mul_zero]
  have sumBound (k : ℕ) (hk : k ≤ m+3) :
      site.δ^(k-1) * ‖iteratedFDeriv ℝ k (∑ l, f l) z‖ ≤ ∑ l, C l := by
    have reg (l : I) (_ : l ∈ (Finset.univ : Finset I)) : ContDiffAt ℝ k (f l) z :=
      (regular l).of_le (by simp)
    rw [iteratedFDeriv_sum_apply reg]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg positive _)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ ↦ oneRoom l k hk
  have orig : (finiteNormalMean Finset.univ means).field ∘ (ob.symm : X → M) = ∑ l, f l := by
    funext y
    simp only [finiteNormalMean,Function.comp_apply,Finset.sum_apply,f]
  change meanObservationPrice ((finiteNormalMean Finset.univ means).field ∘ (ob.symm : X → M)) z m site.δ ≤
    ((m+3:ℕ):ℝ) * ∑ l, C l
  rw [orig]
  unfold meanObservationPrice
  apply max_le
  · have value : ‖(∑ l, f l) z‖ ≤ ∑ l, C l := by
      simpa only [Nat.zero_sub,pow_zero,one_mul,norm_iteratedFDeriv_zero] using sumBound 0 (Nat.zero_le _)
    exact value.trans (le_mul_of_one_le_left ((norm_nonneg _).trans value)
      (by exact_mod_cast (by omega : 1 ≤ m+3)))
  · calc
      _ ≤ ∑ _i : Fin (m+3), ∑ l, C l := by
        refine Finset.sum_le_sum ?_
        intro i _
        rw [norm_iteratedFDeriv_fderiv]
        exact sumBound (i.val+1) i.isLt
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]

#print axioms exists_funded_mean_room_bound
#print axioms funded_mean_value_of_room_jets

/-- Compactness gives a common bound at the fixed site. Its multiplicity
is the number of room supports at the observed point. -/
theorem exists_funded_mean_value (site : MixedPhysicalSite κ idx n M)
    (means : I → QuarticMeanField n M) (mask : I → M → ℝ)
    (supp : ∀ l, tsupport (means l).field ⊆ tsupport (mask l)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b z, z ∈ site.obs b →
      meanObservationPrice ((finiteNormalMean Finset.univ means).field ∘ ((site.chart b).symm : X → M)) z m site.δ ≤
        ((m+3:ℕ):ℝ) * (((Finset.univ.filter fun l ↦ (site.chart b).symm z ∈ tsupport (mask l)).card:ℝ) * C) := by
  obtain ⟨C,nn,room⟩ := exists_funded_mean_room_bound site means m
  refine ⟨C,nn,?_⟩
  intro b z hz
  have value := funded_mean_value_of_room_jets site means mask supp m (fun _ _ _ ↦ C)
    (fun i y hy l _ ↦ room i y hy l) b z hz
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at value
  exact value

#print axioms exists_funded_mean_value

/-- The second weight uses the original symbols, wavelengths and mode fees.
The occupied room costs determine its mean value. The last identity
gives the exact movement rate of this measured value. -/
theorem secondMeanReady_of_funded_room_jets
    (site : MixedPhysicalSite κ idx n M) (W : Fin 4 → QuarticWeight n M)
    {m N : ℕ} (data : QuarticComponentData n idx N)
    (means : I → QuarticMeanField n M) (mask : I → M → ℝ)
    (supp : ∀ l, tsupport (means l).field ⊆ tsupport (mask l))
    (cost : I → idx → X → ℝ)
    (jets : ∀ b z, z ∈ site.obs b → ∀ l, (site.chart b).symm z ∈ tsupport (mask l) →
      ∀ k ≤ m+3, site.δ^(k-1) * ‖iteratedFDeriv ℝ k
        ((means l).field ∘ ((site.chart b).symm : X → M)) z‖ ≤ cost l b z)
    (residual : idx → X → X → X → ℝ)
    (balance : ∀ b z, z ∈ (site.chart b).target → ∀ u v,
      quarticPacketComponent (site.chart b) u v site.demand.val z -
        quarticPacketComponent (site.chart b) u v (linearStrain (I:=IM) site.σ site.reference
          (finiteNormalMean Finset.univ means).field) z = residual b u v z)
    (estimates : ∀ b z, z ∈ site.obs b → ∀ k ≤ m, ∀ u v : X,
      ∃ (continuum : X → ℝ) (slow fast : ℝ), slow + fast ≤ data.meanError b z k * (‖u‖*‖v‖) ∧
        Nonempty (QuarticComponentJet (fun y ↦ residual b u v y - continuum y) z k site.δ slow) ∧
        Nonempty (QuarticComponentJet (fun y ↦
          quarticPacketComponent (site.chart b) u v (inducedMetric (I:=IM) (W 0).field) y +
            (∑ a, (data.carrier b a y * data.principal b a u v y).re) - continuum y) z k site.δ fast)) :
    let amount := fun b z ↦ ((m+3:ℕ):ℝ) * ∑ l,
      if (site.chart b).symm z ∈ tsupport (mask l) then cost l b z else 0
    let priced := { data with meanValue := amount }
    priced.MeanReady site.chart site.obs ((QuarticPacketFamily.ofWeights W).forcing site.demand 1)
      site.reference site.σ site.δ m (finiteNormalMean Finset.univ means) ∧
    ∀ b z, (Real.sqrt site.amplitude)^2 * priced.meanValue b z =
      (amount b z * site.amplitude^(1/40:ℝ) * site.δ^(3/2:ℝ)) *
        (site.amplitude^(((1:ℝ)+1)/2-1/40) * site.δ^(-3*(1:ℝ)/2)) := by
  intro amount priced
  refine ⟨secondMeanReady_of_kernel_estimates (m:=m) site W priced
    (finiteNormalMean Finset.univ means) residual balance
    (funded_mean_value_of_room_jets site means mask supp m cost jets) estimates,?_⟩
  intro b z
  have dp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have split : site.amplitude^(1/40:ℝ) * site.amplitude^(((1:ℝ)+1)/2-1/40) = site.amplitude := by
    rw [← Real.rpow_add site.positive,show (1/40:ℝ)+((1+1:ℝ)/2-1/40) = 1 by norm_num,Real.rpow_one]
  have cancel : site.δ^(3/2:ℝ) * site.δ^(-3*(1:ℝ)/2) = 1 := by
    rw [← Real.rpow_add dp,show (3/2:ℝ)+(-3*1/2) = 0 by norm_num,Real.rpow_zero]
  rw [Real.sq_sqrt site.positive.le]
  change site.amplitude * amount b z = _
  calc
    _ = amount b z * (site.amplitude^(1/40:ℝ) * site.amplitude^(((1:ℝ)+1)/2-1/40)) *
        (site.δ^(3/2:ℝ) * site.δ^(-3*(1:ℝ)/2)) := by rw [split,cancel,mul_one,mul_comm]
    _ = _ := by ring

#print axioms secondMeanReady_of_funded_room_jets

end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

private theorem spatial_split_payment {A : Type*} [Fintype A] (f : A → ℝ) (p : A → Prop)
    [DecidablePred p] {a t r : ℝ} (mean : t*a ≤ 3*r)
    (single : t*(∑ j with p j, f j) ≤ r) (mixed : t*(∑ j with ¬ p j, f j) ≤ r) :
    t*(a+∑ j, f j) ≤ 5*r := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p f,mul_add,mul_add]
  linarith only [mean,single,mixed]

variable {κ «ι» M : Type*} {n N : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Tensor" => TensorSection (I:=𝓘(ℝ,E n)) (M:=M)

def quarticModeBill (L : Site) (i : Fin 4) (m : ℕ)
    («D» : QuarticComponentData n «ι» N) (keep : Fin N → Prop) [DecidablePred keep] : Prop :=
  ∀ b z, z ∈ L.obs b →
    (Real.sqrt L.amplitude)^(i.val+1)*(∑ a with keep a, «D».packetValue b z a) ≤
      L.amplitude^(((i.val:ℝ)+1)/2-1/40)*L.δ^(-3*(i.val:ℝ)/2) ∧
    ∀ k ≤ m, (Real.sqrt L.amplitude)^(i.val+1)*(∑ a with keep a, «D».packetError b z k a) ≤
      L.amplitude^(2+1/8:ℝ)

#print axioms quarticModeBill
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ «ι» M Cut : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M

/-- One physical partition and its complete selected spectrum, before
deciding which inverse will solve each nonzero frequency. -/
structure RegisteredGridSpectrum (L : Site) (U V Z : Weight) (i : Fin 3) (Cut : Type*) where
  origin : Cut → «ι»
  palette : Cut → Finset κ
  body : Cut → Set X
  partition : SmoothPartitionOfUnity Cut IM M univ
  support : ∀ c y, y ∈ body c → ∀ u v, IntegerTableOn (palette c) (i.val+2)
    (L.forcing U V Z i (origin c) u v y)
  carries : ∀ c x, partition c x ≠ 0 → x ∈ (L.chart (origin c)).source ∧
    L.chart (origin c) x ∈ body c

namespace RegisteredGridSpectrum
variable {L : MixedPhysicalSite κ «ι» n M} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
  (A : RegisteredGridSpectrum L U V Z i Cut)

def labels (c : Cut) : Finset (κ →₀ ℤ) :=
  selectedReturnWordSet (A.palette c) (i.val+2) (A.body c) (L.forcing U V Z i (A.origin c))

abbrev count := Fintype.card (MixedGridEntries A.labels)

def entry (a : Fin A.count) (b : «ι») (z u v : X) : ℝ :=
  let c := mixedGridCell A.labels a
  let l := mixedGridLabel A.labels a
  let x := (L.chart b).symm z
  let e := L.chart (A.origin c)
  let J := fderiv ℝ ((e : M → X) ∘ ((L.chart b).symm : X → M)) z
  A.partition c x * (materialIntegerPhase l (L.phase (A.origin c)) (L.wavelength (A.origin c)) (e x) *
    foldedIntegerSource (L.forcing U V Z i (A.origin c) (J u) (J v) (e x)) l).re

def reads («D» : QuarticComponentData n «ι» A.count) (a : Fin A.count) : Prop :=
  ∀ b z, z ∈ (L.chart b).target → ∀ u v,
    («D».carrier b a z * «D».principal b a u v z).re =
      (A.entry a b z u v + A.entry a b z v u)/2

variable (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
local notation "live" => site.withMaterialPhases phase wave
variable (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)

theorem principal_sum («D» : QuarticComponentData n «ι» G.count) (read : ∀ a, G.reads «D» a)
    (b : «ι») (z u v : X) (hz : z ∈ ((live).chart b).target) :
    let Q := mixedChartSelection (live).demand U V Z (live).phase (live).wavelength i
    Q.observed b ((live).chart b) z u v - ∑ a, («D».carrier b a z * «D».principal b a u v z).re =
      (mixedChartLift live U V Z i).formalMean b ((live).chart b) u v z := by
  intro Q
  let θ := materialIntegerAngle ((live).phase b) ((live).wavelength b) z
  let f := (live).forcing U V Z i b
  have each (x y : X) : trigRealize θ (f x y z) =
      (f x y z).1 0 + ∑ a, G.entry a b z x y :=
    mixedGrid_physical_fourier_sum site phase wave U V Z i G.origin G.palette G.body G.partition
      G.support G.carries b z x y hz
  have split : (∑ a, («D».carrier b a z * «D».principal b a u v z).re) =
      ((∑ a, G.entry a b z u v) + ∑ a, G.entry a b z v u)/2 := by
    rw [← Finset.sum_add_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ ↦ read a b z hz u v
  obtain ⟨same,realized⟩ := mixedForcing_zero_and_realize_symmetric live U V Z i b z u v
  change (f u v z).1 0 = (f v u z).1 0 at same
  change trigRealize θ (f u v z) = trigRealize θ (f v u z) at realized
  have osc := mixedChartLift_oscillatory live U V Z i b z u v
  change Q.observed b ((live).chart b) z u v -
    (mixedChartLift live U V Z i).formalMean b ((live).chart b) u v z =
      trigRealize θ (f u v z) - (f u v z).1 0 at osc
  rw [split]
  linarith only [each u v,each v u,same,realized,osc]

variable [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M]
  {J S F : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F) (r m : ℕ)
  (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
  (mean : MaterialGridMeanData (q:=q) j β basis site phase wave r m raw cost U V Z i)
local notation "grade" => quarticFeedbackBase m (nativeGridFeedbackDepth n r) i

/-- Recover the full mean germ using every selected principal, preserving
the actual summands of the original angular and spatial quadratures. -/
theorem physical_mean («D» : QuarticComponentData n «ι» G.count)
    (read : ∀ a, G.reads «D» a) (value : «D».meanValue = mean.value) (error : «D».meanError = mean.error) :
    «D».MeanReady (live).chart (live).obs (mixedLowerForcing (live).demand U.weight V.weight Z.weight i)
      (live).reference (live).σ (live).δ grade (finiteNormalMean Finset.univ mean.summands) := by
  let Q := mixedChartSelection (live).demand U V Z (live).phase (live).wavelength i
  let H := mixedLowerForcing (live).demand U.weight V.weight Z.weight i
  refine QuarticComponentData.MeanReady.of_normalized_reference «D» (live).chart (live).obs H (live).scale
    (live).reference (live).smooth (live).slope (live).δ grade _ ?_
  dsimp only [H]
  rw [← mixedChartSelection_tensor (live).demand U V Z (live).phase (live).wavelength i]
  apply meanReady_of_actual_fourier_sampling Q «D» (live).chart (live).obs (live).G
    (contMDiff_const_rescale (live).reference (live).smooth ((live).scale:ℝ)⁻¹)
    (fun b ↦ nativeChart_mem_maximalAtlas ((live).atlas.smoothChart b) _ _)
    (fun b ↦ nativeOuterCutoff_support_in_chart ((live).atlas.supportCutoff b) _ _)
    (live).slope_ne (Real.rpow_nonneg (live).positive.le _) grade Finset.univ mean.summands
  · rw [value]
    exact mean.movement
  intro b z hz k hk u v
  obtain ⟨O,row,continuum,e₁,e₂,op,hit,normal,bound,⟨left⟩,right⟩ := mean.remaining b z hz k hk u v
  rw [error]
  refine ⟨O,row,continuum,e₁,e₂,op,hit,normal,bound,?_,right⟩
  have target := nativeOuterCutoff_support_in_chart ((live).atlas.supportCutoff b)
    ((live).center b) (live).scale hz
  let T := left.window ∩ ((live).chart b).target
  have ot : IsOpen T := left.isOpen.inter ((live).chart b).open_target
  have there : z ∈ T := ⟨left.mem,target⟩
  have same : EqOn (fun x ↦ Q.observed b ((live).chart b) x u v -
      (∑ a, («D».carrier b a x * «D».principal b a u v x).re)-continuum x)
      (fun x ↦ (mixedChartLift live U V Z i).formalMean b ((live).chart b) u v x-continuum x) T := by
    intro x hx
    exact congrArg (fun y ↦ y - continuum x) (principal_sum site phase wave G «D» read b x u v hx.2)
  refine ⟨⟨T,ot,there,?_,?_⟩⟩
  · exact (left.reg.mono Set.inter_subset_left).congr_of_eventuallyEq_of_mem
      (same.eventuallyEq_of_mem self_mem_nhdsWithin) there
  · rw [same.iteratedFDerivWithin (𝕜 := ℝ) k there]
    exact left.restrict_bound ot there

#print axioms principal_sum
#print axioms physical_mean

/-- Use the full selected principal sum for the mean. Pure and mixed
indices provide their own mode germs and pay one unit each. No mixed
inverse is required on an index with a single supporting letter. -/
theorem solve_of_split_modes
    («D» : QuarticComponentData n «ι» G.count)
    (modes : Fin G.count → QuarticModeField n M)
    (read : ∀ a, G.reads «D» a) (value : «D».meanValue = mean.value) (error : «D».meanError = mean.error)
    (move : (cost.meanMovement i:ℝ) ≤ 3) (last : (cost.meanError i:ℝ) ≤ 3)
    (pureModes : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      «D».ModeReady (live).chart (live).obs (live).reference (live).σ (live).δ grade a (modes a))
    (mixedModes : ∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
      «D».ModeReady (live).chart (live).obs (live).reference (live).σ (live).δ grade a (modes a))
    (one : quarticModeBill live i.succ grade «D» (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (many : quarticModeBill live i.succ grade «D» (fun a ↦ 2 ≤ (mixedGridLabel G.labels a).support.card)) :
    let P := finiteNormalMean Finset.univ mean.summands
    QuarticComponentSolve (live).chart (live).obs i.succ
      (mixedLowerForcing (live).demand U.weight V.weight Z.weight i)
      (live).reference m (Real.sqrt (live).amplitude) (live).σ (live).amplitude (live).δ 5 5
      {QuarticWeight.fromComponents «D».wavelength P modes} := by
  intro P
  have full := physical_mean (q:=q) site phase wave G j β basis r m raw cost mean «D» read value error
  have width : 0 ≤ (live).δ := Real.rpow_nonneg site.positive.le _
  have eq : (Finset.univ.filter fun a ↦ ¬ (mixedGridLabel G.labels a).support.card ≤ 1) =
      (Finset.univ.filter fun a ↦ 2 ≤ (mixedGridLabel G.labels a).support.card) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  refine quarticComponentSolve_retain_field (N:=grade) (K:=5) (fee:=5)
    (W:=QuarticWeight.fromComponents «D».wavelength P modes) ?_
    (quarticFeedbackBase_ge m (nativeGridFeedbackDepth n r) i)
    site.positive.le width le_rfl le_rfl rfl
  refine ⟨G.count,«D»,{P},fun _ a ↦ {modes a},?_,?_,?_,⟨P,rfl,full⟩,?_⟩
  · rintro W ⟨P',hp,V',hv,hW⟩
    have ep : P' = P := hp
    have ev : V' = modes := funext fun a ↦ hv a
    subst P' V'
    exact hW
  · intro b z hz
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine spatial_split_payment («D».packetValue b z) (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1)
      ?_ (one b z hz).1 ?_
    · rw [value]
      exact (mean.paidPosition b z hz).trans (mul_le_mul_of_nonneg_right move
        (mul_nonneg (Real.rpow_nonneg site.positive.le _) (Real.rpow_nonneg width _)))
    · rw [eq]
      exact (many b z hz).1
  · intro b z hz k hk
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine spatial_split_payment («D».packetError b z k) (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1)
      ?_ ((one b z hz).2 k hk) ?_
    · rw [error]
      exact (mean.paidError b z hz k hk).trans (mul_le_mul_of_nonneg_right last (Real.rpow_nonneg site.positive.le _))
    · rw [eq]
      exact (many b z hz).2 k hk
  · intro _ _ _ a
    refine ⟨modes a,rfl,?_⟩
    by_cases small : (mixedGridLabel G.labels a).support.card ≤ 1
    · exact pureModes a small
    · exact mixedModes a (by omega)

#print axioms solve_of_split_modes
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M]
  {J S F : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

private abbrev spatialSplitGrade (n r m : ℕ) (i : Fin 3) : ℕ :=
  quarticFeedbackBase m (nativeGridFeedbackDepth n r) i

/-- One selected Fourier partition, with separate obligations on the two
disjoint sets of labels. Each stage below receives the actual preceding
fields, including their means, modes and wavelengths. -/
structure RegisteredSplitStage {q : ℕ} (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F) (site : MixedPhysicalSite κ «ι» n M)
    (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ) (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (U V Z : MixedPhysicalWeight κ n M) (i : Fin 3) (Cut : Type*) [Fintype Cut] where
  spectrum : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut
  mean : MaterialGridMeanData (q:=q) j β basis site phase wave r m raw cost U V Z i
  data : QuarticComponentData n «ι» spectrum.count
  modes : Fin spectrum.count → QuarticModeField n M
  read : ∀ a, spectrum.reads data a
  value : data.meanValue = mean.value
  error : data.meanError = mean.error
  movement : (cost.meanMovement i:ℝ) ≤ 3
  comparison : (cost.meanError i:ℝ) ≤ 3
  singleMode : ∀ a, (mixedGridLabel spectrum.labels a).support.card ≤ 1 →
    data.ModeReady (site.withMaterialPhases phase wave).chart (site.withMaterialPhases phase wave).obs (site.withMaterialPhases phase wave).reference (site.withMaterialPhases phase wave).σ (site.withMaterialPhases phase wave).δ (spatialSplitGrade n r m i) a (modes a)
  mixedMode : ∀ a, 2 ≤ (mixedGridLabel spectrum.labels a).support.card →
    data.ModeReady (site.withMaterialPhases phase wave).chart (site.withMaterialPhases phase wave).obs (site.withMaterialPhases phase wave).reference (site.withMaterialPhases phase wave).σ (site.withMaterialPhases phase wave).δ (spatialSplitGrade n r m i) a (modes a)
  singlePrice : quarticModeBill (site.withMaterialPhases phase wave) i.succ (spatialSplitGrade n r m i) data
    (fun a ↦ (mixedGridLabel spectrum.labels a).support.card ≤ 1)
  mixedPrice : quarticModeBill (site.withMaterialPhases phase wave) i.succ (spatialSplitGrade n r m i) data
    (fun a ↦ 2 ≤ (mixedGridLabel spectrum.labels a).support.card)

namespace RegisteredSplitStage

def output {q : ℕ} {j : S ≃ₗ[ℝ] SymmetricSquare (E n)} {β : Module.Basis J ℝ (StrongDual ℝ (E n))}
    {basis : Module.Basis J ℝ F} {site : MixedPhysicalSite κ «ι» n M}
    {phase : κ → M → ℝ} {wave : κ → ℝ} {r m : ℕ} {raw : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3} {Cut : Type*} [Fintype Cut]
    (A : RegisteredSplitStage (q:=q) j β basis site phase wave r m raw cost U V Z i Cut) : MixedPhysicalWeight κ n M :=
  let placed := finiteNormalMean Finset.univ A.mean.summands
  let assembled := QuarticWeight.fromComponents A.data.wavelength placed A.modes
  ⟨assembled, fun a ↦ mixedGridLabel A.spectrum.labels a⟩

theorem solve {q : ℕ} {j : S ≃ₗ[ℝ] SymmetricSquare (E n)} {β : Module.Basis J ℝ (StrongDual ℝ (E n))}
    {basis : Module.Basis J ℝ F} {site : MixedPhysicalSite κ «ι» n M}
    {phase : κ → M → ℝ} {wave : κ → ℝ} {r m : ℕ} {raw : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3} {Cut : Type*} [Fintype Cut]
    (A : RegisteredSplitStage (q:=q) j β basis site phase wave r m raw cost U V Z i Cut) :
    QuarticComponentSolve (site.withMaterialPhases phase wave).chart (site.withMaterialPhases phase wave).obs i.succ
      (mixedLowerForcing (site.withMaterialPhases phase wave).demand U.weight V.weight Z.weight i)
      (site.withMaterialPhases phase wave).reference m (Real.sqrt (site.withMaterialPhases phase wave).amplitude) (site.withMaterialPhases phase wave).σ (site.withMaterialPhases phase wave).amplitude (site.withMaterialPhases phase wave).δ 5 5
      {A.output.weight} :=
  RegisteredGridSpectrum.solve_of_split_modes (q:=q) site phase wave A.spectrum
    j β basis r m raw cost A.mean A.data A.modes A.read A.value A.error A.movement A.comparison
    A.singleMode A.mixedMode A.singlePrice A.mixedPrice

#print axioms output
#print axioms solve
end RegisteredSplitStage

/-- No history requiring a nonsingular mixed operator on a one-letter
word is used here. The last mean reads the exact quadratic and cubic
outputs of the first two partitions. -/
theorem feedbackComponents_of_split_stages
  (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)
  (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
  (r m : ℕ) (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    {C₂ C₃ C₄ : Type*} [Fintype C₂] [Fintype C₃] [Fintype C₄]
    (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m 1 1)
    (second : RegisteredSplitStage (q:=q) j β basis site phase wave r m raw cost
      primary.selected primary.selected primary.selected 0 C₂)
    (third : RegisteredSplitStage (q:=q) j β basis site phase wave r m raw cost
      primary.selected second.output primary.selected 1 C₃)
    (fourth : RegisteredSplitStage (q:=q) j β basis site phase wave r m raw cost
      primary.selected second.output third.output 2 C₄) :
    ∃ parts : FeedbackComponentWeights (site.withMaterialPhases phase wave) m (fun _ ↦ 5) (fun _ ↦ 5),
      parts.weights = ![primary.selected.weight,second.output.weight,third.output.weight,fourth.output.weight] := by
  have width : 0 ≤ (site.withMaterialPhases phase wave).δ := Real.rpow_nonneg site.positive.le _
  have initial : (1:ℝ) ≤ ((5:ℝ≥0):ℝ) := by norm_num
  have rest : (5:ℝ) ≤ ((5:ℝ≥0):ℝ) := by norm_num
  apply feedbackComponents_of_fixed_weights
  intro i
  fin_cases i
  · exact quarticComponentSolve_retain_field primary.componentSolve le_rfl site.positive.le width initial initial rfl
  · exact quarticComponentSolve_retain_field second.solve le_rfl site.positive.le width rest rest rfl
  · exact quarticComponentSolve_retain_field third.solve le_rfl site.positive.le width rest rest rfl
  · exact quarticComponentSolve_retain_field fourth.solve le_rfl site.positive.le width rest rest rfl

#print axioms feedbackComponents_of_split_stages
end CriticalEmbedding.Convergence
end

noncomputable section
namespace CriticalEmbedding.Convergence

open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open scoped BigOperators ContDiff Topology

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Row" => κ →₀ ℤ

private theorem fourth_fold_add (f g : (Row →₀ ℝ) × (Row →₀ ℝ)) (l : Row) :
    foldedIntegerSource (f+g) l = foldedIntegerSource f l + foldedIntegerSource g l := by
  simp only [foldedIntegerSource,Prod.fst_add,Prod.snd_add,Finsupp.add_apply,
    Complex.ofReal_add,Complex.ofReal_sub]
  ring

theorem fourth_forcing_table_lower (L : MixedPhysicalSite κ idx n M)
    (U V Z : Weight) (b : idx) (u v z : X) :
    L.forcing U V Z 2 b u v z = L.forcing U Z Z 1 b u v z + L.forcing V V V 0 b u v z := by
  let k := fun A : Weight ↦ A.carriers (L.phase b) (L.wavelength b)
  let g := fun A B ↦ physicalGramCoefficients (k A) (k B) (L.chart b) z u v
  change -(g U Z + g Z U + g V V) = -(g U Z + g Z U) + -(g V V)
  abel

namespace RegisteredGridSpectrum

variable {L : MixedPhysicalSite κ idx n M} {U V Z : MixedPhysicalWeight κ n M}
  (G : RegisteredGridSpectrum L U V Z 2 Cut)

/-- Evaluate a lower Gram block on a selected fourth label, with the
original cut, material phase and transported tangent vectors. -/
def fourthBlockEntry (A B C : Weight) (i : Fin 3) (a : Fin G.count) (b : idx) (z u v : X) : ℝ :=
  let c := mixedGridCell G.labels a
  let l := mixedGridLabel G.labels a
  let x := (L.chart b).symm z
  let e := L.chart (G.origin c)
  let J := fderiv ℝ ((e : M → X) ∘ ((L.chart b).symm : X → M)) z
  G.partition c x * (materialIntegerPhase l (L.phase (G.origin c)) (L.wavelength (G.origin c)) (e x) *
    foldedIntegerSource (L.forcing A B C i (G.origin c) (J u) (J v) (e x)) l).re

theorem fourth_entry_lower (a : Fin G.count) (b : idx) (z u v : X) :
    G.entry a b z u v =
      G.fourthBlockEntry U Z Z 1 a b z u v + G.fourthBlockEntry V V V 0 a b z u v := by
  dsimp only [entry,fourthBlockEntry]
  rw [fourth_forcing_table_lower,fourth_fold_add,mul_add,Complex.add_re,mul_add]

def fourthBlockReads (A B C : Weight) (i : Fin 3)
    (data : QuarticComponentData n idx G.count) (a : Fin G.count) : Prop :=
  ∀ b z, z ∈ (L.chart b).target → ∀ u v,
    (data.carrier b a z * data.principal b a u v z).re =
      (G.fourthBlockEntry A B C i a b z u v + G.fourthBlockEntry A B C i a b z v u)/2

/-- The two symbols may occupy the same frequency. Add them before
taking the real part, using just the fourth spectrum for both blocks. -/
theorem fourth_reads_of_blocks (A B : QuarticComponentData n idx G.count)
    (same : A.carrier = B.carrier)
    (cross : ∀ a, G.fourthBlockReads U Z Z 1 A a)
    (square : ∀ a, G.fourthBlockReads V V V 0 B a) :
    ∀ a, G.reads { A with principal := A.principal + B.principal } a := by
  intro a b z hz u v
  change (A.carrier b a z * (A.principal b a u v z + B.principal b a u v z)).re =
    (G.entry a b z u v + G.entry a b z v u)/2
  rw [mul_add,Complex.add_re,cross a b z hz u v,same,square a b z hz u v,
    G.fourth_entry_lower a b z u v,G.fourth_entry_lower a b z v u]
  ring

#print axioms fourth_entry_lower
#print axioms fourth_reads_of_blocks
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology ComplexConjugate
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers CriticalEmbedding.Phase1
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

/-- Keep the receiver's carrier and principal, and use the actual new
imaginary metric derivative in the complex transport. Its remodulated
real error is the same function everywhere, hence has the same jets. -/
theorem QuarticModeGerm.registered_change_imag
    {V W : QuarticModeField n M} {F : M → Y} {e : OpenPartialHomeomorph M X}
    {a b z : X} {k : ℕ} {σ δ w fee : ℝ} {carrier principal : X → ℂ}
    (old : QuarticModeGerm V F e a b z k σ δ w fee carrier principal)
    (same : W.realField = V.realField) (hs : σ ≠ 0) (hw : w ≠ 0) :
    Nonempty (QuarticModeGerm W F e a b z k σ δ w fee carrier principal) := by
  let speed (y : X) (P : M → Y) := deriv (fun t : ℝ ↦ quarticPacketComponent e a b
    (inducedMetric (I := IM) (fun x ↦ F x + t • P x)) y) 0
  let addIm (y : X) := (speed y W.imagField - speed y V.imagField) / (σ*w)
  let T (y : X) := old.transport y + (carrier y)⁻¹ * (Complex.I * (addIm y : ℂ))
  have equal : (fun y ↦ w * (carrier y * T y).re) =
      (fun y ↦ w * (carrier y * old.transport y).re) := by
    funext y
    by_cases empty : carrier y = 0
    · simp [empty]
    dsimp only [T]
    rw [mul_add, ← mul_assoc (carrier y) (carrier y)⁻¹, mul_inv_cancel₀ empty, one_mul]
    simp [Complex.mul_re]
  let jet : QuarticComponentJet (fun y ↦ w * (carrier y * T y).re) z k δ fee :=
    ⟨old.jet.window, old.jet.isOpen, old.jet.mem,
      by rw [equal]; exact old.jet.reg, by rw [equal]; exact old.jet.bound⟩
  refine ⟨⟨T, jet, old.nonzero, ?_⟩⟩
  intro y hy
  have known : (carrier y)⁻¹ * ((speed y V.realField : ℂ) +
      Complex.I * (speed y V.imagField : ℂ)) =
      (σ : ℂ) * (principal y + (w : ℂ) * old.transport y) := old.demodulated y hy
  have amount : σ * (w * addIm y) = speed y W.imagField - speed y V.imagField := by
    dsimp only [addIm]
    rw [← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero hs hw)]
  have paid := congrArg Complex.ofReal amount
  simp only [Complex.ofReal_mul, Complex.ofReal_sub] at paid
  change (carrier y)⁻¹ * ((speed y W.realField : ℂ) +
    Complex.I * (speed y W.imagField : ℂ)) = (σ : ℂ) * (principal y + (w : ℂ) * T y)
  rw [same]
  calc
    _ = (carrier y)⁻¹ * ((speed y V.realField : ℂ) + Complex.I * (speed y V.imagField : ℂ)) +
        (carrier y)⁻¹ * (Complex.I * ((speed y W.imagField : ℂ) - (speed y V.imagField : ℂ))) := by ring
    _ = _ := by rw [known, ← paid]; dsimp only [T]; ring

/-- Use the positive representative's solve with the opposite integer label. -/
def QuarticModeField.registered_neg_imag (V : QuarticModeField n M) : QuarticModeField n M :=
  ⟨V.realField, -V.imagField, V.realSmooth⟩

theorem QuarticComponentData.ModeReady.registered_neg_imag
    {N m : ℕ} {«D» : QuarticComponentData n «ι» N} {V : QuarticModeField n M}
    {chart : «ι» → OpenPartialHomeomorph M X} {obs : «ι» → Set X}
    {F : M → Y} {σ δ : ℝ} {a : Fin N}
    (ready : «D».ModeReady chart obs F σ δ m a V)
    (hs : σ ≠ 0) (hw : «D».wavelength a ≠ 0) :
    «D».ModeReady chart obs F σ δ m a V.registered_neg_imag := by
  intro b z hz
  refine ⟨(ready b z hz).1, ?_⟩
  intro k hk u v
  obtain ⟨g⟩ := (ready b z hz).2 k hk u v
  exact g.registered_change_imag (W := V.registered_neg_imag) rfl hs hw

/-- An existing native bound for the imaginary field transfers at every
derivative order. The mode germ by itself does not supply this bound. -/
theorem NativePacketBound.registered_neg
    {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ} {δ price : ℝ} {f : M → Y}
    (bound : NativePacketBound e z m δ f price) (hz : z ∈ e.target) :
    NativePacketBound e z m δ (-f) price := by
  refine ⟨by simpa only [Pi.neg_apply, norm_neg] using bound.1, ?_⟩
  intro k hk
  have old := bound.2 k hk
  rw [iteratedFDerivWithin_of_isOpen (k+1) e.open_target hz] at old ⊢
  change δ^k * ‖iteratedFDeriv ℝ (k+1) (-(f ∘ (e.symm : X → M))) z‖ ≤ price
  simpa only [iteratedFDeriv_neg_apply, norm_neg] using old

/-- The actual demodulated velocity is conjugated when the label and
imaginary field are both negated. This holds as an identity of functions
of the chart point, before taking any spatial derivatives. -/
theorem registered_signed_velocity {κ : Type*} [DecidableEq κ] (s : κ →₀ ℤ)
    (phase : κ → X → ℝ) (wave : κ → ℝ) (V : QuarticModeField n M)
    (smooth : ContMDiff IM IY ∞ V.imagField) (e : OpenPartialHomeomorph M X)
    (u : X) (j : Fin (criticalDim n)) :
    (fun z ↦ demodulatedVelocity (materialIntegerPhase (-s) phase wave z)
      (weightChartVelocity e V.registered_neg_imag.realField z u)
      (weightChartVelocity e V.registered_neg_imag.imagField z u) j) =
    (fun z ↦ conj (demodulatedVelocity (materialIntegerPhase s phase wave z)
      (weightChartVelocity e V.realField z u) (weightChartVelocity e V.imagField z u) j)) := by
  funext z
  have ph : materialIntegerPhase (-s) phase wave z = conj (materialIntegerPhase s phase wave z) := by
    simpa only [zero_sub, materialIntegerPhase_zero, mul_one] using
      materialIntegerPhase_sub s 0 phase wave z
  have neg : weightChartVelocity e V.registered_neg_imag.imagField z u =
      -weightChartVelocity e V.imagField z u := by
    have vel : actualVelocity (I:=IM) (fun x => (-1:ℝ) • V.imagField x) (e.symm z) =
        (-1:ℝ) • actualVelocity (I:=IM) V.imagField (e.symm z) :=
      const_smul_mfderiv (smooth.mdifferentiable (by simp) (e.symm z)) (-1:ℝ)
    have same : (fun x => (-1:ℝ) • V.imagField x) = -V.imagField := by
      funext x
      simp
    rw [same] at vel
    have result := congrArg (fun d => d (inverseChartTangent e z u)) vel
    simpa [weightChartVelocity, QuarticModeField.registered_neg_imag] using result
  rw [ph, neg]
  let r := weightChartVelocity e V.realField z u
  let t := weightChartVelocity e V.imagField z u
  let p := materialIntegerPhase s phase wave z
  change (conj p)⁻¹ * ((r j : ℂ) + Complex.I * ((-(t j) : ℝ) : ℂ)) =
    conj (p⁻¹ * ((r j : ℂ) + Complex.I * (t j : ℂ)))
  simp [map_inv₀] <;> ring

#print axioms QuarticModeGerm.registered_change_imag
#print axioms QuarticComponentData.ModeReady.registered_neg_imag
#print axioms NativePacketBound.registered_neg
#print axioms registered_signed_velocity
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
variable {n N : ℕ} {M ι₀ : Type*} [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)

private theorem registered_transport_real {c : ℂ} (p : ℂ) {σ w : ℝ} (u v : ℝ)
    (hc : c ≠ 0) (hs : σ ≠ 0) (hw : w ≠ 0) :
    let t := (c⁻¹ * ((u:ℂ) + Complex.I * (v:ℂ)) / (σ:ℂ) - p) / (w:ℂ)
    w * (c*t).re = u/σ - (c*p).re := by
  intro t
  have wc : (w:ℂ) ≠ 0 := by exact_mod_cast hw
  have sc : (σ:ℂ) ≠ 0 := by exact_mod_cast hs
  have eq : ((w:ℂ) * (c*t) + c*p) * (σ:ℂ) = (u:ℂ) + Complex.I * (v:ℂ) := by
    dsimp only [t]
    field_simp
    <;> ring
  apply (eq_sub_iff_add_eq).mpr
  apply (eq_div_iff hs).mpr
  simpa [Complex.mul_re] using congrArg Complex.re eq

/-- A real error estimate suffices for the germ. Use both actual metric
path derivatives to construct the transport, then recover the priced real
function on the common open window. -/
theorem QuarticModeGerm.of_registered_real_error
    (V : QuarticModeField n M) (F : M → Y) (e : OpenPartialHomeomorph M X)
    (a b z : X) (k : ℕ) (σ δ w fee : ℝ) (carrier principal : X → ℂ)
    (hs : σ ≠ 0) (hw : w ≠ 0) (hz : z ∈ e.target)
    (hc : ∀ y ∈ e.target, carrier y ≠ 0)
    (paid : Nonempty (QuarticComponentJet (fun y ↦
      deriv (fun t : ℝ ↦ quarticPacketComponent e a b
        (inducedMetric (I:=IM) (fun x ↦ F x + t • V.realField x)) y) 0 / σ -
      (carrier y * principal y).re) z k δ fee)) :
    Nonempty (QuarticModeGerm V F e a b z k σ δ w fee carrier principal) := by
  obtain ⟨jet⟩ := paid
  let speed (y : X) (P : M → Y) := deriv (fun t : ℝ ↦ quarticPacketComponent e a b
    (inducedMetric (I:=IM) (fun x ↦ F x + t • P x)) y) 0
  let both (y : X) := (speed y V.realField:ℂ) + Complex.I * (speed y V.imagField:ℂ)
  let T (y : X) := ((carrier y)⁻¹ * both y / (σ:ℂ) - principal y) / (w:ℂ)
  let O := jet.window ∩ e.target
  have opened : IsOpen O := jet.isOpen.inter e.open_target
  have here : z ∈ O := ⟨jet.mem,hz⟩
  have same : EqOn (fun y ↦ w * (carrier y * T y).re)
      (fun y ↦ speed y V.realField / σ - (carrier y * principal y).re) O :=
    fun y hy ↦ registered_transport_real (principal y) (speed y V.realField) (speed y V.imagField) (hc y hy.2) hs hw
  refine ⟨⟨T,⟨O,opened,here,?_,?_⟩,fun y hy ↦ hc y hy.2,?_⟩⟩
  · exact (jet.reg.mono (show O ⊆ jet.window from Set.inter_subset_left)).congr_of_mem (fun _ hy ↦ same hy) here
  · rw [same.iteratedFDerivWithin (𝕜:=ℝ) k here]
    exact jet.restrict_bound opened here
  intro y _
  change (carrier y)⁻¹ * both y = (σ:ℂ) * (principal y + (w:ℂ) * T y)
  have wc : (w:ℂ) ≠ 0 := by exact_mod_cast hw
  have sc : (σ:ℂ) ≠ 0 := by exact_mod_cast hs
  dsimp only [T]
  rw [mul_div_cancel₀ _ wc, add_comm, sub_add_cancel, mul_div_cancel₀ _ sc]

#print axioms QuarticModeGerm.of_registered_real_error

/-- The ordinary receiver is tested against its signed grid entry. Only
the averaged real entry occurs in the error, while the complex transport
uses the actual two paths of this very mode. -/
theorem RegisteredGridSpectrum.modeReady_of_entry
    {κ Cut : Type*} [DecidableEq κ] [Fintype Cut]
    {L : MixedPhysicalSite κ ι₀ n M} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut)
    (data : QuarticComponentData n ι₀ G.count) (a : Fin G.count) (P : QuarticModeField n M)
    (m : ℕ) (hw : data.wavelength a ≠ 0)
    (nonzero : ∀ b y, y ∈ (L.chart b).target → data.carrier b a y ≠ 0)
    (read : G.reads data a)
    (move : ∀ b z, z ∈ L.obs b →
      NativePacketBound (L.chart b) z (m+2) L.δ P.realField (data.packetValue b z a))
    (estimate : ∀ b z, z ∈ L.obs b → ∀ k ≤ m, ∀ u v : X,
      Nonempty (QuarticComponentJet (fun y ↦
        deriv (fun t : ℝ ↦ quarticPacketComponent (L.chart b) u v
          (inducedMetric (I:=IM) (fun x ↦ L.reference x + t • P.realField x)) y) 0 / L.σ -
        (G.entry a b y u v + G.entry a b y v u)/2) z k L.δ (data.packetError b z k a * (‖u‖*‖v‖)))) :
    data.ModeReady L.chart L.obs L.reference L.σ L.δ m a P := by
  intro b z hz
  refine ⟨move b z hz,?_⟩
  intro k hk u v
  have target : z ∈ (L.chart b).target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _ hz
  have slope : L.σ ≠ 0 := mul_ne_zero L.scale.property.ne' L.slope_ne
  apply QuarticModeGerm.of_registered_real_error P L.reference (L.chart b) u v z k L.σ L.δ
    (data.wavelength a) _ (data.carrier b a) (data.principal b a u v) slope hw target (nonzero b)
  obtain ⟨jet⟩ := estimate b z hz k hk u v
  let O := jet.window ∩ (L.chart b).target
  have opened : IsOpen O := jet.isOpen.inter (L.chart b).open_target
  have here : z ∈ O := ⟨jet.mem,target⟩
  let f := fun y ↦ deriv (fun t : ℝ ↦ quarticPacketComponent (L.chart b) u v
    (inducedMetric (I:=IM) (fun x ↦ L.reference x + t • P.realField x)) y) 0 / L.σ
  have same : EqOn (fun y ↦ f y - (data.carrier b a y * data.principal b a u v y).re)
      (fun y ↦ f y - (G.entry a b y u v + G.entry a b y v u)/2) O := by
    intro y hy
    exact congrArg (fun c ↦ f y - c) (read b y hy.2 u v)
  change Nonempty (QuarticComponentJet (fun y ↦ f y - (data.carrier b a y *
    data.principal b a u v y).re) z k L.δ (data.packetError b z k a * (‖u‖*‖v‖)))
  refine ⟨⟨O,opened,here,(jet.reg.mono (show O ⊆ jet.window from Set.inter_subset_left)).congr_of_mem
    (fun _ hy ↦ same hy) here,?_⟩⟩
  rw [same.iteratedFDerivWithin (𝕜:=ℝ) k here]
  exact jet.restrict_bound opened here

#print axioms RegisteredGridSpectrum.modeReady_of_entry

/-- Convert a complex estimate at its native width to the real error
observed by a mode. The width conversion is charged at the requested
order, including when the harmonic clock is narrower. -/
theorem ForcingJet.registered_real_component {J k : ℕ} {U Z : Set X}
    {d : {r : ℝ // 0 < r}} {C δ price : ℝ} {z : X} {f : X → ℂ} {g : X → ℝ}
    (jet : ForcingJet J d U Z f C) (op : IsOpen U) (inside : Z ⊆ U)
    (hit : z ∈ Z) (hk : k ≤ J) (width : 0 < δ)
    (read : ∀ y ∈ U, g y = (f y).re)
    (pay : (max 1 (δ/(d:ℝ)))^k * (‖Complex.reCLM‖*C) ≤ price) :
    Nonempty (QuarticComponentJet g z k δ price) := by
  have re : ForcingJet J d U Z g (‖Complex.reCLM‖*C) :=
    ForcingJet.congr op inside (ForcingJet.linear op inside Complex.reCLM jet) read
  have scaled := ForcingJet.change_width (v:=⟨δ,width⟩) re hk
    (Set.Subset.refl U) (Set.Subset.refl Z)
  refine ⟨⟨U,op,inside hit,scaled.budget.1 z (inside hit),?_⟩⟩
  rw [iteratedFDerivWithin_of_isOpen k op (inside hit)]
  exact (scaled.budget.2.2 k le_rfl z hit).trans pay

#print axioms ForcingJet.registered_real_component
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
  (site : MixedPhysicalSite κ idx n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
local notation "X" => E n
local notation "live" => site.withMaterialPhases phase wave
variable (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)

/-- The active folded source is tested in the same grid cell that
selected the label. The closure allows derivatives of a vanishing value. -/
def RegisteredGridSpectrum.localSourceSet (a : Fin G.count) : Set M :=
  let d := G.origin (mixedGridCell G.labels a)
  {x | x ∈ ((live).chart d).source ∧ ∃ u v, foldedIntegerSource
    ((live).forcing U V Z i d u v ((live).chart d x)) (mixedGridLabel G.labels a) ≠ 0}

/-- Transfer the support of both fields to every observation neighborhood
before evaluating the next forcing on this chosen output. -/
theorem RegisteredGridSpectrum.uses_of_local_source
    (w : Fin G.count → ℝ) (mean : QuarticMeanField n M)
    (modes : Fin G.count → QuarticModeField n M)
    (localSource : ∀ a, tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆
      closure (RegisteredGridSpectrum.localSourceSet site phase wave G a)) :
    let outWeight : MixedPhysicalWeight κ n M :=
      ⟨QuarticWeight.fromComponents w mean modes, mixedGridLabel G.labels⟩
    (live).uses outWeight ((live).forcing U V Z i) := by
  intro outWeight b O op inside z hz a active
  right
  let e := (live).chart b
  let T := e.source ∩ (e : M → X) ⁻¹' O
  have hT : T ∈ 𝓝 (e.symm z) := by
    have mem : e.symm z ∈ e.source := e.map_target (inside hz)
    have atObserver : e (e.symm z) ∈ O := by rw [e.right_inv (inside hz)]; exact hz
    exact inter_mem (e.open_source.mem_nhds mem) (e.continuousAt mem (op.mem_nhds atObserver))
  have around : e.symm z ∈ closure (RegisteredGridSpectrum.localSourceSet site phase wave G a) := localSource a active
  obtain ⟨x,hx,owner,u,v,read⟩ := (mem_closure_iff_nhds.mp around) T hT
  let d := G.origin (mixedGridCell G.labels a)
  let ep := (live).chart d
  have hy : ep x ∈ ep.target := ep.map_source owner
  have hit : ep.symm (ep x) ∈ e.source := by rw [ep.left_inv owner]; exact hx.1
  have eq := (live).forcing_chart_transition U V Z i d b (ep x) u v hy hit
    (U.materialAgreement_of_pullback site phase wave hy hit)
    (fun _ ↦ V.materialAgreement_of_pullback site phase wave hy hit)
    (fun _ ↦ Z.materialAgreement_of_pullback site phase wave hy hit)
  let J := fderiv ℝ ((e : M → X) ∘ (ep.symm : X → M)) (ep x)
  change (live).forcing U V Z i d u v (ep x) =
    (live).forcing U V Z i b (J u) (J v) (e (ep.symm (ep x))) at eq
  rw [ep.left_inv owner] at eq
  refine ⟨e x,hx.2,J u,J v,?_⟩
  apply (foldedIntegerSource_ne_zero_iff _ _).mp
  change foldedIntegerSource ((live).forcing U V Z i b (J u) (J v) (e x))
    (mixedGridLabel G.labels a) ≠ 0
  rw [← eq]
  exact read

#print axioms RegisteredGridSpectrum.localSourceSet
#print axioms RegisteredGridSpectrum.uses_of_local_source
end CriticalEmbedding.Convergence
end

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
open scoped BigOperators ContDiff Topology
/-- The selected source itself, with a common point of support, decides
between a mixed receiver and an oriented positive harmonic. In particular
no determinant is requested at an ordinary one-letter frequency. -/
theorem registered_selected_harmonic {n : ℕ} {κ : Type*} [DecidableEq κ]
    {palette : Finset κ} {grade : Fin 3} {body : Set (E n)}
    {source : E n → E n → E n → ((κ →₀ ℤ) →₀ ℝ) × ((κ →₀ ℤ) →₀ ℝ)}
    {m : κ →₀ ℤ} (selected : m ∈ selectedReturnWordSet palette (grade.val+2) body source) :
    2 ≤ m.support.card ∨
    ∃ l ∈ palette, ∃ h : ℤ, 1 ≤ h ∧ h ≤ (grade.val:ℤ)+2 ∧ h ≤ 4 ∧
      (m = Finsupp.single l h ∨ m = -Finsupp.single l h) ∧
      ∃ z ∈ body, ∃ u v, foldedIntegerSource (source u v z) (Finsupp.single l h) ≠ 0 := by
  classical
  obtain ⟨nz,used,mass,z,hz,u,v,read⟩ := selectedReturnWordSet_spec selected
  by_cases large : 2 ≤ m.support.card
  · exact Or.inl large
  have live := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr nz)
  obtain ⟨l,only⟩ := Finset.card_eq_one.mp (show m.support.card = 1 by omega)
  have has : l ∈ m.support := by rw [only]; simp
  have single : m = Finsupp.single l (m l) := by
    ext j
    by_cases eq : l = j
    · subst j
      simp
    · rw [Finsupp.single_eq_of_ne (Ne.symm eq)]
      exact Finsupp.notMem_support_iff.mp (by rw [only]; simpa using Ne.symm eq)
  have cost : |(m l:ℝ)| ≤ ((grade.val+2:ℕ):ℝ) := by
    simpa only [only,Finset.sum_singleton] using mass
  have limit : |m l| ≤ (grade.val:ℤ)+2 := by exact_mod_cast cost
  have nonzero := Finsupp.mem_support_iff.mp has
  apply Or.inr
  rcases lt_or_gt_of_ne nonzero with neg | pos
  · have eq : m = -Finsupp.single l (-(m l)) := by
      have swap : Finsupp.single l (-(m l)) = -Finsupp.single l (m l) :=
        map_neg (Finsupp.singleAddHom l) (m l)
      rw [swap,neg_neg]
      exact single
    rw [eq,foldedIntegerSource_neg] at read
    rw [abs_of_neg neg] at limit
    exact ⟨l,used has,-(m l),by omega,limit,by omega,Or.inr eq,z,hz,u,v,
      fun zero => read (by rw [zero,map_zero])⟩
  · rw [abs_of_pos pos] at limit
    rw [single] at read
    exact ⟨l,used has,m l,by omega,limit,by omega,Or.inl single,z,hz,u,v,read⟩

#print axioms registered_selected_harmonic

open Manifold
open scoped ContDiff

/-- The quadratic pure branch is exactly a double frequency. The linear
characters vanish before choosing any inverse. -/
theorem registered_selected_quadratic_double
    {n : ℕ} {κ «ι» M : Type*} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    (L : MixedPhysicalSite κ «ι» n M) (U : MixedPhysicalWeight κ n M) (cover : MixedPrimaryCover L U)
    (zero : U.weight.mean = 0) (b : «ι») (P : Finset κ)
    (O : Set (E n)) (m : κ →₀ ℤ)
    (selected : m ∈ selectedReturnWordSet P 2 O (L.forcing U U U 0 b)) :
    2 ≤ m.support.card ∨
      ∃ l ∈ P, (m = Finsupp.single l (2 : ℤ) ∨ m = -Finsupp.single l (2 : ℤ)) ∧
        ∃ z ∈ O, ∃ u v, foldedIntegerSource (L.forcing U U U 0 b u v z)
          (Finsupp.single l (2 : ℤ)) ≠ 0 := by
  have miss := selected_quadratic_label_no_single_character L U cover zero b P O m selected
  rcases registered_selected_harmonic (grade := (0 : Fin 3)) selected with
    many | ⟨l,hl,h,lo,hi,_,orient,active⟩
  · exact Or.inl many
  have ne : h ≠ 1 := by
    intro eq
    apply miss
    rcases orient with pos | neg
    · left
      rw [pos,eq]
      simp
    · right
      rw [neg,eq]
      simp
  have two : h = 2 := by
    change h ≤ (0:ℤ) + 2 at hi
    omega
  subst h
  exact Or.inr ⟨l,hl,orient,active⟩

#print axioms registered_selected_quadratic_double
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
  {L : MixedPhysicalSite κ idx n M} {U : MixedPhysicalWeight κ n M}
  (G : RegisteredGridSpectrum L U U U 0 Cut)

/-- Count only the cells that contribute at this observation. Each
letter has at most its two orientations, even when a letter belongs
to several cells. No estimate on all integer words is used. -/
theorem RegisteredGridSpectrum.quadratic_single_count
    (cover : MixedPrimaryCover L U) (zero : U.weight.mean = 0)
    (A : Finset (Fin G.count)) (cells : Finset Cut)
    (one : ∀ a ∈ A, (mixedGridLabel G.labels a).support.card ≤ 1)
    (used : ∀ a ∈ A, mixedGridCell G.labels a ∈ cells) :
    A.card ≤ ∑ c ∈ cells, 2 * (G.palette c).card := by
  classical
  let pick := fun a ↦ (mixedGridCell G.labels a,mixedGridLabel G.labels a)
  let pos := fun (c : Cut) (l : κ) ↦ (c,Finsupp.single l (2:ℤ))
  let neg := fun (c : Cut) (l : κ) ↦ (c,-Finsupp.single l (2:ℤ))
  let both := fun c ↦ (G.palette c).image (pos c) ∪ (G.palette c).image (neg c)
  have incl : A.image pick ⊆ cells.biUnion both := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    let c := mixedGridCell G.labels a
    let v := mixedGridLabel G.labels a
    have selected : v ∈ selectedReturnWordSet (G.palette c) 2 (G.body c)
        (L.forcing U U U 0 (G.origin c)) := (mixedGridIndex G.labels a).2.property
    rcases registered_selected_quadratic_double L U cover zero (G.origin c) (G.palette c)
        (G.body c) v selected with many | ⟨l,hl,orient,_⟩
    · exact False.elim (Nat.not_succ_le_self 1 (many.trans (one a ha)))
    apply Finset.mem_biUnion.mpr
    refine ⟨c,used a ha,Finset.mem_union.mpr ?_⟩
    change (c,v) ∈ (G.palette c).image (pos c) ∨ (c,v) ∈ (G.palette c).image (neg c)
    rcases orient with hp | hn
    · exact Or.inl (Finset.mem_image.mpr ⟨l,hl,Prod.ext rfl hp.symm⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨l,hl,Prod.ext rfl hn.symm⟩)
  calc
    A.card = (A.image pick).card := (Finset.card_image_of_injective A
      (mixedGridCell_label_injective G.labels)).symm
    _ ≤ (cells.biUnion both).card := Finset.card_le_card incl
    _ ≤ ∑ c ∈ cells, (both c).card := Finset.card_biUnion_le
    _ ≤ _ := by
      refine Finset.sum_le_sum fun c _ ↦ ?_
      rw [two_mul]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

#print axioms RegisteredGridSpectrum.quadratic_single_count
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M : Type*} {n N : ℕ} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

private theorem registered_active_sum (keep : Fin N → Prop) [DecidablePred keep]
    (A : Finset (Fin N)) (n₀ : ℕ) (t : ℝ) (f : Fin N → ℝ) (p B : ℝ)
    (sub : ∀ a ∈ A, keep a) (size : A.card ≤ n₀)
    (off : ∀ a, keep a → a ∉ A → f a = 0)
    (cap : ∀ a ∈ A, t * f a ≤ p) (nn : 0 ≤ p) (fee : (n₀:ℝ)*p ≤ B) :
    t * (∑ a with keep a, f a) ≤ B := by
  have eq : (∑ a ∈ A, f a) = ∑ a with keep a, f a := by
    refine Finset.sum_subset ?_ ?_
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ a,sub a ha⟩
    · intro a ha bad
      exact off a (Finset.mem_filter.mp ha).2 bad
  rw [← eq,Finset.mul_sum]
  calc
    _ ≤ ∑ _a ∈ A, p := Finset.sum_le_sum cap
    _ = (A.card:ℝ)*p := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (n₀:ℝ)*p := mul_le_mul_of_nonneg_right (by exact_mod_cast size) nn
    _ ≤ B := fee

/-- Pay the two sums from the same active slots. Inactive declarations
need no fictitious price. The cardinal bound is local to each observation. -/
theorem quarticModeBill_of_active_prices
    (L : MixedPhysicalSite κ idx n M) (i : Fin 4) (m : ℕ)
    (data : QuarticComponentData n idx N) (keep : Fin N → Prop) [DecidablePred keep]
    (prices : ∀ b z, z ∈ L.obs b →
      ∃ (A : Finset (Fin N)) (count : ℕ) (V E₀ : ℝ),
        (∀ a ∈ A, keep a) ∧ A.card ≤ count ∧
        (∀ a, keep a → a ∉ A → data.packetValue b z a = 0 ∧ ∀ k ≤ m, data.packetError b z k a = 0) ∧
        (∀ a ∈ A, (Real.sqrt L.amplitude)^(i.val+1)*data.packetValue b z a ≤ V ∧
          ∀ k ≤ m, (Real.sqrt L.amplitude)^(i.val+1)*data.packetError b z k a ≤ E₀) ∧
        0 ≤ V ∧ 0 ≤ E₀ ∧
        (count:ℝ)*V ≤ L.amplitude^(((i.val:ℝ)+1)/2-1/40)*L.δ^(-3*(i.val:ℝ)/2) ∧
        (count:ℝ)*E₀ ≤ L.amplitude^(2+1/8:ℝ)) :
    quarticModeBill L i m data keep := by
  intro b z hz
  obtain ⟨A,count,V,E₀,sub,size,off,cap,hv,he,move,last⟩ := prices b z hz
  refine ⟨registered_active_sum keep A count _ (data.packetValue b z) V _ sub size
    (fun a ha na ↦ (off a ha na).1) (fun a ha ↦ (cap a ha).1) hv move,?_⟩
  intro k hk
  exact registered_active_sum keep A count _ (data.packetError b z k) E₀ _ sub size
    (fun a ha na ↦ (off a ha na).2 k hk) (fun a ha ↦ (cap a ha).2 k hk) he last

#print axioms quarticModeBill_of_active_prices
end CriticalEmbedding.Convergence
end

namespace CriticalEmbedding.Convergence
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

variable {κ : Type*} [DecidableEq κ]

private theorem integerPrimaryLetters_project {P : Finset κ} (Q : Finset κ)
    {x : κ →₀ ℤ} (letter : x ∈ integerPrimaryLetters P) :
    ∃ y ∈ integerPrimaryLetters Q, ∀ i, y i = if i ∈ Q then x i else 0 := by
  have single (j : κ) (s : ℤ) (sign : s = 1 ∨ s = -1) :
      ∃ y ∈ integerPrimaryLetters Q, ∀ i,
        y i = if i ∈ Q then (Finsupp.single j s : κ →₀ ℤ) i else 0 := by
    by_cases hj : j ∈ Q
    · refine ⟨Finsupp.single j s,(mem_integerPrimaryLetters Q _).2 (Or.inr ⟨j,hj,?_⟩),?_⟩
      · rcases sign with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      intro i
      by_cases hi : i ∈ Q
      · rw [if_pos hi]
      have ne : j ≠ i := fun eq ↦ hi (eq ▸ hj)
      simp [hi,Finsupp.single_apply,ne,Ne.symm ne]
    · refine ⟨0,(mem_integerPrimaryLetters Q _).2 (Or.inl rfl),?_⟩
      intro i
      by_cases hi : i ∈ Q
      · have ne : i ≠ j := fun eq ↦ hj (eq ▸ hi)
        simp [hi,Finsupp.single_apply,ne,Ne.symm ne]
      · simp [hi]
  rcases (mem_integerPrimaryLetters P _).1 letter with rfl | ⟨j,_,rfl | rfl⟩
  · exact ⟨0,(mem_integerPrimaryLetters Q _).2 (Or.inl rfl),fun i ↦ by simp⟩
  · exact single j 1 (Or.inl rfl)
  · exact single j (-1) (Or.inr rfl)

/-- Erase each letter outside the new palette by replacing it with a
zero slot. This preserves the word length even if erased letters cancel. -/
theorem integerPrimaryWords_project {P : Finset κ} (Q : Finset κ) {k : ℕ} {m : κ →₀ ℤ}
    (word : m ∈ integerPrimaryWords P k) :
    ∃ y ∈ integerPrimaryWords Q k, ∀ i, y i = if i ∈ Q then m i else 0 := by
  induction k generalizing m with
  | zero =>
    have hm : m = 0 := by simpa [integerPrimaryWords] using word
    exact ⟨0,integerPrimaryWords_zero_mem Q 0,fun i ↦ by simp [hm]⟩
  | succ k ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_integerPrimaryWords_succ P k _).1 word
    obtain ⟨u,hu,eu⟩ := ih ha
    obtain ⟨v,hv,ev⟩ := integerPrimaryLetters_project Q hb
    refine ⟨u+v,(mem_integerPrimaryWords_succ Q k _).2 ⟨u,hu,v,hv,rfl⟩,?_⟩
    intro i
    rw [Finsupp.add_apply,eu i,ev i,Finsupp.add_apply]
    by_cases hi : i ∈ Q <;> simp [hi]

theorem integerPrimaryWords_of_label_support {P Q : Finset κ} {k : ℕ} {m : κ →₀ ℤ}
    (word : m ∈ integerPrimaryWords P k) (inside : m.support ⊆ Q) :
    m ∈ integerPrimaryWords Q k := by
  obtain ⟨y,hy,values⟩ := integerPrimaryWords_project Q word
  have eq : y = m := by
    ext i
    rw [values i]
    by_cases hi : i ∈ Q
    · rw [if_pos hi]
    · have zero : m i = 0 := by
        by_contra nonzero
        exact hi (inside (Finsupp.mem_support_iff.mpr nonzero))
      rw [if_neg hi,zero]
  exact eq ▸ hy

/-- A signed letter can add at most one coordinate to the support. -/
theorem integerPrimaryWords_card_support_le {P : Finset κ} {k : ℕ} {m : κ →₀ ℤ}
    (word : m ∈ integerPrimaryWords P k) : m.support.card ≤ k := by
  induction k generalizing m with
  | zero =>
    have hm : m = 0 := by simpa [integerPrimaryWords] using word
    simp [hm]
  | succ k ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_integerPrimaryWords_succ P k _).1 word
    have previous := ih ha
    have step (j : κ) (s : ℤ) : (a + Finsupp.single j s).support.card ≤ k+1 := by
      have sub : (a + Finsupp.single j s).support ⊆ insert j a.support := by
        intro i hi
        rw [Finset.mem_insert]
        by_cases eq : i = j
        · exact Or.inl eq
        · right
          simpa [Finsupp.mem_support_iff,Finsupp.single_apply,eq,Ne.symm eq] using hi
      exact (Finset.card_le_card sub).trans
        ((Finset.card_insert_le j a.support).trans (Nat.add_le_add_right previous 1))
    rcases (mem_integerPrimaryLetters P _).1 hb with rfl | ⟨j,_,rfl | rfl⟩
    · rw [add_zero]
      exact previous.trans (Nat.le_succ k)
    · exact step j 1
    · exact step j (-1)

#print axioms integerPrimaryWords_of_label_support
#print axioms integerPrimaryWords_card_support_le
end CriticalEmbedding.Convergence

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Convergence
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M

/-- A mode's letter order does not depend on the next cell. Its
witnessing palette may depend on the mode. -/
def MixedPhysicalWeight.hasLetterOrder (W : Weight) (k : ℕ) : Prop :=
  ∀ a, ∃ P : Finset κ, W.label a ∈ integerPrimaryWords P k

theorem MixedPrimaryCover.hasLetterOrder {L : Site} {U : Weight} (cover : MixedPrimaryCover L U) :
    U.hasLetterOrder 1 := by
  intro a
  refine ⟨{cover.primary a},integerPrimaryWords_of_letter ?_⟩
  exact (mem_integerPrimaryLetters _ _).mpr
    (Or.inr ⟨cover.primary a,Finset.mem_singleton_self _,cover.label a⟩)

theorem RegisteredGridSpectrum.hasLetterOrder
    {L : Site} {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut)
    (w : Fin G.count → ℝ) (P : QuarticMeanField n M) (modes : Fin G.count → QuarticModeField n M) :
    let W : Weight := ⟨QuarticWeight.fromComponents w P modes,mixedGridLabel G.labels⟩
    W.hasLetterOrder (i.val+2) := by
  intro W a
  let allLetters := Finset.univ.biUnion G.palette
  have contains (c : Cut) : G.palette c ⊆ allLetters :=
    fun _ hm ↦ Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,hm⟩
  exact ⟨allLetters,mixedGridLabel_ancestry G.palette (i.val+2) G.body
    (fun c ↦ L.forcing U V Z i (G.origin c)) allLetters contains a⟩

def MixedPhysicalWeight.occupiedModes (W : Weight) (B : Set M) : Finset (Fin W.weight.count) :=
  Finset.univ.filter fun a ↦ ∃ x ∈ B,
    x ∈ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a)

def MixedPhysicalWeight.occupiedLetters (W : Weight) (B : Set M) : Finset κ :=
  (W.occupiedModes B).biUnion fun a ↦ (W.label a).support

theorem MixedPhysicalWeight.velocity_of_occupiedLetters (W : Weight) {k : ℕ}
    (degree : W.hasLetterOrder k) (L : Site) (b : idx) (z u : X)
    (B : Set M) (here : (L.chart b).symm z ∈ B)
    {P : Finset κ} (paid : W.occupiedLetters B ⊆ P) :
    IntegerVelocityWordsAt (W.carriers (L.phase b) (L.wavelength b)) P k (L.chart b) z u := by
  apply integerVelocityWords_of_closed_carriers (W.carriers (L.phase b) (L.wavelength b)) P k (L.chart b) z u
    (fun a ↦ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a))
    (fun _ ↦ Set.subset_union_left) (fun _ ↦ Set.subset_union_right)
  intro a hit
  obtain ⟨Q,word⟩ := degree a
  apply integerPrimaryWords_of_label_support word
  intro l hl
  apply paid
  exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(L.chart b).symm z,here,hit⟩,hl⟩

def occupiedFeedbackPalette (U V Z : Weight) (i : Fin 3) (B : Set M) : Finset κ :=
  U.occupiedLetters B ∪ (if 1 ≤ i.val then V.occupiedLetters B else ∅) ∪
    (if 2 ≤ i.val then Z.occupiedLetters B else ∅)

/-- The spectrum is determined after placement. This remains valid
even when the cutoff enlarges the support of the source. -/
theorem occupied_integer_feedback (L : Site) (U V Z : Weight) (i : Fin 3)
    (first : U.hasLetterOrder 1) (second : 1 ≤ i.val → V.hasLetterOrder 2)
    (third : 2 ≤ i.val → Z.hasLetterOrder 3)
    (B : Set M) (b : idx) (z u v : X) (here : (L.chart b).symm z ∈ B) :
    IntegerTableOn (occupiedFeedbackPalette U V Z i B) (i.val+2) (L.forcing U V Z i b u v z) := by
  let P := occupiedFeedbackPalette U V Z i B
  let ka := U.carriers (L.phase b) (L.wavelength b)
  let kb := V.carriers (L.phase b) (L.wavelength b)
  let kc := Z.carriers (L.phase b) (L.wavelength b)
  have one (x : X) : IntegerVelocityWordsAt ka P 1 (L.chart b) z x := by
    apply U.velocity_of_occupiedLetters first L b z x B here
    intro l hl
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hl)))
  have two (h : 1 ≤ i.val) (x : X) : IntegerVelocityWordsAt kb P 2 (L.chart b) z x := by
    apply V.velocity_of_occupiedLetters (second h) L b z x B here
    intro l hl
    change l ∈ occupiedFeedbackPalette U V Z i B
    unfold occupiedFeedbackPalette
    rw [if_pos h]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hl)))
  have three (h : 2 ≤ i.val) (x : X) : IntegerVelocityWordsAt kc P 3 (L.chart b) z x := by
    apply Z.velocity_of_occupiedLetters (third h) L b z x B here
    intro l hl
    change l ∈ occupiedFeedbackPalette U V Z i B
    unfold occupiedFeedbackPalette
    rw [if_pos h]
    exact Finset.mem_union.mpr (Or.inr hl)
  fin_cases i
  · exact (physicalGram_integerTableOn ka ka P 1 1 _ z u v (one u) (one v)).neg
  · exact ((physicalGram_integerTableOn ka kb P 1 2 _ z u v (one u) (two (by decide) v)).add
      (physicalGram_integerTableOn kb ka P 2 1 _ z u v (two (by decide) u) (one v))).neg
  · exact (quartic_physical_integer_word_tables ka kb kc P _ z u v one
      (two (by decide)) (three (by decide))).2.2

/-- Install a partition once and evaluate its palette on the actual
inverse images of its cell bodies. -/
def RegisteredGridSpectrum.of_occupied_modes (L : Site) (U V Z : Weight) (i : Fin 3)
    (first : U.hasLetterOrder 1) (second : 1 ≤ i.val → V.hasLetterOrder 2)
    (third : 2 ≤ i.val → Z.hasLetterOrder 3)
    (origin : Cut → idx) (body : Cut → Set X) (part : SmoothPartitionOfUnity Cut IM M univ)
    (hit : ∀ c x, part c x ≠ 0 → x ∈ (L.chart (origin c)).source ∧ L.chart (origin c) x ∈ body c) :
    RegisteredGridSpectrum L U V Z i Cut where
  origin := origin
  palette := fun c ↦ occupiedFeedbackPalette U V Z i ((L.chart (origin c)).symm '' body c)
  body := body
  partition := part
  support := fun c y hy u v ↦ occupied_integer_feedback L U V Z i first second third
    ((L.chart (origin c)).symm '' body c) (origin c) y u v ⟨y,hy,rfl⟩
  carries := hit

theorem MixedPhysicalWeight.occupiedLetters_bound (W : Weight) {k : ℕ}
    (degree : W.hasLetterOrder k) (B : Set M) :
    (W.occupiedLetters B).card ≤ (W.occupiedModes B).card * k := by
  unfold MixedPhysicalWeight.occupiedLetters
  calc
    _ ≤ ∑ a ∈ W.occupiedModes B, (W.label a).support.card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ W.occupiedModes B, k := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      obtain ⟨_,word⟩ := degree a
      exact integerPrimaryWords_card_support_le word
    _ = _ := by simp [Finset.sum_const]


/-- Charge only slots that reach the cell. In particular the square
block uses the actual second weight and the cross block the actual third. -/
theorem occupiedFourthPalette_bound (U V Z : Weight)
    (first : U.hasLetterOrder 1) (second : V.hasLetterOrder 2) (third : Z.hasLetterOrder 3)
    (B : Set M) :
    (occupiedFeedbackPalette U V Z 2 B).card ≤
      (U.occupiedModes B).card + (V.occupiedModes B).card * 2 + (Z.occupiedModes B).card * 3 := by
  have one : (U.occupiedLetters B).card ≤ (U.occupiedModes B).card := by
    simpa only [Nat.mul_one] using U.occupiedLetters_bound first B
  have two := V.occupiedLetters_bound second B
  have three := Z.occupiedLetters_bound third B
  change (U.occupiedLetters B ∪ (if 1 ≤ (2:ℕ) then V.occupiedLetters B else ∅) ∪
    (if 2 ≤ (2:ℕ) then Z.occupiedLetters B else ∅)).card ≤ _
  rw [if_pos (by decide : 1 ≤ (2:ℕ)),if_pos le_rfl]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add one two)) three)

/-- A fourth-order grid is available directly from the first two
selected spectra, even if neither return is supported in its original
nonzero source set. -/
def RegisteredGridSpectrum.fourth_of_selected {C₂ C₃ : Type*} [Fintype C₂] [Fintype C₃]
    {L : Site} {U : Weight} (cover : MixedPrimaryCover L U)
    (second : RegisteredGridSpectrum L U U U 0 C₂)
    (v : Fin second.count → ℝ) (P : QuarticMeanField n M)
    (p : Fin second.count → QuarticModeField n M)
    (origin : Cut → idx) (body : Cut → Set X) (part : SmoothPartitionOfUnity Cut IM M univ)
    (hit : ∀ c x, part c x ≠ 0 → x ∈ (L.chart (origin c)).source ∧ L.chart (origin c) x ∈ body c) :
    let V : Weight := ⟨QuarticWeight.fromComponents v P p,mixedGridLabel second.labels⟩
    ∀ (third : RegisteredGridSpectrum L U V U 1 C₃)
      (w : Fin third.count → ℝ) (Q : QuarticMeanField n M)
      (q : Fin third.count → QuarticModeField n M),
      let Z : Weight := ⟨QuarticWeight.fromComponents w Q q,mixedGridLabel third.labels⟩
      RegisteredGridSpectrum L U V Z 2 Cut := by
  intro V third w Q q Z
  exact RegisteredGridSpectrum.of_occupied_modes L U V Z 2 cover.hasLetterOrder
    (fun _ ↦ second.hasLetterOrder v P p) (fun _ ↦ third.hasLetterOrder w Q q)
    origin body part hit

#print axioms occupiedFourthPalette_bound
#print axioms RegisteredGridSpectrum.fourth_of_selected

#print axioms MixedPrimaryCover.hasLetterOrder
#print axioms RegisteredGridSpectrum.hasLetterOrder
#print axioms MixedPhysicalWeight.velocity_of_occupiedLetters
#print axioms occupied_integer_feedback
#print axioms RegisteredGridSpectrum.of_occupied_modes
#print axioms MixedPhysicalWeight.occupiedLetters_bound

/-- Keep the funded partition and the room assignment fixed through
the three solves. The selected letters may change at each stage. -/
def RegisteredGridSpectrum.on_rooms (L : Site) (U V Z : Weight) (i : Fin 3)
    (first : U.hasLetterOrder 1) (second : 1 ≤ i.val → V.hasLetterOrder 2)
    (third : 2 ≤ i.val → Z.hasLetterOrder 3)
    (chart : Cut → idx) (part : SmoothPartitionOfUnity Cut IM M univ)
    (inside : ∀ c, tsupport (part c) ⊆ (L.chart (chart c)).source) :
    RegisteredGridSpectrum L U V Z i Cut :=
  RegisteredGridSpectrum.of_occupied_modes L U V Z i first second third chart
    (fun c ↦ (L.chart (chart c)) '' tsupport (part c)) part (by
      intro c x nz
      have support : x ∈ tsupport (part c) := subset_tsupport (part c : M → ℝ) nz
      exact ⟨inside c support,x,support,rfl⟩)

theorem RegisteredGridSpectrum.on_rooms_spec (L : Site) (U V Z : Weight) (i : Fin 3)
    (first : U.hasLetterOrder 1) (second : 1 ≤ i.val → V.hasLetterOrder 2)
    (third : 2 ≤ i.val → Z.hasLetterOrder 3)
    (chart : Cut → idx) (part : SmoothPartitionOfUnity Cut IM M univ)
    (inside : ∀ c, tsupport (part c) ⊆ (L.chart (chart c)).source) :
    let G := RegisteredGridSpectrum.on_rooms L U V Z i first second third chart part inside
    G.partition = part ∧ G.origin = chart ∧ ∀ c,
      G.body c ⊆ (L.chart (chart c)).target ∧
      G.palette c = occupiedFeedbackPalette U V Z i (tsupport (part c)) := by
  intro G
  refine ⟨rfl,rfl,?_⟩
  intro c
  let e := L.chart (chart c)
  constructor
  · change e '' tsupport (part c) ⊆ e.target
    rintro y ⟨x,hx,rfl⟩
    exact e.map_source (inside c hx)
  · have back : e.symm '' (e '' tsupport (part c)) = tsupport (part c) := by
      ext x
      constructor
      · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
        rw [e.left_inv (inside c hz)]
        exact hz
      · exact fun hx ↦ ⟨e x,⟨x,hx,rfl⟩,e.left_inv (inside c hx)⟩
    exact congrArg (occupiedFeedbackPalette U V Z i) back

#print axioms RegisteredGridSpectrum.on_rooms
#print axioms RegisteredGridSpectrum.on_rooms_spec

theorem RegisteredGridSpectrum.exists_successive_rooms
    (L : Site) (U : Weight) (cover : MixedPrimaryCover L U)
    (chart : Cut → idx) (part : SmoothPartitionOfUnity Cut IM M univ)
    (inside : ∀ c, tsupport (part c) ⊆ (L.chart (chart c)).source) :
    ∃ G₂ : RegisteredGridSpectrum L U U U 0 Cut,
      G₂.partition = part ∧ G₂.origin = chart ∧
      (∀ c, G₂.body c ⊆ (L.chart (chart c)).target ∧
        G₂.palette c = U.occupiedLetters (tsupport (part c))) ∧
      ∀ (v : Fin G₂.count → ℝ) (P : QuarticMeanField n M)
        (p : Fin G₂.count → QuarticModeField n M),
      let V : Weight := ⟨QuarticWeight.fromComponents v P p,mixedGridLabel G₂.labels⟩
      ∃ G₃ : RegisteredGridSpectrum L U V U 1 Cut,
        G₃.partition = part ∧ G₃.origin = chart ∧
        (∀ c, G₃.body c = G₂.body c ∧ G₃.palette c =
          U.occupiedLetters (tsupport (part c)) ∪ V.occupiedLetters (tsupport (part c))) ∧
        ∀ (w : Fin G₃.count → ℝ) (Q : QuarticMeanField n M)
          (q : Fin G₃.count → QuarticModeField n M),
        let Z : Weight := ⟨QuarticWeight.fromComponents w Q q,mixedGridLabel G₃.labels⟩
        ∃ G₄ : RegisteredGridSpectrum L U V Z 2 Cut,
          G₄.partition = part ∧ G₄.origin = chart ∧
          ∀ c, G₄.body c = G₂.body c ∧
            G₄.palette c = occupiedFeedbackPalette U V Z 2 (tsupport (part c)) ∧
            (G₄.palette c).card ≤ (U.occupiedModes (tsupport (part c))).card +
              (V.occupiedModes (tsupport (part c))).card * 2 + (Z.occupiedModes (tsupport (part c))).card * 3 := by
  have one := cover.hasLetterOrder
  let G₂ := RegisteredGridSpectrum.on_rooms L U U U 0 one (fun h ↦ by omega) (fun h ↦ by omega)
    chart part inside
  have h₂ := RegisteredGridSpectrum.on_rooms_spec L U U U 0 one (fun h ↦ by omega) (fun h ↦ by omega)
    chart part inside
  refine ⟨G₂,rfl,rfl,?_,?_⟩
  · intro c
    refine ⟨(h₂.2.2 c).1,?_⟩
    simpa [occupiedFeedbackPalette] using (h₂.2.2 c).2
  intro v P p V
  have two : V.hasLetterOrder 2 := G₂.hasLetterOrder v P p
  let G₃ := RegisteredGridSpectrum.on_rooms L U V U 1 one (fun _ ↦ two) (fun h ↦ by omega)
    chart part inside
  have h₃ := RegisteredGridSpectrum.on_rooms_spec L U V U 1 one (fun _ ↦ two) (fun h ↦ by omega)
    chart part inside
  refine ⟨G₃,rfl,rfl,?_,?_⟩
  · intro c
    refine ⟨rfl,?_⟩
    simpa [occupiedFeedbackPalette] using (h₃.2.2 c).2
  intro w Q q Z
  have three : Z.hasLetterOrder 3 := G₃.hasLetterOrder w Q q
  let G₄ := RegisteredGridSpectrum.on_rooms L U V Z 2 one (fun _ ↦ two) (fun _ ↦ three)
    chart part inside
  have h₄ := RegisteredGridSpectrum.on_rooms_spec L U V Z 2 one (fun _ ↦ two) (fun _ ↦ three)
    chart part inside
  refine ⟨G₄,rfl,rfl,fun c ↦ ⟨rfl,(h₄.2.2 c).2,?_⟩⟩
  exact le_trans (congrArg Finset.card (h₄.2.2 c).2).le
    (occupiedFourthPalette_bound U V Z one two three _)

#print axioms RegisteredGridSpectrum.exists_successive_rooms
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Convergence
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M

theorem occupiedFeedbackPalette_mono (U V Z : Weight) (room : Set M)
    {i j : Fin 3} (h : i.val ≤ j.val) :
    occupiedFeedbackPalette U V Z i room ⊆ occupiedFeedbackPalette U V Z j room := by
  have keep (t : ℕ) (S : Finset κ) :
      (if t ≤ i.val then S else ∅) ⊆ (if t ≤ j.val then S else ∅) := by
    by_cases live : t ≤ i.val
    · simp [live,live.trans h]
    · simp [live]
  intro l hl
  simp only [occupiedFeedbackPalette,Finset.mem_union] at hl ⊢
  rcases hl with (hu | hv) | hz
  · exact Or.inl (Or.inl hu)
  · exact Or.inl (Or.inr (keep 1 (V.occupiedLetters room) hv))
  · exact Or.inr (keep 2 (Z.occupiedLetters room) hz)

/-- The same three occupancy caps work for each degree on a room.
Both quadratures of a mode count as one slot in its weight. -/
theorem occupiedFeedbackPalette_uniform (U V Z : Weight)
    (one : U.hasLetterOrder 1) (two : V.hasLetterOrder 2) (three : Z.hasLetterOrder 3)
    (room : Set M) {A B C : ℕ}
    (hu : (U.occupiedModes room).card ≤ A)
    (hv : (V.occupiedModes room).card ≤ B)
    (hz : (Z.occupiedModes room).card ≤ C) (i : Fin 3) :
    (occupiedFeedbackPalette U V Z i room).card ≤ A + 2*B + 3*C := by
  have le : i.val ≤ (2 : Fin 3).val := by omega
  refine (Finset.card_le_card (occupiedFeedbackPalette_mono U V Z room le)).trans ?_
  exact (occupiedFourthPalette_bound U V Z one two three room).trans (by omega)

namespace RegisteredGridSpectrum

/-- Count selected labels over any set of contributing rooms. The
cell is retained in the index, including when two cells share a label. -/
theorem count_over_rooms {L : Site} {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut) {K : ℕ}
    (slots : Finset (Fin G.count)) (cells : Finset Cut)
    (used : ∀ a ∈ slots, mixedGridCell G.labels a ∈ cells)
    (cap : ∀ c ∈ cells, (G.palette c).card ≤ K) :
    slots.card ≤ cells.card * (1+2*K)^(i.val+2) := by
  let pick := fun a ↦ (mixedGridCell G.labels a,mixedGridLabel G.labels a)
  let tagged := fun c ↦ (G.labels c).image (fun l ↦ (c,l))
  have incl : slots.image pick ⊆ cells.biUnion tagged := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_biUnion.mpr ⟨mixedGridCell G.labels a,used a ha,?_⟩
    exact Finset.mem_image.mpr ⟨mixedGridLabel G.labels a,(mixedGridIndex G.labels a).2.property,rfl⟩
  calc
    slots.card = (slots.image pick).card := (Finset.card_image_of_injective slots
      (mixedGridCell_label_injective G.labels)).symm
    _ ≤ (cells.biUnion tagged).card := Finset.card_le_card incl
    _ ≤ ∑ c ∈ cells, (tagged c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ cells, (1+2*K)^(i.val+2) := by
      refine Finset.sum_le_sum fun c hc ↦ ?_
      have sub : G.labels c ⊆ integerPrimaryWords (G.palette c) (i.val+2) := by
        unfold labels selectedReturnWordSet
        exact integerPatchActive_subset _ _ _ _
      have base : 1+2*(G.palette c).card ≤ 1+2*K := by
        have := cap c hc
        omega
      calc
        (tagged c).card ≤ (G.labels c).card := Finset.card_image_le
        _ ≤ _ := (Finset.card_le_card sub).trans
          ((integerPrimaryWords_card _ _).trans (pow_le_pow_left₀ (Nat.zero_le _) base _))
    _ = _ := by simp [Finset.sum_const]

theorem count_of_room_palette {L : Site} {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut) {K : ℕ}
    (cap : ∀ c, (G.palette c).card ≤ K) :
    G.count ≤ Fintype.card Cut * (1+2*K)^(i.val+2) := by
  simpa only [Finset.card_univ,Fintype.card_fin] using
    G.count_over_rooms (K:=K) Finset.univ Finset.univ
      (fun _ _ ↦ Finset.mem_univ _) (fun c _ ↦ cap c)

/-- The three room grids use the same assigned charts and partition. -/
abbrev secondPriceGrid (L : Site) (U : Weight) (cover : MixedPrimaryCover L U)
    (chart : Cut → idx) (part : SmoothPartitionOfUnity Cut IM M univ)
    (inside : ∀ c, tsupport (part c) ⊆ (L.chart (chart c)).source) :
    RegisteredGridSpectrum L U U U 0 Cut :=
  on_rooms L U U U 0 cover.hasLetterOrder
    (fun h ↦ False.elim (Nat.not_succ_le_self 0 h))
    (fun h ↦ False.elim (Nat.not_succ_le_self 0 ((Nat.le_succ 1).trans h))) chart part inside

abbrev thirdPriceGrid (L : Site) (U V : Weight) (cover : MixedPrimaryCover L U)
    (two : V.hasLetterOrder 2)
    (chart : Cut → idx) (part : SmoothPartitionOfUnity Cut IM M univ)
    (inside : ∀ c, tsupport (part c) ⊆ (L.chart (chart c)).source) :
    RegisteredGridSpectrum L U V U 1 Cut :=
  on_rooms L U V U 1 cover.hasLetterOrder (fun _ ↦ two)
    (fun h ↦ False.elim (Nat.not_succ_le_self 1 h)) chart part inside

abbrev fourthPriceGrid (L : Site) (U V Z : Weight) (cover : MixedPrimaryCover L U)
    (two : V.hasLetterOrder 2) (three : Z.hasLetterOrder 3)
    (chart : Cut → idx) (part : SmoothPartitionOfUnity Cut IM M univ)
    (inside : ∀ c, tsupport (part c) ⊆ (L.chart (chart c)).source) :
    RegisteredGridSpectrum L U V Z 2 Cut :=
  on_rooms L U V Z 2 cover.hasLetterOrder (fun _ ↦ two) (fun _ ↦ three) chart part inside

/-- These are the individual caps and their sum for any three grids. -/
abbrev RoomPriceBounds {L : Site} {U V Z : Weight}
    (G₂ : RegisteredGridSpectrum L U U U 0 Cut)
    (G₃ : RegisteredGridSpectrum L U V U 1 Cut)
    (G₄ : RegisteredGridSpectrum L U V Z 2 Cut) (K : ℕ) : Prop :=
  (∀ c, (G₂.palette c).card ≤ K ∧ (G₃.palette c).card ≤ K ∧ (G₄.palette c).card ≤ K) ∧
  G₂.count ≤ Fintype.card Cut * (1+2*K)^2 ∧
  G₃.count ≤ Fintype.card Cut * (1+2*K)^3 ∧
  G₄.count ≤ Fintype.card Cut * (1+2*K)^4 ∧
  G₂.count + G₃.count + G₄.count ≤
    Fintype.card Cut * ((1+2*K)^2 + (1+2*K)^3 + (1+2*K)^4)

private theorem roomPriceBounds_of_caps {L : Site} {U V Z : Weight}
    (G₂ : RegisteredGridSpectrum L U U U 0 Cut)
    (G₃ : RegisteredGridSpectrum L U V U 1 Cut)
    (G₄ : RegisteredGridSpectrum L U V Z 2 Cut) (K : ℕ)
    (caps : ∀ c, (G₂.palette c).card ≤ K ∧ (G₃.palette c).card ≤ K ∧ (G₄.palette c).card ≤ K) :
    RoomPriceBounds G₂ G₃ G₄ K := by
  have a : G₂.count ≤ Fintype.card Cut * (1+2*K)^2 :=
    count_of_room_palette G₂ (K:=K) (fun c ↦ (caps c).1)
  have b : G₃.count ≤ Fintype.card Cut * (1+2*K)^3 :=
    count_of_room_palette G₃ (K:=K) (fun c ↦ (caps c).2.1)
  have d : G₄.count ≤ Fintype.card Cut * (1+2*K)^4 :=
    count_of_room_palette G₄ (K:=K) (fun c ↦ (caps c).2.2)
  refine ⟨caps,a,b,d,?_⟩
  simpa only [Nat.mul_add] using Nat.add_le_add (Nat.add_le_add a b) d

theorem roomPriceBounds_of_occupancy (L : Site) (U V Z : Weight) (cover : MixedPrimaryCover L U)
    (two : V.hasLetterOrder 2) (three : Z.hasLetterOrder 3)
    (chart : Cut → idx) (part : SmoothPartitionOfUnity Cut IM M univ)
    (inside : ∀ c, tsupport (part c) ⊆ (L.chart (chart c)).source) (A B C : ℕ)
    (occupied : ∀ c, (U.occupiedModes (tsupport (part c))).card ≤ A ∧
      (V.occupiedModes (tsupport (part c))).card ≤ B ∧
      (Z.occupiedModes (tsupport (part c))).card ≤ C) :
    RoomPriceBounds (secondPriceGrid L U cover chart part inside)
      (thirdPriceGrid L U V cover two chart part inside)
      (fourthPriceGrid L U V Z cover two three chart part inside) (A+2*B+3*C) := by
  apply roomPriceBounds_of_caps
  intro c
  obtain ⟨hu,hv,hz⟩ := occupied c
  have bound := occupiedFeedbackPalette_uniform U V Z cover.hasLetterOrder two three
    (tsupport (part c)) hu hv hz
  have h₂ := on_rooms_spec L U U U 0 cover.hasLetterOrder
    (fun h ↦ False.elim (Nat.not_succ_le_self 0 h))
    (fun h ↦ False.elim (Nat.not_succ_le_self 0 ((Nat.le_succ 1).trans h))) chart part inside
  have h₃ := on_rooms_spec L U V U 1 cover.hasLetterOrder (fun _ ↦ two)
    (fun h ↦ False.elim (Nat.not_succ_le_self 1 h)) chart part inside
  have h₄ := on_rooms_spec L U V Z 2 cover.hasLetterOrder
    (fun _ ↦ two) (fun _ ↦ three) chart part inside
  refine ⟨(congrArg Finset.card (h₂.2.2 c).2).le.trans ?_,
    (congrArg Finset.card (h₃.2.2 c).2).le.trans ?_,
    (congrArg Finset.card (h₄.2.2 c).2).le.trans (bound 2)⟩
  · simpa [occupiedFeedbackPalette] using bound 0
  · simpa [occupiedFeedbackPalette] using bound 1

abbrev pricedReturn {L : Site} {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut)
    (v : Fin G.count → ℝ) (P : QuarticMeanField n M)
    (p : Fin G.count → QuarticModeField n M) : Weight :=
  ⟨QuarticWeight.fromComponents v P p,mixedGridLabel G.labels⟩

/-- Each actual return fixes the letter order for the next spectrum.
The same three local occupancy bounds pay all rooms of all three grids. -/
theorem successive_room_prices (L : Site) (U : Weight) (cover : MixedPrimaryCover L U)
    (chart : Cut → idx) (part : SmoothPartitionOfUnity Cut IM M univ)
    (inside : ∀ c, tsupport (part c) ⊆ (L.chart (chart c)).source) (A B C : ℕ) :
    ∀ (v : Fin (secondPriceGrid L U cover chart part inside).count → ℝ) (P : QuarticMeanField n M)
      (p : Fin (secondPriceGrid L U cover chart part inside).count → QuarticModeField n M),
    ∀ (w : Fin (thirdPriceGrid L U (pricedReturn (secondPriceGrid L U cover chart part inside) v P p) cover (hasLetterOrder (secondPriceGrid L U cover chart part inside) v P p) chart part inside).count → ℝ) (Q : QuarticMeanField n M)
      (q : Fin (thirdPriceGrid L U (pricedReturn (secondPriceGrid L U cover chart part inside) v P p) cover (hasLetterOrder (secondPriceGrid L U cover chart part inside) v P p) chart part inside).count → QuarticModeField n M),
    (∀ c, (U.occupiedModes (tsupport (part c))).card ≤ A ∧
      ((pricedReturn (secondPriceGrid L U cover chart part inside) v P p).occupiedModes (tsupport (part c))).card ≤ B ∧
      ((pricedReturn (thirdPriceGrid L U (pricedReturn (secondPriceGrid L U cover chart part inside) v P p) cover (hasLetterOrder (secondPriceGrid L U cover chart part inside) v P p) chart part inside) w Q q).occupiedModes (tsupport (part c))).card ≤ C) →
    RoomPriceBounds (secondPriceGrid L U cover chart part inside)
      (thirdPriceGrid L U (pricedReturn (secondPriceGrid L U cover chart part inside) v P p) cover (hasLetterOrder (secondPriceGrid L U cover chart part inside) v P p) chart part inside)
      (fourthPriceGrid L U (pricedReturn (secondPriceGrid L U cover chart part inside) v P p) (pricedReturn (thirdPriceGrid L U (pricedReturn (secondPriceGrid L U cover chart part inside) v P p) cover (hasLetterOrder (secondPriceGrid L U cover chart part inside) v P p) chart part inside) w Q q) cover (hasLetterOrder (secondPriceGrid L U cover chart part inside) v P p) (hasLetterOrder (thirdPriceGrid L U (pricedReturn (secondPriceGrid L U cover chart part inside) v P p) cover (hasLetterOrder (secondPriceGrid L U cover chart part inside) v P p) chart part inside) w Q q) chart part inside) (A+2*B+3*C) :=
  fun v P p w Q q occupied ↦ roomPriceBounds_of_occupancy L U
    (pricedReturn (secondPriceGrid L U cover chart part inside) v P p)
    (pricedReturn (thirdPriceGrid L U (pricedReturn (secondPriceGrid L U cover chart part inside) v P p) cover (hasLetterOrder (secondPriceGrid L U cover chart part inside) v P p) chart part inside) w Q q) cover
    (hasLetterOrder (secondPriceGrid L U cover chart part inside) v P p)
    (hasLetterOrder (thirdPriceGrid L U (pricedReturn (secondPriceGrid L U cover chart part inside) v P p) cover (hasLetterOrder (secondPriceGrid L U cover chart part inside) v P p) chart part inside) w Q q)
    chart part inside A B C occupied

#print axioms count_over_rooms
#print axioms successive_room_prices
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Convergence
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M

/-- Pull an observation back over all source cells whose placed
windows meet it, including the full extent of the cutoff. -/
def returnSourceRegion (room window : Cut → Set M) (B : Set M) : Set M :=
  B ∪ {y | ∃ c, y ∈ room c ∧ ∃ x ∈ B, x ∈ window c}

theorem MixedPhysicalWeight.occupiedLetters_mono (U : Weight) {B C : Set M} (h : B ⊆ C) :
    U.occupiedLetters B ⊆ U.occupiedLetters C := by
  intro l hl
  obtain ⟨a,ha,letter⟩ := Finset.mem_biUnion.mp hl
  obtain ⟨_,x,hx,live⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,h hx,live⟩,letter⟩

def MixedPhysicalWeight.carriedByRooms (W : Weight)
    (window : Cut → Set M) (palette : Cut → Finset κ) : Prop :=
  ∀ a, ∃ c, (W.label a).support ⊆ palette c ∧
    tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) ⊆ window c

theorem RegisteredGridSpectrum.output_carried [Fintype Cut]
    {L : Site} {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut)
    (w : Fin G.count → ℝ) (P : QuarticMeanField n M) (p : Fin G.count → QuarticModeField n M)
    (window : Cut → Set M) (palette : Cut → Finset κ)
    (inside : ∀ c, G.palette c ⊆ palette c)
    (placed : ∀ a, tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
      window (mixedGridCell G.labels a)) :
    let W : Weight := ⟨QuarticWeight.fromComponents w P p,mixedGridLabel G.labels⟩
    W.carriedByRooms window palette := by
  intro W a
  let c := mixedGridCell G.labels a
  have selected : mixedGridLabel G.labels a ∈ selectedReturnWordSet (G.palette c)
      (i.val+2) (G.body c) (L.forcing U V Z i (G.origin c)) :=
    (mixedGridIndex G.labels a).2.property
  exact ⟨c,fun _ h ↦ inside c ((selectedReturnWordSet_spec selected).2.1 h),placed a⟩

private theorem room_letters_pullback {W : Weight} {window : Cut → Set M}
    {palette : Cut → Finset κ} (placed : W.carriedByRooms window palette)
    (B : Set M) (P : Finset κ)
    (pay : ∀ c, (∃ x ∈ B, x ∈ window c) → palette c ⊆ P) :
    W.occupiedLetters B ⊆ P := by
  intro l hl
  obtain ⟨a,ha,letter⟩ := Finset.mem_biUnion.mp hl
  obtain ⟨_,x,hx,active⟩ := Finset.mem_filter.mp ha
  obtain ⟨c,used,sub⟩ := placed a
  exact pay c ⟨x,hx,sub active⟩ (used letter)

theorem occupiedThirdPalette_pullback (U V : Weight)
    (room window : Cut → Set M)
    (second : V.carriedByRooms window (fun c ↦ U.occupiedLetters (room c))) (B : Set M) :
    U.occupiedLetters B ∪ V.occupiedLetters B ⊆
      U.occupiedLetters (returnSourceRegion room window B) := by
  refine Finset.union_subset (U.occupiedLetters_mono Set.subset_union_left)
    (room_letters_pullback second B _ ?_)
  intro c hit
  exact U.occupiedLetters_mono (fun _ hy ↦ Or.inr ⟨c,hy,hit⟩)

/-- All three spectra use letters from the primary field on the region
obtained by following the two actual support enlargements back in order. -/
theorem occupiedFeedbackPalette_pullback (U V Z : Weight)
    (room w₂ w₃ : Cut → Set M)
    (second : V.carriedByRooms w₂ (fun c ↦ U.occupiedLetters (room c)))
    (third : Z.carriedByRooms w₃ (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c)))
    (B : Set M) (i : Fin 3) :
    occupiedFeedbackPalette U V Z i B ⊆
      U.occupiedLetters (returnSourceRegion room w₂ (returnSourceRegion room w₃ B)) := by
  let C := returnSourceRegion room w₃ B
  let P := U.occupiedLetters C ∪ V.occupiedLetters C
  have incl : B ⊆ C := Set.subset_union_left
  have last : Z.occupiedLetters B ⊆ P := by
    refine room_letters_pullback third B P ?_
    intro c hit
    have hc : room c ⊆ C := fun _ hy ↦ Or.inr ⟨c,hy,hit⟩
    exact Finset.union_subset_union (U.occupiedLetters_mono hc) (V.occupiedLetters_mono hc)
  intro l hl
  apply occupiedThirdPalette_pullback U V room w₂ second C
  have hi : i.val ≤ (2 : Fin 3).val := by omega
  have member := occupiedFeedbackPalette_mono U V Z B hi hl
  change l ∈ (U.occupiedLetters B ∪ (if 1 ≤ (2:ℕ) then V.occupiedLetters B else ∅)) ∪
    (if 2 ≤ (2:ℕ) then Z.occupiedLetters B else ∅) at member
  rw [if_pos (by decide : 1 ≤ (2:ℕ)),if_pos le_rfl] at member
  rcases Finset.mem_union.mp member with older | hz
  · exact Finset.union_subset_union (U.occupiedLetters_mono incl) (V.occupiedLetters_mono incl) older
  · exact last hz

theorem RegisteredGridSpectrum.count_from_primary [Fintype Cut]
    {L : Site} {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut) (cover : MixedPrimaryCover L U)
    (room w₂ w₃ : Cut → Set M)
    (second : 1 ≤ i.val → V.carriedByRooms w₂ (fun c ↦ U.occupiedLetters (room c)))
    (third : 2 ≤ i.val → Z.carriedByRooms w₃ (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c)))
    (source : ∀ c, G.palette c ⊆ occupiedFeedbackPalette U V Z i (room c))
    (slots : Finset (Fin G.count)) (cells : Finset Cut)
    (used : ∀ a ∈ slots, mixedGridCell G.labels a ∈ cells)
    (K : ℕ) (cap : ∀ c ∈ cells, (U.occupiedModes
      (returnSourceRegion room w₂ (returnSourceRegion room w₃ (room c)))).card ≤ K) :
    slots.card ≤ cells.card * (1+2*K)^(i.val+2) := by
  refine G.count_over_rooms (K:=K) slots cells used ?_
  intro c hc
  let B := room c
  let C := returnSourceRegion room w₃ B
  have incl : B ⊆ C := fun _ hx ↦ Or.inl hx
  have inc : occupiedFeedbackPalette U V Z i B ⊆
      U.occupiedLetters (returnSourceRegion room w₂ C) := by
    intro l hl
    by_cases hi : 2 ≤ i.val
    · exact occupiedFeedbackPalette_pullback U V Z room w₂ w₃
        (second (by omega)) (third hi) B i hl
    unfold occupiedFeedbackPalette at hl
    rw [if_neg hi,Finset.union_empty] at hl
    by_cases hj : 1 ≤ i.val
    · rw [if_pos hj] at hl
      apply occupiedThirdPalette_pullback U V room w₂ (second hj) C
      exact Finset.union_subset_union (U.occupiedLetters_mono incl) (V.occupiedLetters_mono incl) hl
    · rw [if_neg hj,Finset.union_empty] at hl
      exact U.occupiedLetters_mono (fun _ hx ↦ Or.inl (incl hx)) hl
  have small := U.occupiedLetters_bound cover.hasLetterOrder
    (returnSourceRegion room w₂ (returnSourceRegion room w₃ (room c)))
  rw [Nat.mul_one] at small
  exact (Finset.card_le_card ((source c).trans inc)).trans (small.trans (cap c hc))

#print axioms RegisteredGridSpectrum.output_carried
#print axioms occupiedFeedbackPalette_pullback
#print axioms RegisteredGridSpectrum.count_from_primary
end CriticalEmbedding.Convergence
end


noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

/-- Keep the same tags and lattice coordinates as the primary cover.
Only the halo is enlarged when the observation is a set of points. -/
theorem MixedPrimaryCover.occupied_card_on_region
    {L : Site} {U : Weight} (cover : MixedPrimaryCover L U) {J : Type*} [Fintype J]
    (B : Set M) (tag : Fin U.weight.count → J) (origin center : J → X)
    (mesh : J → {s : ℝ // 0 < s}) (index : Fin U.weight.count → Fin n → ℤ)
    (unique : Injective (fun a ↦ (tag a,index a)))
    {R H : ℝ} (hR : 0 ≤ R) (hH : 0 ≤ H)
    (halo : ∀ a, ∀ y ∈ cover.body a, ∀ j,
      |(y - nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)) j| ≤
        (mesh (tag a) : ℝ) * R)
    (spread : ∀ a, ∀ y ∈ cover.body a, (L.chart (cover.source a)).symm y ∈ B →
      ∀ j, |(center (tag a) - y) j| ≤ (mesh (tag a) : ℝ) * H) :
    ((U.occupiedModes B).card:ℝ) ≤ (Fintype.card J:ℝ)*(2*(R+H)+5)^n := by
  let coord (j : J) : Fin n → ℝ := ((mesh j:ℝ)⁻¹ • (center j - origin j))
  refine primary_grid_card_of_real_coordinate_bounds (U.occupiedModes B) tag index unique
    coord (add_nonneg hR hH) ?_
  intro a ha
  obtain ⟨_,x,hx,used⟩ := Finset.mem_filter.mp ha
  have bodyHit : x ∈ (L.chart (cover.source a)).symm '' cover.body a :=
    used.elim (fun h ↦ cover.realBody a h) (fun h ↦ cover.imagBody a h)
  obtain ⟨y,hy,rfl⟩ := bodyHit
  apply primaryGrid_coordinate_bound (origin (tag a)) (center (tag a)) (mesh (tag a)) (index a)
  intro j
  let site := nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)
  have split : center (tag a) - site = (y - site) + (center (tag a) - y) := by abel
  change |(center (tag a) - site) j| ≤ _
  rw [split,PiLp.add_apply,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (halo a y hy j) (spread a y hy hx j))

/-- The diameter estimate follows the two actual transfers from the
observation. No global bound on the number of returning modes is used. -/
theorem returnSourceRegion_distance (room window : Cut → Set M)
    (d : M → M → ℝ) (triangle : ∀ x y z, d x z ≤ d x y + d y z)
    (x : M) (B : Set M) (r D₀ : ℝ) (nonnegative : 0 ≤ D₀)
    (initial : ∀ y ∈ B, d x y ≤ r)
    (step : ∀ c, ∀ u ∈ window c, ∀ v ∈ room c, d u v ≤ D₀) :
    ∀ y ∈ returnSourceRegion room window B, d x y ≤ r + D₀ := by
  rintro y (hy | ⟨c,hc,u,hu,hit⟩)
  · exact (initial y hy).trans (le_add_of_nonneg_right nonnegative)
  · exact (triangle x u y).trans (add_le_add (initial u hu) (step c u hit y hc))

#print axioms MixedPrimaryCover.occupied_card_on_region
#print axioms returnSourceRegion_distance
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- At each observation charge the retained slots from the contributing
rooms. The same slots pay the value and every error order. The room
and palette bounds may both depend on the observation. -/
theorem RegisteredGridSpectrum.quarticModeBill_of_room_prices
    {L : MixedPhysicalSite κ idx n M} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut) (m : ℕ)
    (data : QuarticComponentData n idx G.count)
    (keep : Fin G.count → Prop) [DecidablePred keep]
    (prices : ∀ b z, z ∈ L.obs b →
      ∃ (cells : Finset Cut) (R K : ℕ) (p q : ℝ),
        cells.card ≤ R ∧ (∀ c ∈ cells, (G.palette c).card ≤ K) ∧
        (∀ a, keep a → mixedGridCell G.labels a ∉ cells →
          data.packetValue b z a = 0 ∧ ∀ k ≤ m, data.packetError b z k a = 0) ∧
        (∀ a, keep a → mixedGridCell G.labels a ∈ cells →
          (Real.sqrt L.amplitude)^(i.succ.val+1)*data.packetValue b z a ≤ p ∧
          ∀ k ≤ m, (Real.sqrt L.amplitude)^(i.succ.val+1)*data.packetError b z k a ≤ q) ∧
        ((R*(1+2*K)^(i.val+2) : ℕ):ℝ)*p ≤
          L.amplitude^(((i.succ.val:ℝ)+1)/2-1/40)*L.δ^(-3*(i.succ.val:ℝ)/2) ∧
        ((R*(1+2*K)^(i.val+2) : ℕ):ℝ)*q ≤ L.amplitude^(2+1/8:ℝ)) :
    quarticModeBill L i.succ m data keep := by
  refine quarticModeBill_of_active_prices L i.succ m data keep ?_
  intro b z hz
  obtain ⟨cells,R,K,p,q,rooms,palette,off,cap,move,last⟩ := prices b z hz
  classical
  let A := Finset.univ.filter fun a : Fin G.count ↦ keep a ∧ mixedGridCell G.labels a ∈ cells
  let count := R*(1+2*K)^(i.val+2)
  have mem (a : Fin G.count) : a ∈ A ↔ keep a ∧ mixedGridCell G.labels a ∈ cells := by
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and]
  have size : A.card ≤ count :=
    (G.count_over_rooms A cells (fun a ha ↦ ((mem a).mp ha).2) palette).trans
      (Nat.mul_le_mul_right _ rooms)
  have charge {x y : ℝ} (ny : 0 ≤ y) (paid : (count:ℝ)*x ≤ y) :
      (count:ℝ)*max 0 x ≤ y := by
    rcases le_total 0 x with h | h
    · rwa [max_eq_right h]
    · rw [max_eq_left h,mul_zero]
      exact ny
  refine ⟨A,count,max 0 p,max 0 q,fun a ha ↦ ((mem a).mp ha).1,size,?_,?_,
    le_max_left _ _,le_max_left _ _,?_,?_⟩
  · intro a ha absent
    exact off a ha (fun hc ↦ absent ((mem a).mpr ⟨ha,hc⟩))
  · intro a ha
    obtain ⟨kept,here⟩ := (mem a).mp ha
    obtain ⟨value,err⟩ := cap a kept here
    exact ⟨value.trans (le_max_right _ _),fun k hk ↦ (err k hk).trans (le_max_right _ _)⟩
  · have width : 0 ≤ L.δ := Real.rpow_nonneg L.positive.le _
    exact charge (mul_nonneg (Real.rpow_nonneg L.positive.le _) (Real.rpow_nonneg width _)) move
  · exact charge (Real.rpow_nonneg L.positive.le _) last

#print axioms RegisteredGridSpectrum.quarticModeBill_of_room_prices
end CriticalEmbedding.Convergence
end


noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M]
  {J S F : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- The cubic mean is identically free for the output of the actual
quadratic solve, including signed doubles and mixed two-letter slots. -/
theorem RegisteredSplitStage.exists_zero_cubic_mean
    {j : S ≃ₗ[ℝ] SymmetricSquare (E n)} {β : Module.Basis J ℝ (StrongDual ℝ (E n))}
    {basis : Module.Basis J ℝ F} {site : MixedPhysicalSite κ «ι» n M}
    {phase : κ → M → ℝ} {wave : κ → ℝ} {r m : ℕ} {raw : Fin 3 → MixedInverseRates}
    {cost : NativeGridSeedCosts} {U : MixedPhysicalWeight κ n M} {Cut : Type*} [Fintype Cut]
    (A : RegisteredSplitStage (q:=q) j β basis site phase wave r m raw cost U U U 0 Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U) (zero : U.weight.mean = 0) :
    ∃ mean : MaterialGridMeanData (q:=q) j β basis site phase wave r m raw cost U A.output U 1,
      mean.count = 0 ∧ (∀ b z, mean.value b z = 0) ∧ (∀ b z k, mean.error b z k = 0) := by
  let G := A.spectrum
  have selected (a : Fin A.output.weight.count) :
      ∃ (b : «ι») (palette : Finset κ) (O : Set (E n)),
        A.output.label a ∈ selectedReturnWordSet palette 2 O
          ((site.withMaterialPhases phase wave).forcing U U U 0 b) := by
    let c := mixedGridCell G.labels a
    exact ⟨G.origin c,G.palette c,G.body c,(mixedGridIndex G.labels a).2.property⟩
  exact ⟨selectedQuadratic_cubicMeanData (q:=q) j β basis site phase wave r m raw cost
    U A.output U cover zero selected,rfl,fun _ _ ↦ rfl,fun _ _ _ ↦ rfl⟩

#print axioms RegisteredSplitStage.exists_zero_cubic_mean
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Row" => κ →₀ ℤ

/-- Only primary bodies containing the observing point meet this smaller
open chart neighbourhood. No radius or separation input is needed. -/
theorem exists_local_primary_palette (L : Site) (U : Weight) (P : MixedPrimaryCover L U)
    (b : «ι») (z : X) (hz : z ∈ (L.chart b).target) :
    ∃ O : Set X, IsOpen O ∧ O ⊆ (L.chart b).target ∧ z ∈ O ∧
      ∀ l ∈ fourierCellPrimaryPalette L U P b O, ∃ a, P.primary a = l ∧
        (L.chart b).symm z ∈ (L.chart (P.source a)).symm '' P.body a := by
  classical
  let x := (L.chart b).symm z
  let body := fun a ↦ (L.chart (P.source a)).symm '' P.body a
  let keep := fun a ↦ {y : M | y ∈ body a → x ∈ body a}
  have opened (a) : IsOpen (keep a) := by
    by_cases hit : x ∈ body a
    · have eq : keep a = univ := Set.eq_univ_of_forall (fun _ _ ↦ hit)
      rw [eq]
      exact isOpen_univ
    · have eq : keep a = (body a)ᶜ := by
        ext y
        exact ⟨fun h hy ↦ hit (h hy), fun h hy ↦ (h hy).elim⟩
      rw [eq]
      exact (P.closed a).isOpen_compl
  let O := (L.chart b).target ∩ (L.chart b).symm ⁻¹' (⋂ a, keep a)
  have op : IsOpen O := (L.chart b).symm.continuousOn.isOpen_inter_preimage
    (L.chart b).open_target (isOpen_iInter_of_finite opened)
  refine ⟨O,op,inter_subset_left,⟨hz,Set.mem_iInter.mpr fun _ h ↦ h⟩,?_⟩
  intro l hl
  obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp hl
  obtain ⟨y,hy,active⟩ := (Finset.mem_filter.mp ha).2
  have all : (L.chart b).symm y ∈ ⋂ a, keep a := hy.2
  exact ⟨a,eq,(Set.mem_iInter.mp all a) active⟩

/-- Every selected nonzero word actually meets all its primary supports
at one point. The result applies to the original closed solving cell. -/
theorem selected_word_common_primary_point
    (L : Site) (U V Z : Weight) (i : Fin 3) (P : MixedPrimaryCover L U)
    (b : «ι») (alphabet : Finset κ) (K : Set X) (inside : K ⊆ (L.chart b).target)
    (priorB : 1 ≤ i.val → L.uses V (L.forcing U U U 0))
    (priorC : 2 ≤ i.val → L.uses Z (L.forcing U V U 1))
    (l : Row) (selected : l ∈ selectedReturnWordSet alphabet (i.val+2) K (L.forcing U V Z i b)) :
    ∃ z ∈ K, ∀ j ∈ l.support, ∃ a, P.primary a = j ∧
      (L.chart b).symm z ∈ (L.chart (P.source a)).symm '' P.body a := by
  classical
  obtain ⟨_,_,_,z,hz,u,v,active⟩ := selectedReturnWordSet_spec selected
  obtain ⟨O,op,valid,mem,read⟩ := exists_local_primary_palette L U P b z (inside hz)
  have spec := physicalGrid_source_spectrum L U V Z i P (fun _ : Unit ↦ b)
    (fun _ ↦ O) (fun _ ↦ op) (fun _ ↦ valid) priorB priorC () z mem u v
  let pal := fourierCellPrimaryPalette L U P b O
  have word : l ∈ integerPrimaryWords pal (i.val+2) := by
    by_contra absent
    have opposite : -l ∉ integerPrimaryWords pal (i.val+2) := fun yes ↦
      absent (by simpa using integerPrimaryWords_neg yes)
    obtain ⟨p₁,q₁⟩ := spec _ absent
    obtain ⟨p₂,q₂⟩ := spec _ opposite
    have present := (foldedIntegerSource_ne_zero_iff _ _).1 active
    simp [p₁,p₂,q₁,q₂] at present
  exact ⟨z,hz,fun j hj ↦ read j ((integerPrimaryWords_support_mass word).1 hj)⟩

#print axioms exists_local_primary_palette
#print axioms selected_word_common_primary_point
end CriticalEmbedding.Convergence
end

noncomputable section
namespace CriticalEmbedding.Convergence

open Set Metric Function Endpoint Correction.IntegerCarriers
open scoped BigOperators ComplexConjugate

/-- Harmonics one through four are read at a doubled frequency on a
rescaled offset. The original wavelength is not changed in the source. -/
def registeredHarmonicScale (W : ℝ) (h : ℤ) := Real.sqrt (2*W/(h:ℝ))

theorem registered_harmonic_scale {W b : ℝ} {h : ℤ}
    (lo : 1 ≤ h) (hi : h ≤ 4) (positive : 0 < W)
    (tiny : Real.sqrt W ≤ 1/2) (fit : Real.sqrt W ≤ b) (one : b ≤ 1) :
    let d := registeredHarmonicScale W h
    let B := min 1 (2*b)
    0 < d ∧ d^2 = 2*W/(h:ℝ) ∧ W ≤ 2*d^2 ∧ d^2 ≤ 2*W ∧
    d ≤ B ∧ b ≤ B ∧ B ≤ 1 ∧ B ≤ 2*b ∧ d/B ≤ 2*Real.sqrt W/b ∧
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ W → ∀ k : ℕ, max 1 ((δ / d^2)^k) ≤ (2:ℝ)^k := by
  intro d B
  have left : (1:ℝ) ≤ h := by exact_mod_cast lo
  have right : (h:ℝ) ≤ 4 := by exact_mod_cast hi
  have hp : (0:ℝ) < h := zero_lt_one.trans_le left
  have rp : 0 < Real.sqrt W := Real.sqrt_pos.2 positive
  have bp : 0 < b := rp.trans_le fit
  have dp : 0 < d := Real.sqrt_pos.2 (by positivity)
  have sq : d^2 = 2*W/(h:ℝ) := Real.sq_sqrt (by positivity)
  have upper : d^2 ≤ 2*W := sq.le.trans (div_le_self (by positivity) left)
  have lower : W ≤ 2*d^2 := by
    rw [sq,← mul_div_assoc]
    apply (le_div_iff₀ hp).mpr
    exact (mul_le_mul_of_nonneg_left right positive.le).trans_eq (by ring)
  have bound : d ≤ 2*Real.sqrt W := by
    nlinarith only [upper,Real.sq_sqrt positive.le,rp,positive]
  have back : b ≤ B := le_min one (by linarith only [bp])
  refine ⟨dp,sq,lower,upper,le_min ?_ ?_,back,min_le_left _ _,min_le_right _ _,?_,?_⟩
  · linarith only [bound,tiny]
  · linarith only [bound,fit]
  · exact (div_le_div_of_nonneg_left dp.le bp back).trans (div_le_div_of_nonneg_right bound bp.le)
  · intro δ nn small k
    exact max_le (one_le_pow₀ (by norm_num)) (pow_le_pow_left₀ (div_nonneg nn (sq_nonneg d))
      ((div_le_iff₀ (sq_pos_of_pos dp)).2 (small.trans lower)) k)

/-- The rescaled pure solve sees exactly the same complex carrier,
including at points outside the measured support. -/
theorem registered_harmonic_phase {n : ℕ} {κ : Type*} [DecidableEq κ]
    (l : κ) (h : ℤ) (hp : 0 < h) (φ : κ → E n → ℝ) (wave : κ → ℝ)
    (positive : 0 < wave l) :
    let d := registeredHarmonicScale (wave l) h
    materialIntegerPhase (Finsupp.single l h) φ wave =
      materialIntegerPhase (Finsupp.single l (2 : ℤ)) φ (fun _ => d^2) := by
  intro d
  have pos : (0:ℝ) < h := by exact_mod_cast hp
  have square : d^2 = 2 * wave l / (h:ℝ) := Real.sq_sqrt (by positivity)
  funext y
  have same : (h:ℝ) * φ l y / wave l = 2 * φ l y / d^2 := by
    rw [square]
    field_simp <;> ring
  have old := congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp (Finsupp.single l h) φ wave) y
  have changed := congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp
    (Finsupp.single l (2:ℤ)) φ (fun _ => d^2)) y
  exact old.trans (Eq.trans (by simp [hp.ne',same]) changed.symm)

#print axioms registered_harmonic_scale
#print axioms registered_harmonic_phase
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M «ι» Cut : Type*} [Fintype Cut] [Fintype «ι»] [DecidableEq «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M]
local notation "X" => E n
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Row" => Key →₀ ℤ
local notation "Site" => MixedPhysicalSite Key «ι» n M
local notation "Weight" => MixedPhysicalWeight Key n M

/-- A charged quadratic label fixes the original primary index. -/
private theorem registered_primary_key {L : Site} {U : Weight}
    (cover : MixedPrimaryCover L U)
    (named : ∀ a, U.label a = Finsupp.single (Sum.inl a.val) 1)
    (a : Fin U.weight.count) : cover.primary a = Sum.inl a.val := by
  by_contra ne
  have read : U.label a (Sum.inl a.val) = 1 := by rw [named, Finsupp.single_eq_same]
  rcases cover.label a with pos | neg
  · rw [pos, Finsupp.single_eq_of_ne (Ne.symm ne)] at read
    norm_num at read
  · rw [neg, Finsupp.single_eq_of_ne (Ne.symm ne)] at read
    norm_num at read

/-- The selected pure part of the actual quadratic grid consists of
signed doubles. The positive representative still has nonzero folded source. -/
theorem RegisteredGridSpectrum.quadratic_double_slot
    {L : Site} {U : Weight} (G : RegisteredGridSpectrum L U U U 0 Cut)
    (cover : MixedPrimaryCover L U) (zero : U.weight.mean = 0)
    (named : ∀ a, U.label a = Finsupp.single (Sum.inl a.val) 1)
    (a : Fin G.count)
    (small : (mixedGridLabel G.labels a).support.card ≤ 1)
    (inside : G.body (mixedGridCell G.labels a) ⊆
      (L.chart (G.origin (mixedGridCell G.labels a))).target) :
    let c := mixedGridCell G.labels a
    let m := mixedGridLabel G.labels a
    ∃ slot : Fin U.weight.count,
      let l := (Sum.inl slot.val : Key)
      let s := Finsupp.single l (2 : ℤ)
      l ∈ G.palette c ∧ (m = s ∨ m = -s) ∧
      ∃ z ∈ G.body c, ∃ u v, foldedIntegerSource
        (L.forcing U U U 0 (G.origin c) u v z) s ≠ 0 := by
  intro c m
  have selected : m ∈ selectedReturnWordSet (G.palette c) 2 (G.body c)
      (L.forcing U U U 0 (G.origin c)) := (mixedGridIndex G.labels a).2.property
  rcases registered_selected_quadratic_double L U cover zero
      (G.origin c) (G.palette c) (G.body c) m selected with
    many | ⟨l, hl, orient, active⟩
  · exact False.elim (Nat.not_succ_le_self 1 (many.trans small))
  have letter : l ∈ m.support := by
    apply Finsupp.mem_support_iff.mpr
    rcases orient with pos | neg
    · rw [pos, Finsupp.single_eq_same]
      norm_num
    · rw [neg, Finsupp.neg_apply, Finsupp.single_eq_same]
      norm_num
  obtain ⟨_, _, here⟩ := selected_word_common_primary_point L U U U 0 cover
    (G.origin c) (G.palette c) (G.body c) inside (by simp) (by simp) m selected
  obtain ⟨slot, key, _⟩ := here l letter
  have same : (Sum.inl slot.val : Key) = l :=
    (registered_primary_key cover named slot).symm.trans key
  refine ⟨slot, ?_⟩
  dsimp only
  rw [same]
  exact ⟨hl, orient, active⟩

/-- The doubled clock is exactly the spatial width for a primary wave d². -/
theorem registered_double_clock {d : ℝ} (hd : 0 < d) :
    registeredHarmonicScale (d^2) (2 : ℤ) = d := by
  unfold registeredHarmonicScale
  have eq : 2 * d^2 / ((2 : ℤ) : ℝ) = d^2 := by push_cast; ring
  rw [eq, Real.sqrt_sq hd.le]

private theorem registered_fold_sign (m s : Row) (orient : m = s ∨ m = -s)
    (φ : Key → X → ℝ) (w : Key → ℝ) (z : X) (f : (Row →₀ ℝ) × (Row →₀ ℝ)) :
    (materialIntegerPhase m φ w z * foldedIntegerSource f m).re =
    (materialIntegerPhase s φ w z * foldedIntegerSource f s).re := by
  let θ := materialIntegerAngle φ w z
  have angle (r : Row) : Complex.exp ((θ r : ℂ)*Complex.I) = materialIntegerPhase r φ w z := by
    change _ = ∏ l ∈ r.support, Complex.exp (Complex.I*((φ l z/w l : ℝ):ℂ))^(r l)
    rw [congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp r φ w) z,
      mul_comm Complex.I] <;> rfl
  rw [← angle m, ← angle s, ← integerRealTerm_fold, ← integerRealTerm_fold]
  rcases orient with pos | neg
  · rw [pos]
  · rw [neg, neg_neg, add_comm]

private theorem registered_real_average (a b c : ℂ) (t : ℝ) :
    (a*((t:ℂ)*(b+c)/2)).re = (t*(a*b).re+t*(a*c).re)/2 := by
  have split : a*((t:ℂ)*(b+c)/2) = ((t/2:ℝ):ℂ)*(a*b+a*c) := by push_cast; ring
  rw [split]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,zero_mul,sub_zero]
  ring

variable (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
local notation "live" => site.withMaterialPhases phase wave

private theorem registered_carrier_transition (s : Row) (b d : «ι») (z : X)
    (hit : ((live).chart b).symm z ∈ ((live).chart d).source) :
    materialIntegerPhase s ((live).phase b) ((live).wavelength b) z =
    materialIntegerPhase s ((live).phase d) ((live).wavelength d)
      ((live).chart d (((live).chart b).symm z)) := by
  change (∏ l ∈ s.support, Complex.exp (Complex.I*
    ((phase l ((site.chart b).symm z)/wave l : ℝ):ℂ))^(s l)) =
    ∏ l ∈ s.support, Complex.exp (Complex.I*
    ((phase l ((site.chart d).symm ((site.chart d) ((site.chart b).symm z)))/wave l : ℝ):ℂ))^(s l)
  have back : (site.chart d).symm ((site.chart d) ((site.chart b).symm z)) =
      (site.chart b).symm z := (site.chart d).left_inv hit
  rw [back]

/-- One signed entry in an arbitrary observer, expressed with the chosen
positive representative and the observer's own Fourier table. -/
theorem RegisteredGridSpectrum.oriented_entry
    {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum (live) U V Z i Cut) (a : Fin G.count)
    (s : Row) (orient : mixedGridLabel G.labels a = s ∨ mixedGridLabel G.labels a = -s)
    (b : «ι») (z u v : X) (hz : z ∈ ((live).chart b).target) :
    G.entry a b z u v = G.partition (mixedGridCell G.labels a) (((live).chart b).symm z) *
      (materialIntegerPhase s ((live).phase b) ((live).wavelength b) z *
        foldedIntegerSource ((live).forcing U V Z i b u v z) s).re := by
  let c := mixedGridCell G.labels a
  let m := mixedGridLabel G.labels a
  let x := ((live).chart b).symm z
  let d := G.origin c
  let y := (live).chart d x
  let J := fderiv ℝ ((((live).chart d) : M → X) ∘ (((live).chart b).symm : X → M)) z
  change G.partition c x * (materialIntegerPhase m ((live).phase d) ((live).wavelength d) y *
    foldedIntegerSource ((live).forcing U V Z i d (J u) (J v) y) m).re =
    G.partition c x * _
  by_cases gone : G.partition c x = 0
  · simp only [gone, zero_mul]
  have hit : x ∈ ((live).chart d).source := (G.carries c x gone).1
  have compare : (live).forcing U V Z i b u v z =
      (live).forcing U V Z i d (J u) (J v) y :=
    (live).forcing_chart_transition U V Z i b d z u v hz hit
      (U.materialAgreement_of_pullback site phase wave hz hit)
      (fun _ ↦ V.materialAgreement_of_pullback site phase wave hz hit)
      (fun _ ↦ Z.materialAgreement_of_pullback site phase wave hz hit)
  rw [registered_fold_sign m s orient, compare,
    registered_carrier_transition site phase wave s b d z hit]

private theorem registered_double_supported {L : Site} {U : Weight}
    (cover : MixedPrimaryCover L U)
    (named : ∀ a, U.label a = Finsupp.single (Sum.inl a.val) 1)
    (slot : Fin U.weight.count)
    (b : «ι») (z u v : X) (hz : z ∈ (L.chart b).target)
    (active : foldedIntegerSource (L.forcing U U U 0 b u v z)
      (Finsupp.single (Sum.inl slot.val) 2) ≠ 0) :
    (L.chart b).symm z ∈ (L.chart (cover.source slot)).symm '' cover.body slot := by
  classical
  let key := (Sum.inl slot.val : Key)
  let s := Finsupp.single key (2 : ℤ)
  obtain ⟨O, op, valid, mem, read⟩ := exists_local_primary_palette L U cover b z hz
  have spec := physicalGrid_source_spectrum L U U U 0 cover (fun _ : Unit ↦ b)
    (fun _ ↦ O) (fun _ ↦ op) (fun _ ↦ valid) (by simp) (by simp) () z mem u v
  let pal := fourierCellPrimaryPalette L U cover b O
  have word : s ∈ integerPrimaryWords pal 2 := by
    by_contra absent
    have opposite : -s ∉ integerPrimaryWords pal 2 := fun yes ↦
      absent (by simpa using integerPrimaryWords_neg yes)
    obtain ⟨p₁, q₁⟩ := spec s absent
    obtain ⟨p₂, q₂⟩ := spec (-s) opposite
    change foldedIntegerSource (L.forcing U U U 0 b u v z) s ≠ 0 at active
    have present := (foldedIntegerSource_ne_zero_iff _ _).1 active
    simp [p₁, p₂, q₁, q₂] at present
  have member : key ∈ s.support := Finsupp.mem_support_iff.mpr (by simp [s])
  obtain ⟨a, ha, body⟩ := read key ((integerPrimaryWords_support_mass word).1 member)
  have eq : (Sum.inl a.val : Key) = Sum.inl slot.val :=
    (registered_primary_key cover named a).symm.trans ha
  have same : a = slot := Fin.ext (Sum.inl.inj eq)
  subst a
  exact body

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

/-- A pure receiver may work in its primary chart, even if the grid cell
was selected in another chart. Its local source mask only has to match
the cell partition on the actual primary body. No mixed word is assumed. -/
theorem RegisteredGridSpectrum.quadratic_double_principal
    {U : Weight} (G : RegisteredGridSpectrum (live) U U U 0 Cut)
    (cover : MixedPrimaryCover (live) U)
    (named : ∀ a, U.label a = Finsupp.single (Sum.inl a.val) 1)
    (a : Fin G.count) (slot : Fin U.weight.count)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (Ω : Set X) (source : X → ℝ) :
    let c := mixedGridCell G.labels a
    let m := mixedGridLabel G.labels a
    let s := Finsupp.single (Sum.inl slot.val : Key) (2 : ℤ)
    let d := cover.source slot
    let e := (live).chart d
    let k := U.carriers ((live).phase d) ((live).wavelength d)
    let rows := quarticFoldedSourceRows j k k k e e s 0 source
    let carrier := materialIntegerPhase s ((live).phase d) ((live).wavelength d)
    (m = s ∨ m = -s) →
    cover.body slot ⊆ e.target ∩ Ω →
    (∀ y ∈ cover.body slot, source y = G.partition c (e.symm y)) →
    ∀ b z, z ∈ ((live).chart b).target → ∀ u v,
      (observedIntegerCarrier e ((live).chart b) Ω carrier z *
        observedIntegerPrincipal e ((live).chart b) Ω
          (integerReturnPrincipal j rows) u v z).re =
      (G.entry a b z u v + G.entry a b z v u)/2 := by
  classical
  intro c m s d e k rows carrier orient inside mask b z hz u v
  let ob := (live).chart b
  let x := ob.symm z
  let y := e x
  let J := fderiv ℝ ((e : M → X) ∘ (ob.symm : X → M)) z
  let p := materialIntegerPhase s ((live).phase b) ((live).wavelength b) z
  let f := fun u v ↦ foldedIntegerSource ((live).forcing U U U 0 b u v z) s
  have entry (u v : X) : G.entry a b z u v = G.partition c x * (p * f u v).re :=
    RegisteredGridSpectrum.oriented_entry site phase wave G a s orient b z u v hz
  have support (u v : X) (nz : f u v ≠ 0) :
      x ∈ e.source ∧ y ∈ Ω ∧ y ∈ cover.body slot := by
    obtain ⟨t, ht, eq⟩ := registered_double_supported cover named slot b z u v hz nz
    have here : t ∈ e.target ∧ t ∈ Ω := inside ht
    have back : e.symm t = x := eq
    have same : y = t := (congrArg e back.symm).trans (e.right_inv here.1)
    rw [same, ← back]
    exact ⟨e.map_target here.1, here.2, ht⟩
  rw [entry u v, entry v u]
  by_cases h : z ∈ integerModeSolveOverlap e ((live).chart b) Ω
  · have hit : x ∈ e.source := h.1.2
    have target : y ∈ e.target := e.map_source hit
    have idNear : ((e : M → X) ∘ (e.symm : X → M)) =ᶠ[𝓝 y] id :=
      (show EqOn ((e : M → X) ∘ (e.symm : X → M)) id e.target from
        fun t ht ↦ e.right_inv ht).eventuallyEq_of_mem (e.open_target.mem_nhds target)
    have idJ (t : X) : fderiv ℝ ((e : M → X) ∘ (e.symm : X → M)) y t = t := by
      rw [idNear.fderiv_eq, fderiv_id] <;> rfl
    have compare (u v : X) : (live).forcing U U U 0 b u v z =
        (live).forcing U U U 0 d (J u) (J v) y :=
      (live).forcing_chart_transition U U U 0 b d z u v hz hit
        (U.materialAgreement_of_pullback site phase wave hz hit)
        (fun _ ↦ U.materialAgreement_of_pullback site phase wave hz hit)
        (fun _ ↦ U.materialAgreement_of_pullback site phase wave hz hit)
    have principal : integerReturnPrincipal j rows (J u) (J v) y =
        (source y : ℂ) * (f u v + f v u) / 2 := by
      dsimp only [f]
      rw [compare u v, compare v u]
      have read := quarticFoldedSourceRows_principal j k k k e e s 0 source y (J u) (J v)
      change integerReturnPrincipal j rows (J u) (J v) y = _ at read
      simpa only [MixedPhysicalSite.forcing, idJ, Function.comp_apply, e.right_inv target, k] using read
    have back : e.symm y = x := e.left_inv hit
    have price (u v : X) : source y * (p*f u v).re = G.partition c x * (p*f u v).re := by
      by_cases off : f u v = 0
      · simp [off]
      · rw [mask y (support u v off).2.2, back]
    have eq : p = carrier y := registered_carrier_transition site phase wave s b d z hit
    simp only [observedIntegerCarrier, observedIntegerPrincipal, if_pos h]
    change (carrier y * integerReturnPrincipal j rows (J u) (J v) y).re = _
    rw [← eq, principal, registered_real_average, price u v, price v u]
  · have vanished (u v : X) : f u v = 0 := by
      by_contra active
      obtain ⟨here, there, _⟩ := support u v active
      exact h ⟨⟨hz, here⟩, there⟩
    simp [observedIntegerCarrier, observedIntegerPrincipal, h, vanished]

/-- The owner phase agrees with its sampled affine covector in a
neighbourhood of each point of the buffered primary body. -/
theorem FixedGaussianMaterial.registered_double_affine
    {L : Site} (mat : FixedGaussianMaterial L) {y : X} (hy : y ∈ mat.body) :
    mat.extension.phase ∘ (mat.chart.symm : X → M) =ᶠ[𝓝 y]
      fun z ↦ mat.frequency (z - mat.center) := by
  have target : y ∈ mat.chart.target := mat.target hy
  have back : mat.chart (mat.chart.symm y) ∈ mat.body := by
    rw [mat.chart.right_inv target]
    exact hy
  have germ := (mat.extension.observed_germ mat.chart target (mat.chart.map_target target) back).symm
  change mat.extension.phase ∘ (mat.chart.symm : X → M) =ᶠ[𝓝 y]
    fun z ↦ mat.frequency (mat.chart (mat.chart.symm z) - mat.center) at germ
  apply germ.trans
  filter_upwards [mat.chart.open_target.mem_nhds target] with z hz
  rw [mat.chart.right_inv hz]

/-- Localize the cell weight and then put a second smooth plateau
around the localized source. No bound on derivatives is claimed here. -/
theorem registered_double_masks {K O : Set X} (compact : IsCompact K)
    (opened : IsOpen O) (inside : K ⊆ O) (mask : X → ℝ)
    (smooth : ContDiffOn ℝ ∞ mask O) :
    ∃ source χ : X → ℝ, ContDiff ℝ ∞ source ∧ HasCompactSupport source ∧
      tsupport source ⊆ O ∧ EqOn source mask K ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      ∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ ↦ 1 := by
  obtain ⟨gate, W, reg, cc, supp, _, _, sub, one⟩ :=
    Smoothing.exists_buffer_cutoff compact opened inside
  let source := fun z ↦ gate z * mask z
  have small : tsupport source ⊆ tsupport gate := by
    apply closure_mono
    intro z active
    change gate z ≠ 0
    intro zero
    exact active (by simp [source, zero])
  have inO := small.trans supp
  have good : ContDiff ℝ ∞ source := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport source
    · exact reg.contDiffAt.mul (smooth.contDiffAt (opened.mem_nhds (inO hz)))
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)
  have fin : IsCompact (tsupport source) :=
    (show IsCompact (tsupport gate) from cc).of_isClosed_subset (isClosed_tsupport _) small
  obtain ⟨χ, V, regχ, ccχ, body, _, op, subχ, flat⟩ :=
    Smoothing.exists_buffer_cutoff fin opened inO
  refine ⟨source, χ, good, fin, inO, ?_, regχ, ccχ, body, ?_⟩
  · intro z hz
    change gate z * mask z = mask z
    rw [show gate z = 1 from one (sub hz), one_mul]
  · exact fun _ hz ↦ flat.eventuallyEq_of_mem (op.mem_nhds (subχ hz))

#print axioms FixedGaussianMaterial.registered_double_affine
#print axioms registered_double_masks

#print axioms RegisteredGridSpectrum.quadratic_double_slot
#print axioms registered_double_clock
#print axioms RegisteredGridSpectrum.oriented_entry
#print axioms RegisteredGridSpectrum.quadratic_double_principal
end CriticalEmbedding.Convergence
end

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Manifold IsManifold Bundle CriticalEmbedding.Convergence
open scoped BigOperators ContDiff Topology
theorem registered_scalar_remainders {n k : ℕ} {δ left right fee : ℝ}
    {z : CriticalEmbedding.E n} {O : Set (CriticalEmbedding.E n)}
    {f g t : CriticalEmbedding.E n → ℝ}
    (hδ : 0 ≤ δ) (op : IsOpen O) (here : z ∈ O) (same : EqOn t (f+g) O)
    (price : left+right ≤ fee) (first : Nonempty (QuarticComponentJet f z k δ left))
    (second : Nonempty (QuarticComponentJet g z k δ right)) :
    Nonempty (QuarticComponentJet t z k δ fee) := by
  obtain ⟨a⟩ := first
  obtain ⟨b⟩ := second
  let W := O ∩ (a.window ∩ b.window)
  have opened : IsOpen W := op.inter (a.isOpen.inter b.isOpen)
  have mem : z ∈ W := ⟨here,a.mem,b.mem⟩
  have eq : EqOn t (f+g) W := same.mono inter_subset_left
  have fa := a.reg.mono (show W ⊆ a.window from fun _ h ↦ h.2.1)
  have fb := b.reg.mono (show W ⊆ b.window from fun _ h ↦ h.2.2)
  refine ⟨⟨W,opened,mem,(fa.add fb).congr_of_mem (fun _ hy ↦ eq hy) mem,?_⟩⟩
  rw [eq.iteratedFDerivWithin (𝕜:=ℝ) k mem,iteratedFDerivWithin_add_apply fa fb opened.uniqueDiffOn mem]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hδ k))
  rw [mul_add]
  exact (add_le_add (a.restrict_bound opened mem) (b.restrict_bound opened mem)).trans price
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
namespace CriticalEmbedding.Convergence
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open scoped BigOperators ContDiff Topology

variable {κ idx M : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ idx n M

/-- The self term uses the second weight as input to the quadratic
forcing. Its copy of the demand must be removed exactly once. -/
theorem fourth_ofWeights_lower (L : Site) (U V Z : Weight) (Y₄ : QuarticWeight n M) :
    let W : Fin 4 → QuarticWeight n M := ![U.weight,V.weight,Z.weight,Y₄]
    (QuarticPacketFamily.ofWeights W).forcing L.demand 3 =
      quarticThirdForcing U.weight Z.weight +
        (quarticSecondForcing L.demand V.weight - L.demand.val) := by
  intro W
  change -(metricCrossTerm (I:=IM) U.weight.field Z.weight.field +
    inducedMetric (I:=IM) V.weight.field) =
      -metricCrossTerm (I:=IM) U.weight.field Z.weight.field +
        (L.demand.val - inducedMetric (I:=IM) V.weight.field - L.demand.val)
  abel

variable [DecidableEq κ]
def MixedPhysicalWeight.observedGram (A B : Weight) (φ : κ → X → ℝ) (wave : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (z u v : X) : ℝ :=
  formalTrigMean (physicalGramCoefficients (A.carriers φ wave) (B.carriers φ wave) e z u v)


/-- The two ordered cross terms are kept separately. This identity
holds before symmetrizing a stress test or choosing an inverse. -/
theorem fourth_formal_lower (L : Site) (U V Z : Weight) (b : idx) (z u v : X) :
    (mixedChartLift L U V Z 2).formalMean b (L.chart b) u v z =
      (mixedChartLift L U Z Z 1).formalMean b (L.chart b) u v z +
        ((mixedChartLift L V V V 0).formalMean b (L.chart b) u v z -
          quarticPacketComponent (L.chart b) u v L.demand.val z) := by
  let g := fun A B : Weight ↦ A.observedGram B (L.phase b) (L.wavelength b) (L.chart b) z u v
  let d := quarticPacketComponent (L.chart b) u v L.demand.val z
  change -(g U Z + g Z U + g V V) = -(g U Z + g Z U) + (d - g V V - d)
  ring

namespace RegisteredGridSpectrum

variable {Cut : Type*} [Fintype Cut] {U V Z : MixedPhysicalWeight κ n M}
  (site : MixedPhysicalSite κ idx n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
local notation "live" => site.withMaterialPhases phase wave
variable (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z 2 Cut)

/-- Remove all the selected principal terms in the observing chart.
The two surviving blocks use the installed fields and the same phases. -/
theorem fourth_selected_zero (data : QuarticComponentData n idx G.count)
    (read : ∀ a, G.reads data a) (Y₄ : QuarticWeight n M) (b : idx) (z u v : X)
    (hz : z ∈ (site.chart b).target) :
    let W : Fin 4 → QuarticWeight n M := ![U.weight,V.weight,Z.weight,Y₄]
    quarticPacketComponent (site.chart b) u v ((QuarticPacketFamily.ofWeights W).forcing site.demand 3) z -
        (∑ a, (data.carrier b a z * data.principal b a u v z).re) =
      (mixedChartLift live U Z Z 1).formalMean b (site.chart b) u v z +
        ((mixedChartLift live V V V 0).formalMean b (site.chart b) u v z -
          quarticPacketComponent (site.chart b) u v site.demand.val z) := by
  intro W
  let Q := mixedChartSelection (live).demand U V Z (live).phase (live).wavelength 2
  have actual : quarticPacketComponent (site.chart b) u v
      ((QuarticPacketFamily.ofWeights W).forcing site.demand 3) z =
      Q.observed b (site.chart b) z u v :=
    Q.observed_eq b (site.chart b) z u v
  rw [actual]
  exact (principal_sum site phase wave G data read b z u v hz).trans
    (fourth_formal_lower live U V Z b z u v)

/-- Test the cross and self means independently, each on its own
neighborhood. The two placed fields are added before the packet is read.
No jet of the full fourth forcing is an input. -/
theorem fourth_meanReady_of_zero_blocks {m : ℕ} (data : QuarticComponentData n idx G.count)
    (read : ∀ a, G.reads data a) (Y₄ : QuarticWeight n M) (P : Fin 2 → QuarticMeanField n M)
    (value : ∀ b z, z ∈ site.obs b →
      meanObservationPrice ((finiteNormalMean Finset.univ P).field ∘ ((site.chart b).symm : X → M))
        z m site.δ ≤ data.meanValue b z)
    (blocks : ∀ b z, z ∈ site.obs b → ∀ k ≤ m, ∀ u v : X, ∃ cross self : ℝ,
      cross + self ≤ data.meanError b z k * (‖u‖*‖v‖) ∧
      Nonempty (QuarticComponentJet (fun y ↦
        (mixedChartLift live U Z Z 1).formalMean b (site.chart b) u v y -
          quarticPacketComponent (site.chart b) u v
            (linearStrain (I:=IM) site.σ site.reference (P 0).field) y) z k site.δ cross) ∧
      Nonempty (QuarticComponentJet (fun y ↦
        (mixedChartLift live V V V 0).formalMean b (site.chart b) u v y -
          quarticPacketComponent (site.chart b) u v site.demand.val y -
          quarticPacketComponent (site.chart b) u v
            (linearStrain (I:=IM) site.σ site.reference (P 1).field) y) z k site.δ self)) :
    let W : Fin 4 → QuarticWeight n M := ![U.weight,V.weight,Z.weight,Y₄]
    data.MeanReady site.chart site.obs ((QuarticPacketFamily.ofWeights W).forcing site.demand 3)
      site.reference site.σ site.δ m (finiteNormalMean Finset.univ P) := by
  intro W b z hz
  let e := site.chart b
  have target : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz
  have hδ : 0 ≤ site.δ := Real.rpow_nonneg site.positive.le _
  have native := nativePacketBound_meanObservation (finiteNormalMean Finset.univ P) e z target m site.δ hδ
  refine ⟨⟨native.1.trans (value b z hz),fun i hi ↦ (native.2 i hi).trans (value b z hz)⟩,?_⟩
  intro k hk u v
  obtain ⟨cross,self,paid,left,right⟩ := blocks b z hz k hk u v
  refine CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.registered_scalar_remainders
    hδ e.open_target target ?_ paid left right
  intro y hy
  have strain : quarticPacketComponent e u v
      (linearStrain (I:=IM) site.σ site.reference (finiteNormalMean Finset.univ P).field) y =
      ∑ i, quarticPacketComponent e u v (linearStrain (I:=IM) site.σ site.reference (P i).field) y :=
    (finite_normal_mean_strain Finset.univ P site.reference site.σ).2 (e.symm y)
      (inverseChartTangent e y u) (inverseChartTangent e y v)
  rw [Fin.sum_univ_two] at strain
  have eq : quarticPacketComponent e u v ((QuarticPacketFamily.ofWeights W).forcing site.demand 3) y -
      (∑ a, (data.carrier b a y * data.principal b a u v y).re) =
      (mixedChartLift live U Z Z 1).formalMean b e u v y +
        ((mixedChartLift live V V V 0).formalMean b e u v y - quarticPacketComponent e u v site.demand.val y) :=
    fourth_selected_zero site phase wave G data read Y₄ b y u v hy
  change quarticPacketComponent e u v ((QuarticPacketFamily.ofWeights W).forcing site.demand 3) y -
      quarticPacketComponent e u v (linearStrain (I:=IM) site.σ site.reference (finiteNormalMean Finset.univ P).field) y -
      (∑ a, (data.carrier b a y * data.principal b a u v y).re) =
    ((mixedChartLift live U Z Z 1).formalMean b e u v y -
      quarticPacketComponent e u v (linearStrain (I:=IM) site.σ site.reference (P 0).field) y) +
    ((mixedChartLift live V V V 0).formalMean b e u v y - quarticPacketComponent e u v site.demand.val y -
      quarticPacketComponent e u v (linearStrain (I:=IM) site.σ site.reference (P 1).field) y)
  rw [strain]
  linarith only [eq]

#print axioms fourth_selected_zero
#print axioms fourth_meanReady_of_zero_blocks
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

private theorem registered_primary_count_price {a β : ℝ} (ha : 0 < a) (bp : 0 ≤ β)
    (tags : ℕ) :
    let rate := primaryGridCountRate n tags 2 2
    (tags:ℝ)*(9*a^(-(β+β)))^n =
      (rate.coefficient:ℝ)*a^(-((rate.loss*⟨β,bp⟩:ℝ≥0):ℝ)) := by
  intro rate
  have price : (rate.coefficient:ℝ) = (tags:ℝ)*9^n := by norm_num [rate,primaryGridCountRate]
  have loss : ((rate.loss*⟨β,bp⟩:ℝ≥0):ℝ) = (n:ℝ)*2*β := by
    have scale (b : ℝ≥0) : (((n:ℝ≥0)*2*b : ℝ≥0):ℝ) = (n:ℝ)*2*(b:ℝ) := by
      simp only [NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_ofNat]
    exact scale ⟨β,bp⟩
  rw [price,loss,mul_pow,← Real.rpow_mul_natCast ha.le,show -(β+β)*(n:ℝ) = -((n:ℝ)*2*β) by ring]
  ring

private theorem registered_primary_shift {t R : ℝ} {m : ℤ}
    (close : |t-(m:ℝ)| ≤ R) : m-⌊t⌋ ∈ primaryGridIntegerWindow ⌊R⌋₊ := by
  obtain ⟨lo,hi⟩ := abs_le.mp close
  have lower : -(⌊R⌋₊:ℝ)-2 < (m:ℝ) - (⌊t⌋:ℝ) := by
    linarith only [hi,Int.floor_le t,Nat.lt_floor_add_one R]
  have upper : (m:ℝ) - (⌊t⌋:ℝ) < (⌊R⌋₊:ℝ)+2 := by
    linarith only [lo,Int.lt_floor_add_one t,Nat.lt_floor_add_one R]
  have low : -(⌊R⌋₊:ℤ)-2 < m-⌊t⌋ := by exact_mod_cast lower
  have high : m-⌊t⌋ < (⌊R⌋₊:ℤ)+2 := by exact_mod_cast upper
  apply Finset.mem_Icc.mpr
  omega

private theorem registered_primary_box {A J : Type*} [Fintype J]
    (I : Finset A) (tag : A → J) (index : A → Fin n → ℤ)
    (unique : Injective (fun a ↦ (tag a, index a)))
    (coordinate : J → Fin n → ℝ) {R : ℝ} (hr : 0 ≤ R)
    («near» : ∀ a ∈ I, ∀ j, |coordinate (tag a) j - (index a j : ℝ)| ≤ R) :
    (I.card : ℝ) ≤ Fintype.card J * (2 * R + 3) ^ n := by
  classical
  let shift (a : A) : J × (Fin n → ℤ) :=
    (tag a, fun j ↦ index a j - ⌊coordinate (tag a) j⌋)
  have injective : Injective shift := by
    intro a b equal
    have tagEq : tag a = tag b := congrArg Prod.fst equal
    apply unique
    apply Prod.ext tagEq
    funext j
    have h := congrArg (fun p : J × (Fin n → ℤ) ↦ p.2 j) equal
    change index a j - ⌊coordinate (tag a) j⌋ =
      index b j - ⌊coordinate (tag b) j⌋ at h
    rw [tagEq] at h
    change index a j = index b j
    omega
  have contains : I.image shift ⊆ Finset.univ ×ˢ primaryGridIntegerBox n ⌊R⌋₊ := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr ?_⟩
    intro j
    exact registered_primary_shift («near» b hb j)
  have count : I.card ≤ Fintype.card J * (2 * ⌊R⌋₊ + 3) ^ n := by
    rw [← primaryGridIntegerBox_card,← Finset.card_univ,← Finset.card_product,
      ← Finset.card_image_of_injective I injective]
    exact Finset.card_le_card contains
  have cast : (I.card:ℝ) ≤ Fintype.card J * (2*(⌊R⌋₊:ℝ)+3)^n := by exact_mod_cast count
  exact cast.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith only [Nat.floor_le hr]) n) (Nat.cast_nonneg _))

private theorem registered_site_count {A Room : Type*} [Fintype Room]
    (S : Finset A) (kept : Finset Room) (room : A → Room) (sheet angle : A → ℕ)
    (index : A → Fin n → ℤ)
    (unique : Injective (fun a => (room a, sheet a, angle a, index a)))
    (rooms sheets angles : ℕ) (size : kept.card ≤ rooms)
    (active : ∀ a ∈ S, room a ∈ kept)
    (hs : ∀ a ∈ S, sheet a < sheets) (ha : ∀ a ∈ S, angle a < angles)
    (coord : Room → Fin n → ℝ) {radius : ℝ} (hr : 0 ≤ radius)
    («near» : ∀ a ∈ S, ∀ k, |coord (room a) k - (index a k : ℝ)| ≤ radius) :
    (S.card : ℝ) ≤ ((rooms * sheets * angles : ℕ) : ℝ) * (2 * radius + 3)^n := by
  classical
  let tag (a : ↥S) : ↥kept × Fin sheets × Fin angles :=
    (⟨room a.val, active a.val a.property⟩, ⟨sheet a.val, hs a.val a.property⟩,
      ⟨angle a.val, ha a.val a.property⟩)
  have inj : Injective (fun a : ↥S => (tag a, index a.val)) := by
    intro a b e
    apply Subtype.ext
    apply unique
    exact Prod.ext (congrArg (fun p => p.1.1.val) e)
      (Prod.ext (congrArg (fun p => p.1.2.1.val) e)
        (Prod.ext (congrArg (fun p => p.1.2.2.val) e)
          (congrArg (fun p : (↥kept × Fin sheets × Fin angles) × (Fin n → ℤ) ↦ p.2) e)))
  let J := ↥kept × Fin sheets × Fin angles
  have counted := registered_primary_box (Finset.univ : Finset ↥S)
    tag (fun a => index a.val) inj (fun a : J => coord a.1.val) hr
    (fun a _ k => «near» a.val a.property k)
  have cap : Fintype.card J ≤ rooms * sheets * angles := by
    simpa [J, Nat.mul_assoc] using Nat.mul_le_mul_right angles (Nat.mul_le_mul_right sheets size)
  rw [Finset.card_univ, Fintype.card_coe] at counted
  exact counted.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (by positivity))

/-- A one-mesh expansion fits the original coefficient 9^n. Keep only
the contributing room, sheet and angular tags. -/
theorem MixedPrimaryCover.occupied_price_on_tagged_region
    {L : Site} {U : Weight} (cover : MixedPrimaryCover L U) {J : Type*} [Fintype J]
    (B : Set M) (tag : Fin U.weight.count → J) (origin center : J → X)
    (mesh : J → {s : ℝ // 0 < s}) (index : Fin U.weight.count → Fin n → ℤ)
    (sheet angle : Fin U.weight.count → ℕ)
    (unique : Injective (fun a ↦ (tag a,sheet a,angle a,index a)))
    (kept : Finset J) (rooms sheets angles : ℕ) (size : kept.card ≤ rooms)
    (active : ∀ a, ∀ y ∈ cover.body a, (L.chart (cover.source a)).symm y ∈ B → tag a ∈ kept)
    (hs : ∀ a, sheet a < sheets) (ha : ∀ a, angle a < angles)
    (β : ℝ) (hβ : 0 ≤ β)
    (halo : ∀ a, ∀ y ∈ cover.body a, ∀ j,
      |(y - nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)) j| ≤
        (mesh (tag a) : ℝ) * (2*L.amplitude^(-(β+β))))
    (spread : ∀ a, ∀ y ∈ cover.body a, (L.chart (cover.source a)).symm y ∈ B →
      ∀ j, |(center (tag a) - y) j| ≤ (mesh (tag a) : ℝ) * 1) :
    let rate := primaryGridCountRate n (rooms*sheets*angles) 2 2
    ((U.occupiedModes B).card:ℝ) ≤
      (rate.coefficient:ℝ)*L.amplitude^(-((rate.loss*⟨β,hβ⟩:ℝ≥0):ℝ)) := by
  intro rate
  let T := L.amplitude^(-(β+β))
  have ht : 1 ≤ T := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge L.positive L.small
      (show -(β+β) ≤ (0:ℝ) by linarith)
  let coord (j : J) : Fin n → ℝ := ((mesh j:ℝ)⁻¹ • (center j - origin j))
  have keeps (a) (ha₀ : a ∈ U.occupiedModes B) : tag a ∈ kept := by
    obtain ⟨_,x,hx,used⟩ := Finset.mem_filter.mp ha₀
    have incl : x ∈ (L.chart (cover.source a)).symm '' cover.body a :=
      used.elim (fun h ↦ cover.realBody a h) (fun h ↦ cover.imagBody a h)
    obtain ⟨y,hy,rfl⟩ := incl
    exact active a y hy hx
  have close (a) (ha₀ : a ∈ U.occupiedModes B) :
      ∀ j, |coord (tag a) j - (index a j:ℝ)| ≤ 2*T+1 := by
    obtain ⟨_,x,hx,used⟩ := Finset.mem_filter.mp ha₀
    have bodyHit : x ∈ (L.chart (cover.source a)).symm '' cover.body a :=
      used.elim (fun h ↦ cover.realBody a h) (fun h ↦ cover.imagBody a h)
    obtain ⟨y,hy,rfl⟩ := bodyHit
    apply primaryGrid_coordinate_bound (origin (tag a)) (center (tag a)) (mesh (tag a)) (index a)
    intro j
    let site := nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)
    have split : center (tag a) - site = (y - site) + (center (tag a) - y) := by abel
    change |(center (tag a) - site) j| ≤ _
    rw [split,PiLp.add_apply,mul_add]
    exact (abs_add_le _ _).trans (add_le_add (halo a y hy j) (spread a y hy hx j))
  have paid := registered_site_count (U.occupiedModes B) kept tag sheet angle index unique
    rooms sheets angles size keeps (fun a _ ↦ hs a) (fun a _ ↦ ha a)
    coord (radius:=2*T+1) (by linarith only [ht]) close
  calc
    _ ≤ ((rooms*sheets*angles:ℕ):ℝ)*(2*(2*T+1)+3)^n := paid
    _ ≤ ((rooms*sheets*angles:ℕ):ℝ)*(9*T)^n := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [ht])
        (by linarith only [ht] : 2*(2*T+1)+3 ≤ 9*T) n) (Nat.cast_nonneg _)
    _ = _ := registered_primary_count_price (n:=n) L.positive hβ (rooms*sheets*angles)

#print axioms MixedPrimaryCover.occupied_price_on_tagged_region
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000

/-- Pay actual cell multiplicity on the native partition. The packet
prices use the same support for position and all comparison orders. -/
theorem RegisteredGridSpectrum.quarticModeBill_of_native_rooms
    {P : Type*} [Fintype P] [DecidableEq P]
    (base : P → OpenPartialHomeomorph M (E n)) (window : P → Set M) (origin : P → E n)
    (spacing : {a : ℝ // 0 < a}) (I : Finset (P × (Fin n → ℤ)))
    {L : MixedPhysicalSite κ idx n M} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i ↥I) (m : ℕ)
    (sub : G.partition.IsSubordinate (fun a ↦ nativeGridWindow (base a.val.1) (window a.val.1)
      (origin a.val.1) spacing a.val.2))
    (data : QuarticComponentData n idx G.count)
    (keep : Fin G.count → Prop) [DecidablePred keep]
    (prices : ∀ b z, z ∈ L.obs b →
      ∃ (K : ℕ) (p q : ℝ),
        (∀ c, (L.chart b).symm z ∈ tsupport (G.partition c) → (G.palette c).card ≤ K) ∧
        (∀ a, keep a → (L.chart b).symm z ∉ tsupport (G.partition (mixedGridCell G.labels a)) →
          data.packetValue b z a = 0 ∧ ∀ k ≤ m, data.packetError b z k a = 0) ∧
        (∀ a, keep a → (L.chart b).symm z ∈ tsupport (G.partition (mixedGridCell G.labels a)) →
          (Real.sqrt L.amplitude)^(i.succ.val+1)*data.packetValue b z a ≤ p ∧
          ∀ k ≤ m, (Real.sqrt L.amplitude)^(i.succ.val+1)*data.packetError b z k a ≤ q) ∧
        ((Fintype.card P*2^n*(1+2*K)^(i.val+2) : ℕ):ℝ)*p ≤
          L.amplitude^(((i.succ.val:ℝ)+1)/2-1/40)*L.δ^(-3*(i.succ.val:ℝ)/2) ∧
        ((Fintype.card P*2^n*(1+2*K)^(i.val+2) : ℕ):ℝ)*q ≤ L.amplitude^(2+1/8:ℝ)) :
    quarticModeBill L i.succ m data keep := by
  apply G.quarticModeBill_of_room_prices m data keep
  intro b z hz
  obtain ⟨K,p,q,palette,off,cap,move,last⟩ := prices b z hz
  let x := (L.chart b).symm z
  refine ⟨G.partition.fintsupport x,Fintype.card P * 2^n,K,p,q,
    nativeGrid_partition_overlap base window origin spacing I G.partition sub x,
    fun c hc ↦ palette c ((G.partition.mem_fintsupport_iff _ _).mp hc),?_,?_,move,last⟩
  · exact fun a ha absent ↦ off a ha (fun hit ↦ absent ((G.partition.mem_fintsupport_iff _ _).mpr hit))
  · exact fun a ha hit ↦ cap a ha ((G.partition.mem_fintsupport_iff _ _).mp hit)

#print axioms RegisteredGridSpectrum.quarticModeBill_of_native_rooms
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  {L : MixedPhysicalSite κ idx n M} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)

/-- Keep every field, frequency and mean. Only zero out the two bills
where the observation is outside the actual closed placement window. -/
def RegisteredGridSpectrum.windowPrices (G : RegisteredGridSpectrum L U V Z i Cut)
    (data : QuarticComponentData n idx G.count) (W : Cut → Set M) :
    QuarticComponentData n idx G.count :=
  {data with
    packetValue := fun b z a ↦
      if (L.chart b).symm z ∈ W (mixedGridCell G.labels a) then data.packetValue b z a else 0
    packetError := fun b z k a ↦
      if (L.chart b).symm z ∈ W (mixedGridCell G.labels a) then data.packetError b z k a else 0}

theorem RegisteredGridSpectrum.reads_windowPrices (G : RegisteredGridSpectrum L U V Z i Cut)
    (data : QuarticComponentData n idx G.count) (W : Cut → Set M) (a : Fin G.count) :
    G.reads (G.windowPrices data W) a ↔ G.reads data a := Iff.rfl

private theorem registered_zero_on_window {f : X → ℝ} {z : X} {k : ℕ} {δ : ℝ}
    (O : Set X) (op : IsOpen O) (here : z ∈ O) (eq : EqOn f 0 O) :
    Nonempty (QuarticComponentJet f z k δ 0) := by
  have reg : ContDiffWithinAt ℝ k (0 : X → ℝ) O z := contDiffWithinAt_const
  refine ⟨⟨O,op,here,reg.congr_of_mem (fun _ h ↦ eq h) here,?_⟩⟩
  rw [eq.iteratedFDerivWithin (𝕜:=ℝ) k here,iteratedFDerivWithin_zero]
  simp

/-- Vanishing of the real velocity and the partition suffices outside
the chosen window. No extra vanishing assumption on the imaginary
part of the principal is needed. -/
theorem RegisteredGridSpectrum.modeReady_windowPrices (G : RegisteredGridSpectrum L U V Z i Cut)
    (data : QuarticComponentData n idx G.count) (W : Cut → Set M)
    (a : Fin G.count) (P : QuarticModeField n M) (m : ℕ)
    (closed : IsClosed (W (mixedGridCell G.labels a)))
    (cell : tsupport (G.partition (mixedGridCell G.labels a)) ⊆ W (mixedGridCell G.labels a))
    (placed : tsupport P.realField ⊆ W (mixedGridCell G.labels a))
    (hw : data.wavelength a ≠ 0)
    (carrier : ∀ b y, y ∈ (L.chart b).target → data.carrier b a y ≠ 0)
    (read : G.reads data a)
    (active : ∀ b z, z ∈ L.obs b → (L.chart b).symm z ∈ W (mixedGridCell G.labels a) →
      NativePacketBound (L.chart b) z (m+2) L.δ P.realField (data.packetValue b z a) ∧
      ∀ k ≤ m, ∀ u v, Nonempty (QuarticModeGerm P L.reference (L.chart b) u v z k L.σ L.δ
        (data.wavelength a) (data.packetError b z k a * (‖u‖*‖v‖))
        (data.carrier b a) (data.principal b a u v))) :
    (G.windowPrices data W).ModeReady L.chart L.obs L.reference L.σ L.δ m a P := by
  intro b z hz
  by_cases h : (L.chart b).symm z ∈ W (mixedGridCell G.labels a)
  · simpa only [RegisteredGridSpectrum.windowPrices,if_pos h] using active b z hz h
  simp only [RegisteredGridSpectrum.windowPrices,if_neg h,zero_mul]
  let e := L.chart b
  have target : z ∈ e.target := nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _ hz
  refine ⟨nativePacketBound_off_support P.realField e z target (fun hx ↦ h (placed hx)) _ _,?_⟩
  intro k hk u v
  have slope : L.σ ≠ 0 := mul_ne_zero L.scale.property.ne' L.slope_ne
  refine QuarticModeGerm.of_registered_real_error P L.reference e u v z k L.σ L.δ
    (data.wavelength a) 0 (data.carrier b a) (data.principal b a u v)
    slope hw target (carrier b) ?_
  let O := e.target ∩ (e.symm : X → M) ⁻¹' (W (mixedGridCell G.labels a))ᶜ
  refine registered_zero_on_window O (e.isOpen_inter_preimage_symm closed.isOpen_compl) ⟨target,h⟩ ?_
  intro y hy
  have outside : e.symm y ∉ tsupport P.realField := fun hx ↦ hy.2 (placed hx)
  have mask : G.partition (mixedGridCell G.labels a) ((L.chart b).symm y) = 0 := by
    by_contra nz
    exact hy.2 (cell (subset_tsupport (G.partition (mixedGridCell G.labels a) : M → ℝ) nz))
  have away (s t : X) : G.entry a b y s t = 0 := by
    simp only [RegisteredGridSpectrum.entry,mask,zero_mul]
  have vanish : deriv (fun t : ℝ ↦ quarticPacketComponent e u v
      (inducedMetric (I:=IM) (fun x ↦ L.reference x + t • P.realField x)) y) 0 = 0 :=
    quarticMetricPath_off_support L.reference P.realField (e.symm y) outside
      (inverseChartTangent e y u) (inverseChartTangent e y v)
  change deriv (fun t : ℝ ↦ quarticPacketComponent e u v
    (inducedMetric (I:=IM) (fun x ↦ L.reference x + t • P.realField x)) y) 0 / L.σ -
      (data.carrier b a y * data.principal b a u v y).re = 0
  rw [vanish,read b y hy.1 u v,away u v,away v u]
  simp

#print axioms RegisteredGridSpectrum.windowPrices
#print axioms RegisteredGridSpectrum.reads_windowPrices
#print axioms RegisteredGridSpectrum.modeReady_windowPrices
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  {L : MixedPhysicalSite κ idx n M} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)

/-- One set of active cells for the position and every comparison derivative. -/
def RegisteredGridSpectrum.windowEstimates (G : RegisteredGridSpectrum L U V Z i Cut)
    (data : QuarticComponentData n idx G.count) (W : Cut → Set M)
    (m : ℕ) (keep : Fin G.count → Prop) : Prop :=
  ∀ b z, z ∈ L.obs b →
    ∃ (R K : ℕ) (p q : ℝ),
      (Finset.univ.filter fun c ↦ (L.chart b).symm z ∈ W c).card ≤ R ∧
      (∀ c, (L.chart b).symm z ∈ W c → (G.palette c).card ≤ K) ∧
      (∀ a, keep a → (L.chart b).symm z ∈ W (mixedGridCell G.labels a) →
        (Real.sqrt L.amplitude)^(i.succ.val+1)*data.packetValue b z a ≤ p ∧
        ∀ k ≤ m, (Real.sqrt L.amplitude)^(i.succ.val+1)*data.packetError b z k a ≤ q) ∧
      ((R*(1+2*K)^(i.val+2) : ℕ):ℝ)*p ≤
        L.amplitude^(((i.succ.val:ℝ)+1)/2-1/40)*L.δ^(-3*(i.succ.val:ℝ)/2) ∧
      ((R*(1+2*K)^(i.val+2) : ℕ):ℝ)*q ≤ L.amplitude^(2+1/8:ℝ)

theorem RegisteredGridSpectrum.windowBill (G : RegisteredGridSpectrum L U V Z i Cut)
    (data : QuarticComponentData n idx G.count) (W : Cut → Set M)
    (m : ℕ) (keep : Fin G.count → Prop) [DecidablePred keep]
    (paid : G.windowEstimates data W m keep) :
    quarticModeBill L i.succ m (G.windowPrices data W) keep := by
  apply G.quarticModeBill_of_room_prices m _ keep
  intro b z hz
  obtain ⟨R,K,p,q,size,palette,cap,move,last⟩ := paid b z hz
  let cells := Finset.univ.filter fun c ↦ (L.chart b).symm z ∈ W c
  have mem (c : Cut) : c ∈ cells ↔ (L.chart b).symm z ∈ W c := by simp [cells]
  refine ⟨cells,R,K,p,q,size,fun c h ↦ palette c ((mem c).mp h),?_,?_,move,last⟩
  · intro a _ off
    have gone := mt (mem (mixedGridCell G.labels a)).mpr off
    simp [RegisteredGridSpectrum.windowPrices,gone]
  · intro a ha hit
    have live := (mem _).mp hit
    simpa only [RegisteredGridSpectrum.windowPrices,if_pos live] using cap a ha live

#print axioms RegisteredGridSpectrum.windowBill
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000

/-- Pay actual cell multiplicity on the native partition. The packet
prices use the same support for position and all comparison orders. -/
theorem RegisteredGridSpectrum.windowEstimates_on_partition
    {P : Type*} [Fintype P] [DecidableEq P]
    (base : P → OpenPartialHomeomorph M (E n)) (window : P → Set M) (origin : P → E n)
    (spacing : {a : ℝ // 0 < a}) (I : Finset (P × (Fin n → ℤ)))
    {L : MixedPhysicalSite κ idx n M} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i ↥I) (m : ℕ)
    (sub : G.partition.IsSubordinate (fun a ↦ nativeGridWindow (base a.val.1) (window a.val.1)
      (origin a.val.1) spacing a.val.2))
    (data : QuarticComponentData n idx G.count)
    (keep : Fin G.count → Prop) [DecidablePred keep]
    (prices : ∀ b z, z ∈ L.obs b →
      ∃ (K : ℕ) (p q : ℝ),
        (∀ c, (L.chart b).symm z ∈ tsupport (G.partition c) → (G.palette c).card ≤ K) ∧
        (∀ a, keep a → (L.chart b).symm z ∈ tsupport (G.partition (mixedGridCell G.labels a)) →
          (Real.sqrt L.amplitude)^(i.succ.val+1)*data.packetValue b z a ≤ p ∧
          ∀ k ≤ m, (Real.sqrt L.amplitude)^(i.succ.val+1)*data.packetError b z k a ≤ q) ∧
        ((Fintype.card P*2^n*(1+2*K)^(i.val+2) : ℕ):ℝ)*p ≤
          L.amplitude^(((i.succ.val:ℝ)+1)/2-1/40)*L.δ^(-3*(i.succ.val:ℝ)/2) ∧
        ((Fintype.card P*2^n*(1+2*K)^(i.val+2) : ℕ):ℝ)*q ≤ L.amplitude^(2+1/8:ℝ)) :
    G.windowEstimates data (fun c ↦ tsupport (G.partition c)) m keep := by
  classical
  intro b z hz
  obtain ⟨K,p,q,palette,cap,move,last⟩ := prices b z hz
  refine ⟨Fintype.card P * 2^n,K,p,q,?_,palette,cap,move,last⟩
  let x := (L.chart b).symm z
  refine le_trans (Finset.card_le_card ?_)
    (nativeGrid_partition_overlap base window origin spacing I G.partition sub x)
  intro c hc
  exact (G.partition.mem_fintsupport_iff _ _).mpr (Finset.mem_filter.mp hc).2

#print axioms RegisteredGridSpectrum.windowEstimates_on_partition
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M]
  {J S F : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- A stage built from estimates on the actual windows. Inactive
packet bounds and both total prices are derived on this partition. -/
def RegisteredSplitStage.of_local_windows (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F) (site : MixedPhysicalSite κ «ι» n M)
    (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ) (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (U V Z : MixedPhysicalWeight κ n M) (i : Fin 3) (Cut : Type*) [Fintype Cut]
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (mean : MaterialGridMeanData (q:=q) j β basis site phase wave r m raw cost U V Z i)
    (data : QuarticComponentData n «ι» G.count) (modes : Fin G.count → QuarticModeField n M)
    (read : ∀ a, G.reads data a)
    (value : data.meanValue = mean.value) (error : data.meanError = mean.error)
    (movement : (cost.meanMovement i:ℝ) ≤ 3) (comparison : (cost.meanError i:ℝ) ≤ 3)
    (W : Cut → Set M) (closed : ∀ c, IsClosed (W c))
    (cell : ∀ c, tsupport (G.partition c) ⊆ W c)
    (placed : ∀ a, tsupport (modes a).realField ⊆ W (mixedGridCell G.labels a))
    (nonzero : ∀ a, data.wavelength a ≠ 0)
    (carrier : ∀ a b y, y ∈ (site.chart b).target → data.carrier b a y ≠ 0) :
    let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r) i
    (∀ a b z, z ∈ site.obs b → (site.chart b).symm z ∈ W (mixedGridCell G.labels a) →
      NativePacketBound (site.chart b) z (grade+2) site.δ (modes a).realField (data.packetValue b z a) ∧
      ∀ k ≤ grade, ∀ u v, Nonempty (QuarticModeGerm (modes a) site.reference (site.chart b)
        u v z k site.σ site.δ (data.wavelength a) (data.packetError b z k a * (‖u‖*‖v‖))
        (data.carrier b a) (data.principal b a u v))) →
    G.windowEstimates data W grade (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) →
    G.windowEstimates data W grade (fun a ↦ 2 ≤ (mixedGridLabel G.labels a).support.card) →
    RegisteredSplitStage (q:=q) j β basis site phase wave r m raw cost U V Z i Cut := by
  intro grade active singles mixed
  have ready (a : Fin G.count) :=
    G.modeReady_windowPrices data W a (modes a) grade (closed _) (cell _) (placed a)
      (nonzero a) (carrier a) (read a) (active a)
  exact ⟨G,mean,G.windowPrices data W,modes,read,value,error,movement,comparison,
    fun a _ ↦ ready a,fun a _ ↦ ready a,
    G.windowBill data W grade (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) singles,
    G.windowBill data W grade (fun a ↦ 2 ≤ (mixedGridLabel G.labels a).support.card) mixed⟩

#print axioms RegisteredSplitStage.of_local_windows
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
variable {κ «ι» M : Type*} {n N : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Tensor" => TensorSection (I:=𝓘(ℝ,E n)) (M:=M)

/-- At the terminal weight the physical mean bound alone suffices.
No velocity of a subsequent return has to be assembled. -/
theorem QuarticComponentData.solveOfSplitModes (L : Site) (i : Fin 4) (m : ℕ)
    («D» : QuarticComponentData n «ι» N) (H : Tensor) (P : QuarticMeanField n M)
    (modes : Fin N → QuarticModeField n M) (label : Fin N → κ →₀ ℤ)
    (mean : «D».MeanReady L.chart L.obs H L.reference L.σ L.δ m P)
    (base : ∀ b z, z ∈ L.obs b →
      (Real.sqrt L.amplitude)^(i.val+1)*«D».meanValue b z ≤
        3*(L.amplitude^(((i.val:ℝ)+1)/2-1/40)*L.δ^(-3*(i.val:ℝ)/2)) ∧
      ∀ k ≤ m, (Real.sqrt L.amplitude)^(i.val+1)*«D».meanError b z k ≤ 3*L.amplitude^(2+1/8:ℝ))
    (single : ∀ a, (label a).support.card ≤ 1 →
      «D».ModeReady L.chart L.obs L.reference L.σ L.δ m a (modes a))
    (mixed : ∀ a, 2 ≤ (label a).support.card →
      «D».ModeReady L.chart L.obs L.reference L.σ L.δ m a (modes a))
    (one : quarticModeBill L i m «D» (fun a ↦ (label a).support.card ≤ 1))
    (many : quarticModeBill L i m «D» (fun a ↦ 2 ≤ (label a).support.card)) :
    QuarticComponentSolve L.chart L.obs i H L.reference m (Real.sqrt L.amplitude)
      L.σ L.amplitude L.δ 5 5 {QuarticWeight.fromComponents «D».wavelength P modes} := by
  have all (a : Fin N) : «D».ModeReady L.chart L.obs L.reference L.σ L.δ m a (modes a) := by
    by_cases small : (label a).support.card ≤ 1
    · exact single a small
    · exact mixed a (by omega)
  have eq : (Finset.univ.filter fun a ↦ ¬ (label a).support.card ≤ 1) =
      (Finset.univ.filter fun a ↦ 2 ≤ (label a).support.card) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  refine ⟨N,«D»,{P},fun _ a ↦ {modes a},?_,?_,?_,⟨P,rfl,mean⟩,?_⟩
  · rintro W ⟨P',hp,V',hv,hW⟩
    have ep : P' = P := hp
    have ev : V' = modes := funext fun a ↦ hv a
    subst P' V'
    exact hW
  · intro b z hz
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine spatial_split_payment («D».packetValue b z) (fun a ↦ (label a).support.card ≤ 1)
      (base b z hz).1 (one b z hz).1 ?_
    rw [eq]
    exact (many b z hz).1
  · intro b z hz k hk
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine spatial_split_payment («D».packetError b z k) (fun a ↦ (label a).support.card ≤ 1)
      ((base b z hz).2 k hk) ((one b z hz).2 k hk) ?_
    rw [eq]
    exact (many b z hz).2 k hk
  · exact fun _ _ _ a ↦ ⟨modes a,rfl,all a⟩

#print axioms QuarticComponentData.solveOfSplitModes
end CriticalEmbedding.Convergence
end

noncomputable section
namespace CriticalEmbedding.Convergence

open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open scoped BigOperators ContDiff Topology

variable {κ idx M : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ idx n M

variable [DecidableEq κ]
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
namespace RegisteredGridSpectrum

variable {Cut : Type*} [Fintype Cut] {U V Z : MixedPhysicalWeight κ n M}
  (site : MixedPhysicalSite κ idx n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
local notation "live" => site.withMaterialPhases phase wave
variable (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z 2 Cut)

theorem solve_terminal_blocks {m : ℕ} (data : QuarticComponentData n idx G.count)
    (read : ∀ a, G.reads data a) (modes : Fin G.count → QuarticModeField n M) (P : Fin 2 → QuarticMeanField n M)
    (value : ∀ b z, z ∈ site.obs b →
      meanObservationPrice ((finiteNormalMean Finset.univ P).field ∘ ((site.chart b).symm : X → M))
        z m site.δ ≤ data.meanValue b z)
    (blocks : ∀ b z, z ∈ site.obs b → ∀ k ≤ m, ∀ u v : X, ∃ cross self : ℝ,
      cross + self ≤ data.meanError b z k * (‖u‖*‖v‖) ∧
      Nonempty (QuarticComponentJet (fun y ↦
        (mixedChartLift live U Z Z 1).formalMean b (site.chart b) u v y -
          quarticPacketComponent (site.chart b) u v
            (linearStrain (I:=IM) site.σ site.reference (P 0).field) y) z k site.δ cross) ∧
      Nonempty (QuarticComponentJet (fun y ↦
        (mixedChartLift live V V V 0).formalMean b (site.chart b) u v y -
          quarticPacketComponent (site.chart b) u v site.demand.val y -
          quarticPacketComponent (site.chart b) u v
            (linearStrain (I:=IM) site.σ site.reference (P 1).field) y) z k site.δ self))
    (base : ∀ b z, z ∈ site.obs b →
      (Real.sqrt site.amplitude)^((3 : Fin 4).val+1)*data.meanValue b z ≤
        3*(site.amplitude^((((3 : Fin 4).val:ℝ)+1)/2-1/40)*site.δ^(-3*((3 : Fin 4).val:ℝ)/2)) ∧
      ∀ k ≤ m, (Real.sqrt site.amplitude)^((3 : Fin 4).val+1)*data.meanError b z k ≤ 3*site.amplitude^(2+1/8:ℝ))
    (single : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      data.ModeReady site.chart site.obs site.reference site.σ site.δ m a (modes a))
    (mixed : ∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
      data.ModeReady site.chart site.obs site.reference site.σ site.δ m a (modes a))
    (one : quarticModeBill (live) 3 m data (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (many : quarticModeBill (live) 3 m data (fun a ↦ 2 ≤ (mixedGridLabel G.labels a).support.card)) :
    QuarticComponentSolve site.chart site.obs 3
      (mixedLowerForcing site.demand U.weight V.weight Z.weight 2)
      site.reference m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 5 5
      {QuarticWeight.fromComponents data.wavelength (finiteNormalMean Finset.univ P) modes} := by
  let Y₄ := QuarticWeight.fromComponents data.wavelength (finiteNormalMean Finset.univ P) modes
  have ready := fourth_meanReady_of_zero_blocks site phase wave G data read Y₄ P value blocks
  exact QuarticComponentData.solveOfSplitModes (live) 3 m data
    (mixedLowerForcing site.demand U.weight V.weight Z.weight 2) (finiteNormalMean Finset.univ P)
    modes (mixedGridLabel G.labels) ready base single mixed one many

#print axioms solve_terminal_blocks
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  {L : MixedPhysicalSite κ idx n M} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)

theorem RegisteredGridSpectrum.harmonic_count
    (G : RegisteredGridSpectrum L U V Z i Cut)
    (A : Finset (Fin G.count)) (cells : Finset Cut)
    (one : ∀ a ∈ A, (mixedGridLabel G.labels a).support.card ≤ 1)
    (used : ∀ a ∈ A, mixedGridCell G.labels a ∈ cells) :
    A.card ≤ ∑ c ∈ cells, 8 * (G.palette c).card := by
  classical
  let pick := fun a ↦ (mixedGridCell G.labels a,mixedGridLabel G.labels a)
  let freqs := Finset.Icc (1:ℤ) 4
  let slots := fun c ↦ (G.palette c) ×ˢ freqs
  let pos := fun (c : Cut) (p : κ × ℤ) ↦ (c,Finsupp.single p.1 p.2)
  let neg := fun (c : Cut) (p : κ × ℤ) ↦ (c,-Finsupp.single p.1 p.2)
  let both := fun c ↦ (slots c).image (pos c) ∪ (slots c).image (neg c)
  have incl : A.image pick ⊆ cells.biUnion both := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    let c := mixedGridCell G.labels a
    let v := mixedGridLabel G.labels a
    have selected : v ∈ selectedReturnWordSet (G.palette c) (i.val+2) (G.body c)
        (L.forcing U V Z i (G.origin c)) := (mixedGridIndex G.labels a).2.property
    rcases registered_selected_harmonic (grade:=i) selected with
      many | ⟨l,hl,h,lo,_,hi,orient,_⟩
    · exact False.elim (Nat.not_succ_le_self 1 (many.trans (one a ha)))
    apply Finset.mem_biUnion.mpr
    refine ⟨c,used a ha,Finset.mem_union.mpr ?_⟩
    have pair : (l,h) ∈ slots c := Finset.mem_product.mpr ⟨hl,Finset.mem_Icc.mpr ⟨lo,hi⟩⟩
    change (c,v) ∈ (slots c).image (pos c) ∨ (c,v) ∈ (slots c).image (neg c)
    rcases orient with hp | hn
    · exact Or.inl (Finset.mem_image.mpr ⟨(l,h),pair,Prod.ext rfl hp.symm⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨(l,h),pair,Prod.ext rfl hn.symm⟩)
  calc
    A.card = (A.image pick).card := (Finset.card_image_of_injective A
      (mixedGridCell_label_injective G.labels)).symm
    _ ≤ (cells.biUnion both).card := Finset.card_le_card incl
    _ ≤ ∑ c ∈ cells, (both c).card := Finset.card_biUnion_le
    _ ≤ _ := by
      refine Finset.sum_le_sum fun c _ ↦ ?_
      have count : (slots c).card = (G.palette c).card * 4 := by
        rw [show slots c = (G.palette c) ×ˢ freqs from rfl,Finset.card_product]
        exact congrArg (fun n ↦ (G.palette c).card * n) (show (Finset.Icc (1:ℤ) 4).card = 4 by decide)
      have rest : (both c).card ≤ (slots c).card+(slots c).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      rw [count] at rest
      omega

#print axioms RegisteredGridSpectrum.harmonic_count
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- At each observation charge the retained slots from the contributing
rooms. The same slots pay the value and every error order. The room
and palette bounds may both depend on the observation. -/
theorem RegisteredGridSpectrum.quarticModeBill_of_linear_count
    {L : MixedPhysicalSite κ idx n M} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut) (m : ℕ)
    (data : QuarticComponentData n idx G.count)
    (keep : Fin G.count → Prop) [DecidablePred keep]
    (factor : ℕ)
    (linear : ∀ (A : Finset (Fin G.count)) (cells : Finset Cut),
      (∀ a ∈ A, keep a) → (∀ a ∈ A, mixedGridCell G.labels a ∈ cells) →
      A.card ≤ ∑ c ∈ cells, factor*(G.palette c).card)
    (prices : ∀ b z, z ∈ L.obs b →
      ∃ (cells : Finset Cut) (R K : ℕ) (p q : ℝ),
        cells.card ≤ R ∧ (∀ c ∈ cells, (G.palette c).card ≤ K) ∧
        (∀ a, keep a → mixedGridCell G.labels a ∉ cells →
          data.packetValue b z a = 0 ∧ ∀ k ≤ m, data.packetError b z k a = 0) ∧
        (∀ a, keep a → mixedGridCell G.labels a ∈ cells →
          (Real.sqrt L.amplitude)^(i.succ.val+1)*data.packetValue b z a ≤ p ∧
          ∀ k ≤ m, (Real.sqrt L.amplitude)^(i.succ.val+1)*data.packetError b z k a ≤ q) ∧
        ((R*(factor*K) : ℕ):ℝ)*p ≤
          L.amplitude^(((i.succ.val:ℝ)+1)/2-1/40)*L.δ^(-3*(i.succ.val:ℝ)/2) ∧
        ((R*(factor*K) : ℕ):ℝ)*q ≤ L.amplitude^(2+1/8:ℝ)) :
    quarticModeBill L i.succ m data keep := by
  refine quarticModeBill_of_active_prices L i.succ m data keep ?_
  intro b z hz
  obtain ⟨cells,R,K,p,q,rooms,palette,off,cap,move,last⟩ := prices b z hz
  classical
  let A := Finset.univ.filter fun a : Fin G.count ↦ keep a ∧ mixedGridCell G.labels a ∈ cells
  let count := R*(factor*K)
  have mem (a : Fin G.count) : a ∈ A ↔ keep a ∧ mixedGridCell G.labels a ∈ cells := by
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and]
  have size : A.card ≤ count := by
    refine (linear A cells (fun a ha ↦ ((mem a).mp ha).1)
      (fun a ha ↦ ((mem a).mp ha).2)).trans ?_
    calc
      _ ≤ ∑ _c ∈ cells, factor*K :=
        Finset.sum_le_sum (fun c hc ↦ Nat.mul_le_mul_left _ (palette c hc))
      _ = cells.card*(factor*K) := by simp [Finset.sum_const]
      _ ≤ _ := Nat.mul_le_mul_right _ rooms
  have charge {x y : ℝ} (ny : 0 ≤ y) (paid : (count:ℝ)*x ≤ y) :
      (count:ℝ)*max 0 x ≤ y := by
    rcases le_total 0 x with h | h
    · rwa [max_eq_right h]
    · rw [max_eq_left h,mul_zero]
      exact ny
  refine ⟨A,count,max 0 p,max 0 q,fun a ha ↦ ((mem a).mp ha).1,size,?_,?_,
    le_max_left _ _,le_max_left _ _,?_,?_⟩
  · intro a ha absent
    exact off a ha (fun hc ↦ absent ((mem a).mpr ⟨ha,hc⟩))
  · intro a ha
    obtain ⟨kept,here⟩ := (mem a).mp ha
    obtain ⟨value,err⟩ := cap a kept here
    exact ⟨value.trans (le_max_right _ _),fun k hk ↦ (err k hk).trans (le_max_right _ _)⟩
  · have width : 0 ≤ L.δ := Real.rpow_nonneg L.positive.le _
    exact charge (mul_nonneg (Real.rpow_nonneg L.positive.le _) (Real.rpow_nonneg width _)) move
  · exact charge (Real.rpow_nonneg L.positive.le _) last

#print axioms RegisteredGridSpectrum.quarticModeBill_of_linear_count
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  {L : MixedPhysicalSite κ idx n M} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)

/-- One set of active cells for the position and every comparison derivative. -/
def RegisteredGridSpectrum.linearWindowEstimates (G : RegisteredGridSpectrum L U V Z i Cut)
    (data : QuarticComponentData n idx G.count) (W : Cut → Set M)
    (m factor : ℕ) (keep : Fin G.count → Prop) : Prop :=
  ∀ b z, z ∈ L.obs b →
    ∃ (R K : ℕ) (p q : ℝ),
      (Finset.univ.filter fun c ↦ (L.chart b).symm z ∈ W c).card ≤ R ∧
      (∀ c, (L.chart b).symm z ∈ W c → (G.palette c).card ≤ K) ∧
      (∀ a, keep a → (L.chart b).symm z ∈ W (mixedGridCell G.labels a) →
        (Real.sqrt L.amplitude)^(i.succ.val+1)*data.packetValue b z a ≤ p ∧
        ∀ k ≤ m, (Real.sqrt L.amplitude)^(i.succ.val+1)*data.packetError b z k a ≤ q) ∧
      ((R*(factor*K) : ℕ):ℝ)*p ≤
        L.amplitude^(((i.succ.val:ℝ)+1)/2-1/40)*L.δ^(-3*(i.succ.val:ℝ)/2) ∧
      ((R*(factor*K) : ℕ):ℝ)*q ≤ L.amplitude^(2+1/8:ℝ)

theorem RegisteredGridSpectrum.linearWindowBill (G : RegisteredGridSpectrum L U V Z i Cut)
    (data : QuarticComponentData n idx G.count) (W : Cut → Set M)
    (m factor : ℕ) (keep : Fin G.count → Prop) [DecidablePred keep]
    (linear : ∀ (A : Finset (Fin G.count)) (cells : Finset Cut),
      (∀ a ∈ A, keep a) → (∀ a ∈ A, mixedGridCell G.labels a ∈ cells) →
      A.card ≤ ∑ c ∈ cells, factor*(G.palette c).card)
    (paid : G.linearWindowEstimates data W m factor keep) :
    quarticModeBill L i.succ m (G.windowPrices data W) keep := by
  apply G.quarticModeBill_of_linear_count m _ keep factor linear
  intro b z hz
  obtain ⟨R,K,p,q,size,palette,cap,move,last⟩ := paid b z hz
  let cells := Finset.univ.filter fun c ↦ (L.chart b).symm z ∈ W c
  have mem (c : Cut) : c ∈ cells ↔ (L.chart b).symm z ∈ W c := by simp [cells]
  refine ⟨cells,R,K,p,q,size,fun c h ↦ palette c ((mem c).mp h),?_,?_,move,last⟩
  · intro a _ off
    have gone := mt (mem (mixedGridCell G.labels a)).mpr off
    simp [RegisteredGridSpectrum.windowPrices,gone]
  · intro a ha hit
    have live := (mem _).mp hit
    simpa only [RegisteredGridSpectrum.windowPrices,if_pos live] using cap a ha live


theorem RegisteredGridSpectrum.harmonicWindowBill (G : RegisteredGridSpectrum L U V Z i Cut)
    (data : QuarticComponentData n idx G.count) (W : Cut → Set M) (m : ℕ)
    (paid : G.linearWindowEstimates data W m 8 (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1)) :
    quarticModeBill L i.succ m (G.windowPrices data W)
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) :=
  G.linearWindowBill data W m 8 (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1)
    G.harmonic_count paid

theorem RegisteredGridSpectrum.doubleWindowBill [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
    (G : RegisteredGridSpectrum L U U U 0 Cut)
    (data : QuarticComponentData n idx G.count) (W : Cut → Set M) (m : ℕ)
    (cover : MixedPrimaryCover L U) (zero : U.weight.mean = 0)
    (paid : G.linearWindowEstimates data W m 2 (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1)) :
    quarticModeBill L (0 : Fin 3).succ m (G.windowPrices data W)
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) :=
  G.linearWindowBill data W m 2 (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1)
    (G.quadratic_single_count cover zero) paid

#print axioms RegisteredGridSpectrum.linearWindowBill
#print axioms RegisteredGridSpectrum.harmonicWindowBill
#print axioms RegisteredGridSpectrum.doubleWindowBill
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 180000

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)

namespace RegisteredGridSpectrum

/-- Install one observed complex product in the positive orientation.
The inverse character converts the product into a principal. All prices,
wavelengths and the carrier and principal of every other slot are retained. -/
def installHarmonicProduct {L : MixedPhysicalSite κ idx n M}
    {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut)
    (data : QuarticComponentData n idx G.count) (a : Fin G.count)
    (s : κ →₀ ℤ) (raw : idx → X → X → X → ℂ) :
    QuarticComponentData n idx G.count :=
  { data with
    carrier := fun b t ↦ if t = a then materialIntegerPhase s (L.phase b) (L.wavelength b) else data.carrier b t
    principal := fun b t ↦ if t = a then
      (fun u v z ↦ (materialIntegerPhase s (L.phase b) (L.wavelength b) z)⁻¹ * raw b u v z)
      else data.principal b t }

private theorem harmonicProduct_spec {L : MixedPhysicalSite κ idx n M}
    {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut)
    (data : QuarticComponentData n idx G.count) (a : Fin G.count)
    (s : κ →₀ ℤ) (raw : idx → X → X → X → ℂ) :
    let D₀ := G.installHarmonicProduct data a s raw
    (∀ b z, D₀.carrier b a z ≠ 0) ∧
    (∀ b u v z, D₀.carrier b a z * D₀.principal b a u v z = raw b u v z) ∧
    (∀ t, t ≠ a → (G.reads D₀ t ↔ G.reads data t) ∧
      ∀ (m : ℕ) (P : QuarticModeField n M),
        D₀.ModeReady L.chart L.obs L.reference L.σ L.δ m t P ↔
          data.ModeReady L.chart L.obs L.reference L.σ L.δ m t P) := by
  intro D₀
  have unit (b : idx) (z : X) : materialIntegerPhase s (L.phase b) (L.wavelength b) z ≠ 0 :=
    norm_ne_zero_iff.mp ((materialIntegerPhase_unit s (L.phase b) (L.wavelength b) z).trans_ne one_ne_zero)
  refine ⟨?_,?_,?_⟩
  · intro b z
    simpa [D₀,installHarmonicProduct] using unit b z
  · intro b u v z
    let c := materialIntegerPhase s (L.phase b) (L.wavelength b) z
    have eq : c * (c⁻¹ * raw b u v z) = raw b u v z := by
      rw [← mul_assoc,mul_inv_cancel₀ (show c ≠ 0 from unit b z),one_mul]
    simpa [D₀,installHarmonicProduct,c] using eq
  · intro t ht
    constructor
    · simp only [reads,D₀,installHarmonicProduct,if_neg ht]
    · intro m P
      simp only [QuarticComponentData.ModeReady,D₀,installHarmonicProduct,if_neg ht]

/-- Recover the genuine transport from two complex estimates on the
observer. The kernel and drift can be priced at different widths, and
the observer only tests the real part of their sum. -/
theorem modeReady_of_harmonic_parts {L : MixedPhysicalSite κ idx n M}
    {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut)
    (data : QuarticComponentData n idx G.count) (a : Fin G.count)
    (P : QuarticModeField n M) (m : ℕ)
    (hw : data.wavelength a ≠ 0)
    (hc : ∀ b y, data.carrier b a y ≠ 0)
    (move : ∀ b z, z ∈ L.obs b →
      NativePacketBound (L.chart b) z (m+2) L.δ P.realField (data.packetValue b z a))
    (parts : ∀ b z, z ∈ L.obs b → ∀ k ≤ m, ∀ u v : X,
      ∃ (O : Set X) (kernel drift : X → ℂ) (d₁ d₂ : {t : ℝ // 0 < t}) (p q : ℝ),
        IsOpen O ∧ z ∈ O ∧
        (∀ y ∈ O, deriv (fun t : ℝ ↦ quarticPacketComponent (L.chart b) u v
            (inducedMetric (I:=IM) (fun x ↦ L.reference x + t • P.realField x)) y) 0 / L.σ -
          (data.carrier b a y * data.principal b a u v y).re = (kernel y + drift y).re) ∧
        ForcingJet k d₁ O {z} kernel p ∧ ForcingJet k d₂ O {z} drift q ∧
        (max 1 (L.δ/(d₁:ℝ)))^k * (‖Complex.reCLM‖*p) +
          (max 1 (L.δ/(d₂:ℝ)))^k * (‖Complex.reCLM‖*q) ≤
            data.packetError b z k a * (‖u‖*‖v‖)) :
    data.ModeReady L.chart L.obs L.reference L.σ L.δ m a P := by
  intro b z hz
  refine ⟨move b z hz,?_⟩
  intro k hk u v
  have target : z ∈ (L.chart b).target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _ hz
  have hδ : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  obtain ⟨O,kernel,drift,d₁,d₂,p,q,op,hit,eq,left,right,pay⟩ := parts b z hz k hk u v
  have sub : ({z} : Set X) ⊆ O := singleton_subset_iff.mpr hit
  have l := ForcingJet.registered_real_component (g:=fun y ↦ (kernel y).re)
    left op sub (mem_singleton z) (le_refl k) hδ (fun _ _ ↦ rfl) le_rfl
  have r := ForcingJet.registered_real_component (g:=fun y ↦ (drift y).re)
    right op sub (mem_singleton z) (le_refl k) hδ (fun _ _ ↦ rfl) le_rfl
  refine QuarticModeGerm.of_registered_real_error P L.reference (L.chart b) u v z k L.σ L.δ
    (data.wavelength a) _ (data.carrier b a) (data.principal b a u v)
    (mul_ne_zero L.scale.property.ne' L.slope_ne) hw target (fun y _ ↦ hc b y) ?_
  refine CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.registered_scalar_remainders
    hδ.le op hit ?_ pay l r
  intro y hy
  simpa only [Complex.add_re,Pi.add_apply] using eq y hy

/-- A demodulated solution already pays the measured real discrepancy
against its signed grid entry. Restricting to the observing chart loses
no derivative order and no fee. -/
theorem modeReady_iff_measured_entry {L : MixedPhysicalSite κ idx n M}
    {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut)
    (data : QuarticComponentData n idx G.count) (a : Fin G.count)
    (P : QuarticModeField n M) (m : ℕ)
    (hw : data.wavelength a ≠ 0)
    (hc : ∀ b y, y ∈ (L.chart b).target → data.carrier b a y ≠ 0)
    (read : G.reads data a) :
    data.ModeReady L.chart L.obs L.reference L.σ L.δ m a P ↔
      (∀ b z, z ∈ L.obs b →
        NativePacketBound (L.chart b) z (m+2) L.δ P.realField (data.packetValue b z a)) ∧
      (∀ b z, z ∈ L.obs b → ∀ k ≤ m, ∀ u v : X,
        Nonempty (QuarticComponentJet (fun y ↦
          deriv (fun t : ℝ ↦ quarticPacketComponent (L.chart b) u v
            (inducedMetric (I:=IM) (fun x ↦ L.reference x + t • P.realField x)) y) 0 / L.σ -
          (G.entry a b y u v + G.entry a b y v u)/2)
          z k L.δ (data.packetError b z k a * (‖u‖*‖v‖)))) := by
  constructor
  · intro ready
    refine ⟨fun b z hz ↦ (ready b z hz).1,?_⟩
    intro b z hz k hk u v
    obtain ⟨g⟩ := (ready b z hz).2 k hk u v
    let e := L.chart b
    let O := g.jet.window ∩ e.target
    have op : IsOpen O := g.jet.isOpen.inter e.open_target
    have hit : z ∈ O :=
      ⟨g.jet.mem,nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _ hz⟩
    let speed (y : X) (F : M → E (criticalDim n)) := deriv (fun t : ℝ ↦
      quarticPacketComponent e u v (inducedMetric (I:=IM) (fun x ↦ L.reference x + t • F x)) y) 0
    have same : EqOn (fun y ↦ speed y P.realField / L.σ -
        (G.entry a b y u v + G.entry a b y v u)/2)
        (fun y ↦ data.wavelength a * (data.carrier b a y * g.transport y).re) O := by
      intro y hy
      let c := data.carrier b a y
      let p := data.principal b a u v y
      let w := data.wavelength a
      let D₁ := (speed y P.realField : ℂ) + Complex.I * (speed y P.imagField : ℂ)
      have known : c⁻¹ * D₁ = (L.σ:ℂ) * (p + (w:ℂ) * g.transport y) :=
        g.demodulated y hy.1
      have eq : ((w:ℂ) * (c * g.transport y) + c * p) * (L.σ:ℂ) = D₁ := by
        calc
          _ = c * ((L.σ:ℂ) * (p + (w:ℂ) * g.transport y)) := by ring
          _ = D₁ := by
            rw [← known,← mul_assoc,mul_inv_cancel₀ (show c ≠ 0 from hc b y hy.2),one_mul]
      have price : w * (c * g.transport y).re = speed y P.realField / L.σ - (c*p).re := by
        apply (eq_sub_iff_add_eq).mpr
        apply (eq_div_iff (show L.σ ≠ 0 from mul_ne_zero L.scale.property.ne' L.slope_ne)).mpr
        simpa [D₁,Complex.mul_re] using congrArg Complex.re eq
      change speed y P.realField / L.σ - (G.entry a b y u v + G.entry a b y v u)/2 =
        w * (c * g.transport y).re
      rw [← read b y hy.2 u v]
      exact price.symm
    refine ⟨⟨O,op,hit,(g.jet.reg.mono (show O ⊆ g.jet.window from Set.inter_subset_left)).congr_of_mem
      (fun _ hy ↦ same hy) hit,?_⟩⟩
    change L.δ^k * ‖iteratedFDerivWithin ℝ k (fun y ↦ speed y P.realField / L.σ -
      (G.entry a b y u v + G.entry a b y v u)/2) O z‖ ≤ _
    rw [same.iteratedFDerivWithin (𝕜:=ℝ) k hit]
    exact g.jet.restrict_bound op hit
  · rintro ⟨move,estimate⟩
    exact G.modeReady_of_entry data a P m hw hc read move estimate

#print axioms modeReady_iff_measured_entry

section Quadratic
variable [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Key" => (ℕ ⊕ ℕ)
variable (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M)
  (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
local notation "live" => site.withMaterialPhases phase wave

/-- Use the actual primary-chart rows for either sign of a selected
double. On overlaps the physical complex residual projects to the
scalar residual of the installed slot. The competing orientation and
all other slots require no new read or mode estimates. -/
theorem quadratic_double_harmonic_join
    {U : MixedPhysicalWeight Key n M} (G : RegisteredGridSpectrum live U U U 0 Cut)
    (data : QuarticComponentData n idx G.count) (cover : MixedPrimaryCover live U)
    (named : ∀ t, U.label t = Finsupp.single (Sum.inl t.val) 1)
    (a : Fin G.count) (slot : Fin U.weight.count)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (Ω : Set X) (source : X → ℝ) :
    let s := Finsupp.single (Sum.inl slot.val : Key) (2 : ℤ)
    let d := cover.source slot
    let e := (live).chart d
    let k := U.carriers ((live).phase d) ((live).wavelength d)
    let rows := quarticFoldedSourceRows j k k k e e s 0 source
    let carrier := materialIntegerPhase s ((live).phase d) ((live).wavelength d)
    let raw := fun b u v z ↦ observedIntegerCarrier e ((live).chart b) Ω carrier z *
      observedIntegerPrincipal e ((live).chart b) Ω (integerReturnPrincipal j rows) u v z
    let D₀ := G.installHarmonicProduct data a s raw
    (mixedGridLabel G.labels a = s ∨ mixedGridLabel G.labels a = -s) →
    cover.body slot ⊆ e.target ∩ Ω →
    (∀ y ∈ cover.body slot, source y = G.partition (mixedGridCell G.labels a) (e.symm y)) →
    G.reads D₀ a ∧ (∀ b z, D₀.carrier b a z ≠ 0) ∧
    (∀ t, t ≠ a → (G.reads D₀ t ↔ G.reads data t) ∧
      ∀ (m : ℕ) (P : QuarticModeField n M),
        D₀.ModeReady site.chart site.obs site.reference site.σ site.δ m t P ↔
          data.ModeReady site.chart site.obs site.reference site.σ site.δ m t P) ∧
    ∀ b z, z ∈ integerModeSolveOverlap e ((live).chart b) Ω → ∀ u v,
      let ob := (live).chart b
      let x := e (ob.symm z)
      let J := fderiv ℝ ((e : M → X) ∘ (ob.symm : X → M)) z
      ∀ (α β : ℝ) (rem rowDrift homDrift : ℂ),
        (α:ℂ) + Complex.I*(β:ℂ) - carrier x * integerReturnPrincipal j rows (J u) (J v) x =
          2*carrier x*rem + carrier x*rowDrift - 2*homDrift →
        α - (D₀.carrier b a z * D₀.principal b a u v z).re =
          (2*carrier x*rem + (carrier x*rowDrift - 2*homDrift)).re := by
  intro s d e k rows carrier raw D₀ orient inside mask
  obtain ⟨nz,product,other⟩ := harmonicProduct_spec G data a s raw
  refine ⟨?_,nz,other,?_⟩
  · intro b z hz u v
    rw [show D₀.carrier b a z * D₀.principal b a u v z = raw b u v z from product b u v z]
    exact quadratic_double_principal site phase wave G cover named a slot j Ω source
      orient inside mask b z hz u v
  intro b z hz u v ob x J α β rem rowDrift homDrift residual
  have matching : D₀.carrier b a z * D₀.principal b a u v z =
      carrier x * integerReturnPrincipal j rows (J u) (J v) x := by
    refine (product b u v z).trans ?_
    simp only [raw,observedIntegerCarrier,observedIntegerPrincipal,if_pos hz]
    <;> rfl
  rw [matching,← add_sub_assoc]
  have real := congrArg Complex.re residual
  simpa only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero] using real

end Quadratic
#print axioms modeReady_of_harmonic_parts
#print axioms quadratic_double_harmonic_join
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end


noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Convergence
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M


variable [T2Space M] [CompactSpace M]
/-- Refine a cover so that two successive returns stay in a single
original member. The two placement windows can differ from each other. -/
private theorem registered_return_refinement {A Cut : Type*} [TopologicalSpace A]
    [T2Space A] [CompactSpace A] (O : A → Set A)
    (op : ∀ x, IsOpen (O x)) (mem : ∀ x, x ∈ O x) :
    ∃ V : A → Set A, (∀ x, IsOpen (V x) ∧ x ∈ V x) ∧
      ∀ (room w₂ w₃ : Cut → Set A),
      (∀ c, ∃ x, room c ⊆ V x ∧ w₂ c ⊆ V x ∧ w₃ c ⊆ V x) →
      ∀ c, ∃ x, returnSourceRegion room w₂ (returnSourceRegion room w₃ (room c)) ⊆ O x := by
  classical
  have shrink (x : A) (innerRoom : Set A) (ho : IsOpen innerRoom) (hx : x ∈ innerRoom) :
      ∃ C : Set A, IsOpen C ∧ x ∈ C ∧ closure C ⊆ innerRoom := by
    obtain ⟨C,hC,cc,sub⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hx)
    exact ⟨interior C,isOpen_interior,mem_interior_iff_mem_nhds.mpr hC,
      (closure_minimal interior_subset cc).trans sub⟩
  choose B ob hb sb using fun x ↦ shrink x (O x) (op x) (mem x)
  choose innerRoom od hd sd using fun x ↦ shrink x (B x) (ob x) (hb x)
  obtain ⟨I,hi⟩ := isCompact_univ.elim_finite_subcover innerRoom od
    (fun x _ ↦ mem_iUnion.mpr ⟨x,hd x⟩)
  have first (x : A) : ∃ i : ↥I, x ∈ innerRoom i.val := by
    obtain ⟨i,h⟩ := mem_iUnion.mp (hi (mem_univ x))
    obtain ⟨hI,hx⟩ := mem_iUnion.mp h
    exact ⟨⟨i,hI⟩,hx⟩
  choose anchor center using first
  let guardSet (s t : Set A) (x : A) : Set A :=
    if x ∈ closure s then t else (closure s)ᶜ
  have opened (s t : Set A) (ot : IsOpen t) (x : A) : IsOpen (guardSet s t x) := by
    dsimp only [guardSet]
    split
    · exact ot
    · exact isClosed_closure.isOpen_compl
  have here (s t : Set A) (st : closure s ⊆ t) (x : A) : x ∈ guardSet s t x := by
    by_cases hx : x ∈ closure s
    · simpa only [guardSet,if_pos hx] using st hx
    · simpa only [guardSet,if_neg hx,mem_compl_iff] using hx
  have pass {s t : Set A} {x y : A} (ys : y ∈ s) (hit : y ∈ guardSet s t x) :
      guardSet s t x ⊆ t := by
    by_cases hx : x ∈ closure s
    · simpa only [guardSet,if_pos hx] using (Set.Subset.rfl : t ⊆ t)
    · simp only [guardSet,if_neg hx,mem_compl_iff] at hit
      exact False.elim (hit (subset_closure ys))
  let V (x : A) := innerRoom (anchor x).val ∩ ⋂ i : ↥I,
    guardSet (innerRoom i.val) (B i.val) x ∩ guardSet (B i.val) (O i.val) x
  refine ⟨V,?_,?_⟩
  · intro x
    have oi (i : ↥I) : IsOpen
        (guardSet (innerRoom i.val) (B i.val) x ∩ guardSet (B i.val) (O i.val) x) :=
      (opened _ _ (ob i.val) x).inter (opened _ _ (op i.val) x)
    exact ⟨(od (anchor x).val).inter (isOpen_iInter_of_finite oi),
      center x,mem_iInter.mpr (fun i ↦ ⟨here _ _ (sd i.val) x,here _ _ (sb i.val) x⟩)⟩
  intro room w₂ w₃ small c
  obtain ⟨x,cover,_,_⟩ := small c
  let i := anchor x
  have initial : room c ⊆ innerRoom i.val := fun _ hz ↦ (cover hz).1
  have once : returnSourceRegion room w₃ (room c) ⊆ B i.val := by
    rintro y (hy | ⟨a,ha,z,hz,hza⟩)
    · exact sd i.val (subset_closure (initial hy))
    · obtain ⟨u,sub,_,seen⟩ := small a
      exact pass (initial hz) ((mem_iInter.mp (seen hza).2 i).1)
        ((mem_iInter.mp (sub ha).2 i).1)
  refine ⟨i.val,?_⟩
  rintro y (hy | ⟨a,ha,z,hz,hza⟩)
  · exact sb i.val (subset_closure (once hy))
  · obtain ⟨u,sub,seen,_⟩ := small a
    exact pass (once hz) ((mem_iInter.mp (seen hza).2 i).2)
      ((mem_iInter.mp (sub ha).2 i).2)

/-- A finite family of closed primary bodies has a common open refinement
for both enlargements. It controls the occupied modes of the actual fields. -/
theorem registered_primary_return_windows_of_closed {Cut : Type*}
    (U : Weight) (C : Fin U.weight.count → Set M) (closed : ∀ a, IsClosed (C a))
    (held : ∀ a, tsupport (U.weight.realField a) ∪ tsupport (U.weight.imagField a) ⊆ C a)
    (K : ℕ) (paid : ∀ x, (Finset.univ.filter fun a ↦ x ∈ C a).card ≤ K) :
    ∃ V : M → Set M, (∀ x, IsOpen (V x) ∧ x ∈ V x) ∧
      ∀ (room w₂ w₃ : Cut → Set M),
      (∀ c, ∃ x, room c ⊆ V x ∧ w₂ c ⊆ V x ∧ w₃ c ⊆ V x) →
      ∀ c, (U.occupiedModes
        (returnSourceRegion room w₂ (returnSourceRegion room w₃ (room c)))).card ≤ K := by
  classical
  let keep (x : M) (a : Fin U.weight.count) := {y : M | y ∈ C a → x ∈ C a}
  let O (x : M) := ⋂ a, keep x a
  have op (x : M) : IsOpen (O x) := by
    apply isOpen_iInter_of_finite
    intro a
    by_cases h : x ∈ C a
    · have eq : keep x a = univ := Set.eq_univ_of_forall (fun _ _ ↦ h)
      rw [eq]
      exact isOpen_univ
    · have eq : keep x a = (C a)ᶜ := by
        ext y
        exact ⟨fun hy h' ↦ h (hy h'),fun hy h' ↦ (hy h').elim⟩
      rw [eq]
      exact (closed a).isOpen_compl
  obtain ⟨V,good,refined⟩ := registered_return_refinement (Cut:=Cut) O op
    (fun _ ↦ mem_iInter.mpr fun _ h ↦ h)
  refine ⟨V,good,?_⟩
  intro room w₂ w₃ small c
  obtain ⟨x,sub⟩ := refined room w₂ w₃ small c
  refine le_trans (Finset.card_le_card ?_) (paid x)
  intro a ha
  obtain ⟨_,y,hy,hit⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ a,(mem_iInter.mp (sub hy) a) (held a hit)⟩

/-- Take Cut := M when obtaining the open cover above. The final finite
partition can then be chosen after the cover, using any index type. -/
theorem registered_primary_cap_of_subordinate_windows
    (U : Weight) (K : ℕ) (V : M → Set M)
    (bound : ∀ x, (U.occupiedModes
      (returnSourceRegion V V (returnSourceRegion V V (V x)))).card ≤ K)
    {Cut : Type*} (cells w₂ w₃ : Cut → Set M)
    (small : ∀ c, ∃ x, cells c ⊆ V x ∧ w₂ c ⊆ V x ∧ w₃ c ⊆ V x) :
    ∀ c, (U.occupiedModes
      (returnSourceRegion cells w₂ (returnSourceRegion cells w₃ (cells c)))).card ≤ K := by
  have step (w : Cut → Set M) (fit : ∀ c, ∃ x, cells c ⊆ V x ∧ w c ⊆ V x)
      {A B : Set M} (sub : A ⊆ B) :
      returnSourceRegion cells w A ⊆ returnSourceRegion V V B := by
    rintro y (hy | ⟨c,hc,z,hz,hzc⟩)
    · exact Or.inl (sub hy)
    · obtain ⟨x,here,there⟩ := fit c
      exact Or.inr ⟨x,here hc,z,sub hz,there hzc⟩
  have fit₂ (c) : ∃ x, cells c ⊆ V x ∧ w₂ c ⊆ V x := by
    obtain ⟨x,sub,t,_⟩ := small c
    exact ⟨x,sub,t⟩
  have fit₃ (c) : ∃ x, cells c ⊆ V x ∧ w₃ c ⊆ V x := by
    obtain ⟨x,sub,_,t⟩ := small c
    exact ⟨x,sub,t⟩
  intro c
  obtain ⟨x,sub,_,_⟩ := small c
  have inc := step w₂ fit₂ (step w₃ fit₃ sub)
  refine le_trans (Finset.card_le_card ?_) (bound x)
  intro a ha
  obtain ⟨hu,y,hy,h⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨hu,y,inc hy,h⟩

#print axioms registered_primary_cap_of_subordinate_windows
#print axioms registered_primary_return_windows_of_closed
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M]
  {J S F : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- Charge the first three actual outputs at the sampling width. The
fourth solve is only asked for at the exit width of the same state. -/
theorem physicalPacket_of_split_exit
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F)
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A) (c : «ι» → E n)
    (s : {t : ℝ // 0 < t}) (hs : (s:ℝ) ≤ 1) (g : Reference.Draft.Metric n M)
    (Fstar : M → E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ) (sampling : PhysicalFeedbackParameters n r)
    (p : PhysicalIterationState (n:=n) (M:=M))
    (windows : FeedbackMaterialWindows A κ) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    {C₂ C₃ : Type*} [Fintype C₂] [Fintype C₃]
    (budget : 4*(16:ℝ) ≤ (B.block r).velocityPrice ∧
      4*16+(2:ℝ)^(B.block (r+1)).grade*(10*16^2) ≤ (B.block r).comparisonPrice) :
    let site := reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r sampling p windows
    let m := (B.block (r+1)).grade
    let installed := site.withMaterialPhases phase wave
    let w := p.amplitude^(blockExponent r + 2*(blockExponent r/8192))
    ∀ (primary : PrimaryFeedbackComponents installed m 1 1)
      (second : RegisteredSplitStage (q:=q) j β basis site phase wave r m raw cost
        primary.selected primary.selected primary.selected 0 C₂)
      (third : RegisteredSplitStage (q:=q) j β basis site phase wave r m raw cost
        primary.selected second.output primary.selected 1 C₃) (last : QuarticWeight n M),
      QuarticComponentSolve installed.chart installed.obs 3
        (mixedLowerForcing installed.demand primary.selected.weight second.output.weight third.output.weight 2)
        installed.reference m (Real.sqrt installed.amplitude) installed.σ installed.amplitude w 5 5 {last} →
      PhysicalQuarticPacketSolve A c s hs B.block g Fstar ((s:ℝ)*μ) r (blockExponent r/8192) p := by
  intro site m installed w primary second third last fourth
  refine physicalQuarticPacketSolve_of_two_widths A B c s hs g Fstar smooth μ hμ hμ₁ r sampling p
    windows primary.selected.weight second.output.weight third.output.weight last budget ?_ ?_ ?_ fourth
  · exact primary.componentSolve
  · exact second.solve
  · exact third.solve

#print axioms physicalPacket_of_split_exit
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

private theorem registered_floor_box {A J : Type*} [Fintype J]
    (I : Finset A) (tag : A → J) (index : A → Fin n → ℤ)
    (unique : Injective (fun a ↦ (tag a, index a)))
    (coordinate : J → Fin n → ℝ) {R : ℝ} (hr : 0 ≤ R)
    (bound : ∀ a ∈ I, ∀ j, |coordinate (tag a) j - (index a j : ℝ)| ≤ R) :
    (I.card : ℝ) ≤ Fintype.card J * (2 * R + 1) ^ n := by
  classical
  let gap (a : ↥I) (j : Fin n) := ⌊coordinate (tag a.val) j + R⌋ - index a.val j
  have rangeGap (a : ↥I) (j) : 0 ≤ gap a j ∧ (gap a j).toNat ≤ ⌊2*R⌋₊ := by
    obtain ⟨lo,hi⟩ := abs_le.mp (bound a.val a.property j)
    have nonneg : 0 ≤ gap a j := sub_nonneg.mpr (Int.le_floor.mpr (by linarith only [lo]))
    refine ⟨nonneg, Nat.le_floor ?_⟩
    have castGap : ((gap a j).toNat : ℝ) = (gap a j : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun t : ℤ ↦ (t : ℝ)) (Int.toNat_of_nonneg nonneg)
    rw [castGap]
    dsimp only [gap]
    rw [Int.cast_sub]
    linarith only [hi,Int.floor_le (coordinate (tag a.val) j + R)]
  let address (a : ↥I) : J × (Fin n → Fin (⌊2*R⌋₊+1)) :=
    (tag a.val, fun j ↦ ⟨(gap a j).toNat,Nat.lt_succ_of_le (rangeGap a j).2⟩)
  have inj : Injective address := by
    intro a b eq
    have tags : tag a.val = tag b.val := congrArg Prod.fst eq
    apply Subtype.ext
    apply unique
    apply Prod.ext tags
    funext j
    have x : (gap a j).toNat = (gap b j).toNat :=
      congrArg (fun p : J × (Fin n → Fin (⌊2*R⌋₊+1)) ↦ (p.2 j).val) eq
    have same : gap a j = gap b j := by
      have p := (rangeGap a j).1
      have q := (rangeGap b j).1
      omega
    dsimp only [gap] at same
    rw [tags] at same
    change index a.val j = index b.val j
    omega
  have count : I.card ≤ Fintype.card J * (⌊2*R⌋₊+1)^n := by
    simpa using
      Fintype.card_le_of_injective address inj
  have cast : (I.card:ℝ) ≤ Fintype.card J * ((⌊2*R⌋₊:ℝ)+1)^n := by exact_mod_cast count
  exact cast.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add (Nat.floor_le (by positivity : 0 ≤ 2*R)) le_rfl) n) (Nat.cast_nonneg _))

private theorem registered_floor_site_count {A Room : Type*} [Fintype Room]
    (S : Finset A) (kept : Finset Room) (room : A → Room) (sheet angle : A → ℕ)
    (index : A → Fin n → ℤ)
    (unique : Injective (fun a => (room a, sheet a, angle a, index a)))
    (rooms sheets angles : ℕ) (size : kept.card ≤ rooms)
    (active : ∀ a ∈ S, room a ∈ kept)
    (hs : ∀ a ∈ S, sheet a < sheets) (ha : ∀ a ∈ S, angle a < angles)
    (coord : Room → Fin n → ℝ) {radius : ℝ} (hr : 0 ≤ radius)
    («near» : ∀ a ∈ S, ∀ k, |coord (room a) k - (index a k : ℝ)| ≤ radius) :
    (S.card : ℝ) ≤ ((rooms * sheets * angles : ℕ) : ℝ) * (2 * radius + 1)^n := by
  classical
  let tag (a : ↥S) : ↥kept × Fin sheets × Fin angles :=
    (⟨room a.val, active a.val a.property⟩, ⟨sheet a.val, hs a.val a.property⟩,
      ⟨angle a.val, ha a.val a.property⟩)
  have inj : Injective (fun a : ↥S => (tag a, index a.val)) := by
    intro a b e
    apply Subtype.ext
    apply unique
    exact Prod.ext (congrArg (fun p => p.1.1.val) e)
      (Prod.ext (congrArg (fun p => p.1.2.1.val) e)
        (Prod.ext (congrArg (fun p => p.1.2.2.val) e)
          (congrArg (fun p : (↥kept × Fin sheets × Fin angles) × (Fin n → ℤ) ↦ p.2) e)))
  let J := ↥kept × Fin sheets × Fin angles
  have counted := registered_floor_box (Finset.univ : Finset ↥S)
    tag (fun a => index a.val) inj (fun a : J => coord a.1.val) hr
    (fun a _ k => «near» a.val a.property k)
  have cap : Fintype.card J ≤ rooms * sheets * angles := by
    simpa [J, Nat.mul_assoc] using Nat.mul_le_mul_right angles (Nat.mul_le_mul_right sheets size)
  rw [Finset.card_univ, Fintype.card_coe] at counted
  exact counted.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (by positivity))

/-- A one-mesh expansion fits the original coefficient 9^n. Keep only
the contributing room, sheet and angular tags. -/
theorem MixedPrimaryCover.occupied_price_on_trimmed_region
    {L : Site} {U : Weight} (cover : MixedPrimaryCover L U) {J : Type*} [Fintype J]
    (B : Set M) (tag : Fin U.weight.count → J) (origin center : J → X)
    (mesh : J → {s : ℝ // 0 < s}) (index : Fin U.weight.count → Fin n → ℤ)
    (sheet angle : Fin U.weight.count → ℕ)
    (unique : Injective (fun a ↦ (tag a,sheet a,angle a,index a)))
    (kept : Finset J) (rooms sheets angles : ℕ) (size : kept.card ≤ rooms)
    (active : ∀ a, ∀ y ∈ cover.body a, (L.chart (cover.source a)).symm y ∈ B → tag a ∈ kept)
    (hs : ∀ a, sheet a < sheets) (ha : ∀ a, angle a < angles)
    (β : ℝ) (hβ : 0 ≤ β)
    (halo : ∀ a, ∀ y ∈ cover.body a, ∀ j,
      |(y - nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)) j| ≤
        (mesh (tag a) : ℝ) * (3*L.amplitude^(-(β+β))))
    (spread : ∀ a, ∀ y ∈ cover.body a, (L.chart (cover.source a)).symm y ∈ B →
      ∀ j, |(center (tag a) - y) j| ≤ (mesh (tag a) : ℝ) * 1) :
    let rate := primaryGridCountRate n (rooms*sheets*angles) 2 2
    ((U.occupiedModes B).card:ℝ) ≤
      (rate.coefficient:ℝ)*L.amplitude^(-((rate.loss*⟨β,hβ⟩:ℝ≥0):ℝ)) := by
  intro rate
  let T := L.amplitude^(-(β+β))
  have ht : 1 ≤ T := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge L.positive L.small
      (show -(β+β) ≤ (0:ℝ) by linarith)
  let coord (j : J) : Fin n → ℝ := ((mesh j:ℝ)⁻¹ • (center j - origin j))
  have keeps (a) (ha₀ : a ∈ U.occupiedModes B) : tag a ∈ kept := by
    obtain ⟨_,x,hx,used⟩ := Finset.mem_filter.mp ha₀
    have incl : x ∈ (L.chart (cover.source a)).symm '' cover.body a :=
      used.elim (fun h ↦ cover.realBody a h) (fun h ↦ cover.imagBody a h)
    obtain ⟨y,hy,rfl⟩ := incl
    exact active a y hy hx
  have close (a) (ha₀ : a ∈ U.occupiedModes B) :
      ∀ j, |coord (tag a) j - (index a j:ℝ)| ≤ 3*T+1 := by
    obtain ⟨_,x,hx,used⟩ := Finset.mem_filter.mp ha₀
    have bodyHit : x ∈ (L.chart (cover.source a)).symm '' cover.body a :=
      used.elim (fun h ↦ cover.realBody a h) (fun h ↦ cover.imagBody a h)
    obtain ⟨y,hy,rfl⟩ := bodyHit
    apply primaryGrid_coordinate_bound (origin (tag a)) (center (tag a)) (mesh (tag a)) (index a)
    intro j
    let site := nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)
    have split : center (tag a) - site = (y - site) + (center (tag a) - y) := by abel
    change |(center (tag a) - site) j| ≤ _
    rw [split,PiLp.add_apply,mul_add]
    exact (abs_add_le _ _).trans (add_le_add (halo a y hy j) (spread a y hy hx j))
  have paid := registered_floor_site_count (U.occupiedModes B) kept tag sheet angle index unique
    rooms sheets angles size keeps (fun a _ ↦ hs a) (fun a _ ↦ ha a)
    coord (radius:=3*T+1) (by linarith only [ht]) close
  calc
    _ ≤ ((rooms*sheets*angles:ℕ):ℝ)*(2*(3*T+1)+1)^n := paid
    _ ≤ ((rooms*sheets*angles:ℕ):ℝ)*(9*T)^n := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [ht])
        (by linarith only [ht] : 2*(3*T+1)+1 ≤ 9*T) n) (Nat.cast_nonneg _)
    _ = _ := registered_primary_count_price (n:=n) L.positive hβ (rooms*sheets*angles)

#print axioms MixedPrimaryCover.occupied_price_on_trimmed_region
end CriticalEmbedding.Convergence
end

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open scoped BigOperators ContDiff Topology

variable {κ idx M : Type*} {n N : ℕ} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite κ idx n M
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

/-- Only the derivative errors change. The order zero fees, both position
prices and the complete carrier table stay fixed. -/
def QuarticComponentData.exitPrices (data : QuarticComponentData n idx N)
    (δ w : ℝ) : QuarticComponentData n idx N :=
  { data with
    meanError := fun b z k ↦ (w/δ)^k * data.meanError b z k
    packetError := fun b z k a ↦ (w/δ)^k * data.packetError b z k a }

private theorem exit_native {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ}
    {δ w p : ℝ} {f : M → E (criticalDim n)}
    (hw : 0 < w) (fit : w ≤ δ) (old : NativePacketBound e z m δ f p) :
    NativePacketBound e z m w f p := by
  refine ⟨old.1,?_⟩
  intro j hj
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le fit j) (norm_nonneg _)).trans
    (old.2 j hj)

private def exit_jet {f : X → ℝ} {z : X} {k : ℕ} {δ w p t : ℝ}
    (hw : 0 < w) (hδ : 0 < δ) (old : QuarticComponentJet f z k δ (p*t)) :
    QuarticComponentJet f z k w ((w/δ)^k * p * t) := by
  refine ⟨old.window,old.isOpen,old.mem,old.reg,?_⟩
  have bound := mul_le_mul_of_nonneg_left old.bound (pow_nonneg (div_nonneg hw.le hδ.le) k)
  rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ hδ.ne'] at bound
  rw [mul_assoc ((w/δ)^k) p t]
  exact bound

/-- A single split works at any smaller positive width. The original
measurement need not satisfy a comparison budget at the sampling width. -/
theorem QuarticComponentData.solveOfSplitModes_at_exit [DecidableEq κ]
    (L : Site) (i : Fin 4) (m : ℕ) (w : ℝ) (hw : 0 < w) (fit : w ≤ L.δ)
    (data : QuarticComponentData n idx N) (H : TensorSection (I:=IM) (M:=M))
    (P : QuarticMeanField n M) (modes : Fin N → QuarticModeField n M)
    (label : Fin N → κ →₀ ℤ)
    (mean : data.MeanReady L.chart L.obs H L.reference L.σ L.δ m P)
    (ready : ∀ a, data.ModeReady L.chart L.obs L.reference L.σ L.δ m a (modes a))
    (base : ∀ b z, z ∈ L.obs b →
      (Real.sqrt L.amplitude)^(i.val+1)*data.meanValue b z ≤
        3*(L.amplitude^(((i.val:ℝ)+1)/2-1/40)*L.δ^(-3*(i.val:ℝ)/2)) ∧
      ∀ k ≤ m, (Real.sqrt L.amplitude)^(i.val+1)*
        ((w/L.δ)^k * data.meanError b z k) ≤ 3*L.amplitude^(2+1/8:ℝ))
    (one : quarticModeBill L i m (data.exitPrices L.δ w)
      (fun a ↦ (label a).support.card ≤ 1))
    (many : quarticModeBill L i m (data.exitPrices L.δ w)
      (fun a ↦ 2 ≤ (label a).support.card)) :
    QuarticComponentSolve L.chart L.obs i H L.reference m (Real.sqrt L.amplitude)
      L.σ L.amplitude w 5 5 {QuarticWeight.fromComponents data.wavelength P modes} := by
  let prices := data.exitPrices L.δ w
  have hδ : 0 < L.δ := hw.trans_le fit
  have split (f : Fin N → ℝ) {a t r : ℝ} (zero : t*a ≤ 3*r)
      (small : t*(∑ j with (label j).support.card ≤ 1, f j) ≤ r)
      (large : t*(∑ j with 2 ≤ (label j).support.card, f j) ≤ r) :
      t*(a+∑ j, f j) ≤ 5*r := by
    have eq : (Finset.univ.filter fun j ↦ ¬ (label j).support.card ≤ 1) =
        (Finset.univ.filter fun j ↦ 2 ≤ (label j).support.card) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      omega
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j ↦ (label j).support.card ≤ 1) f,eq,mul_add,mul_add]
    linarith only [zero,small,large]
  refine ⟨N,prices,{P},fun _ a ↦ {modes a},?_,?_,?_,⟨P,rfl,?_⟩,?_⟩
  · rintro W ⟨P',hp,V',hv,eq⟩
    have ep : P' = P := hp
    have ev : V' = modes := funext fun a ↦ hv a
    subst P' V'
    exact eq
  · intro b z hz
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have fee : L.δ^(-3*(i.val:ℝ)/2) ≤ w^(-3*(i.val:ℝ)/2) := by
      rw [neg_mul,neg_div,Real.rpow_neg hw.le,Real.rpow_neg hδ.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hw _) (Real.rpow_le_rpow hw.le fit (by positivity))
    exact (split (prices.packetValue b z) (base b z hz).1 (one b z hz).1 (many b z hz).1).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left fee (Real.rpow_nonneg L.positive.le _)) (by norm_num))
  · intro b z hz k hk
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact split (prices.packetError b z k) ((base b z hz).2 k hk)
      ((one b z hz).2 k hk) ((many b z hz).2 k hk)
  · intro b z hz
    refine ⟨exit_native hw fit (mean b z hz).1,?_⟩
    intro k hk u v
    obtain ⟨jet⟩ := (mean b z hz).2 k hk u v
    exact ⟨exit_jet hw hδ jet⟩
  · intro _ _ _ a
    refine ⟨modes a,rfl,?_⟩
    intro b z hz
    refine ⟨exit_native hw fit (ready a b z hz).1,?_⟩
    intro k hk u v
    obtain ⟨g⟩ := (ready a b z hz).2 k hk u v
    exact ⟨⟨g.transport,exit_jet hw hδ g.jet,g.nonzero,g.demodulated⟩⟩

#print axioms QuarticComponentData.solveOfSplitModes_at_exit

variable [DecidableEq κ]
namespace RegisteredGridSpectrum

variable {Cut : Type*} [Fintype Cut] {U V Z : MixedPhysicalWeight κ n M}
  (site : MixedPhysicalSite κ idx n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
local notation "live" => site.withMaterialPhases phase wave
variable (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z 2 Cut)

/-- Cross and self are still measured on the installed sampling chart.
The smaller width enters only the comparison part of the three bills. -/
theorem solve_terminal_blocks_at_exit {m : ℕ} (w : ℝ) (hw : 0 < w) (fit : w ≤ site.δ)
    (data : QuarticComponentData n idx G.count)
    (read : ∀ a, G.reads data a) (modes : Fin G.count → QuarticModeField n M) (P : Fin 2 → QuarticMeanField n M)
    (value : ∀ b z, z ∈ site.obs b →
      meanObservationPrice ((finiteNormalMean Finset.univ P).field ∘ ((site.chart b).symm : X → M))
        z m site.δ ≤ data.meanValue b z)
    (blocks : ∀ b z, z ∈ site.obs b → ∀ k ≤ m, ∀ u v : X, ∃ cross self : ℝ,
      cross + self ≤ data.meanError b z k * (‖u‖*‖v‖) ∧
      Nonempty (QuarticComponentJet (fun y ↦
        (mixedChartLift live U Z Z 1).formalMean b (site.chart b) u v y -
          quarticPacketComponent (site.chart b) u v
            (linearStrain (I:=IM) site.σ site.reference (P 0).field) y) z k site.δ cross) ∧
      Nonempty (QuarticComponentJet (fun y ↦
        (mixedChartLift live V V V 0).formalMean b (site.chart b) u v y -
          quarticPacketComponent (site.chart b) u v site.demand.val y -
          quarticPacketComponent (site.chart b) u v
            (linearStrain (I:=IM) site.σ site.reference (P 1).field) y) z k site.δ self))
    (base : ∀ b z, z ∈ site.obs b →
      (Real.sqrt site.amplitude)^((3 : Fin 4).val+1)*data.meanValue b z ≤
        3*(site.amplitude^((((3 : Fin 4).val:ℝ)+1)/2-1/40)*site.δ^(-3*((3 : Fin 4).val:ℝ)/2)) ∧
      ∀ k ≤ m, (Real.sqrt site.amplitude)^((3 : Fin 4).val+1)*((w/site.δ)^k * data.meanError b z k) ≤
        3*site.amplitude^(2+1/8:ℝ))
    (single : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      data.ModeReady site.chart site.obs site.reference site.σ site.δ m a (modes a))
    (mixed : ∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
      data.ModeReady site.chart site.obs site.reference site.σ site.δ m a (modes a))
    (one : quarticModeBill (live) 3 m (data.exitPrices site.δ w)
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (many : quarticModeBill (live) 3 m (data.exitPrices site.δ w)
      (fun a ↦ 2 ≤ (mixedGridLabel G.labels a).support.card)) :
    QuarticComponentSolve site.chart site.obs 3
      (mixedLowerForcing site.demand U.weight V.weight Z.weight 2)
      site.reference m (Real.sqrt site.amplitude) site.σ site.amplitude w 5 5
      {QuarticWeight.fromComponents data.wavelength (finiteNormalMean Finset.univ P) modes} := by
  let Y₄ := QuarticWeight.fromComponents data.wavelength (finiteNormalMean Finset.univ P) modes
  have ready := fourth_meanReady_of_zero_blocks site phase wave G data read Y₄ P value blocks
  refine QuarticComponentData.solveOfSplitModes_at_exit (live) 3 m w hw fit data
    (mixedLowerForcing site.demand U.weight V.weight Z.weight 2) (finiteNormalMean Finset.univ P)
    modes (mixedGridLabel G.labels) ready ?_ base one many
  intro a
  by_cases small : (mixedGridLabel G.labels a).support.card ≤ 1
  · exact single a small
  · exact mixed a (by omega)

#print axioms solve_terminal_blocks_at_exit

/-- Trimming inactive cells and rescaling the derivative prices commute.
The same observations and the same active sets pay for every order. -/
private theorem windowBill_exit_of_bill {L : Site} {i : Fin 3}
    (A : RegisteredGridSpectrum L U V Z i Cut)
    (data : QuarticComponentData n idx A.count) (W : Cut → Set M) (w : ℝ)
    (m : ℕ) (keep : Fin A.count → Prop) [DecidablePred keep]
    (bill : quarticModeBill L i.succ m (A.windowPrices (data.exitPrices L.δ w) W) keep) :
    quarticModeBill L i.succ m ((A.windowPrices data W).exitPrices L.δ w) keep := by
  intro b z hz
  refine ⟨(bill b z hz).1,?_⟩
  intro k hk
  have eq : ((A.windowPrices data W).exitPrices L.δ w).packetError b z k =
      (A.windowPrices (data.exitPrices L.δ w) W).packetError b z k := by
    classical
    funext a
    by_cases hit : (L.chart b).symm z ∈ W (mixedGridCell A.labels a)
    · simp only [QuarticComponentData.exitPrices,windowPrices,if_pos hit]
    · simp only [QuarticComponentData.exitPrices,windowPrices,if_neg hit,mul_zero]
  rw [eq]
  exact (bill b z hz).2 k hk

theorem windowBill_at_exit {L : Site} {i : Fin 3}
    (A : RegisteredGridSpectrum L U V Z i Cut)
    (data : QuarticComponentData n idx A.count) (W : Cut → Set M) (w : ℝ)
    (m : ℕ) (keep : Fin A.count → Prop) [DecidablePred keep]
    (paid : A.windowEstimates (data.exitPrices L.δ w) W m keep) :
    quarticModeBill L i.succ m ((A.windowPrices data W).exitPrices L.δ w) keep := by
  exact windowBill_exit_of_bill A data W w m keep (A.windowBill (data.exitPrices L.δ w) W m keep paid)

theorem harmonicWindowBill_at_exit {L : Site} {i : Fin 3}
    (A : RegisteredGridSpectrum L U V Z i Cut)
    (data : QuarticComponentData n idx A.count) (W : Cut → Set M) (w : ℝ)
    (m : ℕ) (paid : A.linearWindowEstimates (data.exitPrices L.δ w) W m 8
      (fun a ↦ (mixedGridLabel A.labels a).support.card ≤ 1)) :
    quarticModeBill L i.succ m ((A.windowPrices data W).exitPrices L.δ w)
      (fun a ↦ (mixedGridLabel A.labels a).support.card ≤ 1) :=
  windowBill_exit_of_bill A data W w m (fun a ↦ (mixedGridLabel A.labels a).support.card ≤ 1)
    (A.harmonicWindowBill (data.exitPrices L.δ w) W m paid)

#print axioms harmonicWindowBill_at_exit
#print axioms windowBill_at_exit
end RegisteredGridSpectrum

/-- The exact gain on a reached state. The zeroth order never receives
a discount, even when the two derivative widths are strictly different. -/
theorem registered_exit_width_gain {r : ℕ} (sampling : PhysicalFeedbackParameters n r)
    {h : ℝ} (hp : 0 < h) (small : h ≤ 1) :
    let δ := h^(blockExponent r + 2*sampling.β)
    let w := h^(blockExponent r + 2*(blockExponent r/8192))
    0 < w ∧ w ≤ δ ∧ ∀ k : ℕ, (w/δ)^k =
      h^(2*(blockExponent r/8192 - sampling.β)*(k:ℝ)) := by
  intro δ w
  have positive : 0 < δ := Real.rpow_pos_of_pos hp _
  have fit : w ≤ δ := Real.rpow_le_rpow_of_exponent_ge hp small
    (by linarith only [sampling.fine_width])
  refine ⟨Real.rpow_pos_of_pos hp _,fit,?_⟩
  intro k
  have ratio : w/δ = h^(2*(blockExponent r/8192 - sampling.β)) := by
    apply (div_eq_iff positive.ne').mpr
    dsimp only [δ,w]
    rw [← Real.rpow_add hp]
    congr 1
    ring
  rw [ratio,Real.rpow_mul_natCast hp.le]

#print axioms registered_exit_width_gain
end CriticalEmbedding.Convergence
end


noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M]
  {J S F : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

theorem feedbackComponents_of_terminal_solve
  (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)
  (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
  (r m : ℕ) (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    {C₂ C₃ : Type*} [Fintype C₂] [Fintype C₃]
    (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m 1 1)
    (second : RegisteredSplitStage (q:=q) j β basis site phase wave r m raw cost
      primary.selected primary.selected primary.selected 0 C₂)
    (third : RegisteredSplitStage (q:=q) j β basis site phase wave r m raw cost
      primary.selected second.output primary.selected 1 C₃)
    (last : QuarticWeight n M)
    (fourth : QuarticComponentSolve (site.withMaterialPhases phase wave).chart
      (site.withMaterialPhases phase wave).obs 3
      (mixedLowerForcing (site.withMaterialPhases phase wave).demand primary.selected.weight
        second.output.weight third.output.weight 2)
      (site.withMaterialPhases phase wave).reference m (Real.sqrt site.amplitude) site.σ
      site.amplitude site.δ 5 5 {last}) :
    ∃ parts : FeedbackComponentWeights (site.withMaterialPhases phase wave) m (fun _ ↦ 5) (fun _ ↦ 5),
      parts.weights = ![primary.selected.weight,second.output.weight,third.output.weight,last] := by
  have width : 0 ≤ (site.withMaterialPhases phase wave).δ := Real.rpow_nonneg site.positive.le _
  have initial : (1:ℝ) ≤ ((5:ℝ≥0):ℝ) := by norm_num
  have rest : (5:ℝ) ≤ ((5:ℝ≥0):ℝ) := by norm_num
  apply feedbackComponents_of_fixed_weights
  intro i
  fin_cases i
  · exact quarticComponentSolve_retain_field primary.componentSolve le_rfl site.positive.le width initial initial rfl
  · exact quarticComponentSolve_retain_field second.solve le_rfl site.positive.le width rest rest rfl
  · exact quarticComponentSolve_retain_field third.solve le_rfl site.positive.le width rest rest rfl
  · exact fourth

#print axioms feedbackComponents_of_terminal_solve
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M

/-- Replace the local witness of a primary receipt by the floor of
the announced price. Both counts still use the identical region. -/
theorem MixedPhysicalWeight.primary_floor_caps (U : Weight) (B : Set M) (price : ℝ)
    (paid : ∃ k : ℕ, (k:ℝ) ≤ price ∧ (U.occupiedModes B).card ≤ k ∧
      (U.occupiedLetters B).card ≤ k) :
    (⌊price⌋₊:ℝ) ≤ price ∧ (U.occupiedModes B).card ≤ ⌊price⌋₊ ∧
      (U.occupiedLetters B).card ≤ ⌊price⌋₊ := by
  obtain ⟨k,cost,modes,letters⟩ := paid
  have fit : k ≤ ⌊price⌋₊ := Nat.le_floor cost
  exact ⟨Nat.floor_le ((Nat.cast_nonneg k).trans cost),modes.trans fit,letters.trans fit⟩

namespace RegisteredGridSpectrum
/-- A price on the twice enlarged primary regions gives a single
integer budget for the active cells and a real bound for the bill.
An empty set of cells requires no assumption on the sign of the price. -/
theorem count_from_primary_real [Fintype Cut]
    {L : Site} {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut) (cover : MixedPrimaryCover L U)
    (room w₂ w₃ : Cut → Set M)
    (second : 1 ≤ i.val → V.carriedByRooms w₂ (fun c ↦ U.occupiedLetters (room c)))
    (third : 2 ≤ i.val → Z.carriedByRooms w₃ (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c)))
    (source : ∀ c, G.palette c ⊆ occupiedFeedbackPalette U V Z i (room c))
    (slots : Finset (Fin G.count)) (cells : Finset Cut)
    (used : ∀ a ∈ slots, mixedGridCell G.labels a ∈ cells) (price : ℝ)
    (cap : ∀ c ∈ cells, ((U.occupiedModes
      (returnSourceRegion room w₂ (returnSourceRegion room w₃ (room c)))).card:ℝ) ≤ price) :
    slots.card ≤ cells.card * (1+2*⌊price⌋₊)^(i.val+2) ∧
    (slots.card:ℝ) ≤ (cells.card:ℝ) * (1+2*price)^(i.val+2) := by
  have bound := G.count_from_primary cover room w₂ w₃ second third source slots cells used
    ⌊price⌋₊ (fun c hc ↦ Nat.le_floor (cap c hc))
  refine ⟨bound,?_⟩
  have cast : (slots.card:ℝ) ≤ (cells.card:ℝ) * (1+2*(⌊price⌋₊:ℝ))^(i.val+2) := by
    exact_mod_cast bound
  refine cast.trans ?_
  by_cases h : cells = ∅
  · simp [h]
  obtain ⟨c,hc⟩ := Finset.nonempty_iff_ne_empty.mpr h
  have hp : 0 ≤ price := (Nat.cast_nonneg _).trans (cap c hc)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.floor_le hp) (by norm_num))) _)
    (Nat.cast_nonneg _)

/-- Consume the per-cell conclusions of the coarse primary purchase.
No common choice of the local integer witnesses is required. -/
theorem count_from_primary_receipts [Fintype Cut]
    {L : Site} {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut) (cover : MixedPrimaryCover L U)
    (room w₂ w₃ : Cut → Set M)
    (second : 1 ≤ i.val → V.carriedByRooms w₂ (fun c ↦ U.occupiedLetters (room c)))
    (third : 2 ≤ i.val → Z.carriedByRooms w₃ (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c)))
    (source : ∀ c, G.palette c ⊆ occupiedFeedbackPalette U V Z i (room c))
    (slots : Finset (Fin G.count)) (cells : Finset Cut)
    (used : ∀ a ∈ slots, mixedGridCell G.labels a ∈ cells) (price : ℝ)
    (paid : ∀ c ∈ cells,
      let B := returnSourceRegion room w₂ (returnSourceRegion room w₃ (room c))
      ∃ k : ℕ, (k:ℝ) ≤ price ∧ (U.occupiedModes B).card ≤ k ∧ (U.occupiedLetters B).card ≤ k) :
    (∀ c ∈ cells,
      let B := returnSourceRegion room w₂ (returnSourceRegion room w₃ (room c))
      (⌊price⌋₊:ℝ) ≤ price ∧ (U.occupiedModes B).card ≤ ⌊price⌋₊ ∧
        (U.occupiedLetters B).card ≤ ⌊price⌋₊) ∧
    slots.card ≤ cells.card * (1+2*⌊price⌋₊)^(i.val+2) ∧
    (slots.card:ℝ) ≤ (cells.card:ℝ) * (1+2*price)^(i.val+2) := by
  have common (c : Cut) (hc : c ∈ cells) := U.primary_floor_caps
    (returnSourceRegion room w₂ (returnSourceRegion room w₃ (room c))) price (paid c hc)
  refine ⟨common,G.count_from_primary_real cover room w₂ w₃ second third source slots cells used price ?_⟩
  intro c hc
  obtain ⟨cost,modes,_⟩ := common c hc
  exact (Nat.cast_le.mpr modes).trans cost

#print axioms count_from_primary_real
#print axioms count_from_primary_receipts
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "IM" => 𝓘(ℝ,E n)
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

namespace RegisteredGridSpectrum

/-- A room can extend beyond the actual cutoff support. Only its
occupied letters, for the weights used at this order, are needed. -/
theorem on_rooms_palette_subset (L : Site) (U V Z : Weight) (i : Fin 3)
    (first : U.hasLetterOrder 1) (second : 1 ≤ i.val → V.hasLetterOrder 2)
    (third : 2 ≤ i.val → Z.hasLetterOrder 3)
    (chart : Cut → idx) (part : SmoothPartitionOfUnity Cut IM M univ)
    (inside : ∀ c, tsupport (part c) ⊆ (L.chart (chart c)).source)
    (room : Cut → Set M) (sub : ∀ c, tsupport (part c) ⊆ room c) (c : Cut) :
    (on_rooms L U V Z i first second third chart part inside).palette c ⊆
      occupiedFeedbackPalette U V Z i (room c) := by
  have spec := on_rooms_spec L U V Z i first second third chart part inside
  rw [(spec.2.2 c).2]
  have keep (W : Weight) (k : ℕ) :
      (if k ≤ i.val then W.occupiedLetters (tsupport (part c)) else ∅) ⊆
        (if k ≤ i.val then W.occupiedLetters (room c) else ∅) := by
    by_cases h : k ≤ i.val
    · simpa only [if_pos h] using W.occupiedLetters_mono (sub c)
    · simp [h]
  exact Finset.union_subset_union
    (Finset.union_subset_union (U.occupiedLetters_mono (sub c)) (keep V 1)) (keep Z 2)

/-- Placement of both quadratures of the second output suffices to
trace its letters to the primary field in the corresponding room. -/
theorem second_return_carried (L : Site) (U : Weight) (cover : MixedPrimaryCover L U)
    (chart : Cut → idx) (part : SmoothPartitionOfUnity Cut IM M univ)
    (inside : ∀ c, tsupport (part c) ⊆ (L.chart (chart c)).source)
    (room window : Cut → Set M) (sub : ∀ c, tsupport (part c) ⊆ room c) :
    let G := secondPriceGrid L U cover chart part inside
    ∀ (v : Fin G.count → ℝ) (P : QuarticMeanField n M)
      (p : Fin G.count → QuarticModeField n M),
      (∀ a, tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
        window (mixedGridCell G.labels a)) →
      (G.pricedReturn v P p).carriedByRooms window (fun c ↦ U.occupiedLetters (room c)) := by
  intro G v P p placed
  refine G.output_carried v P p window (fun c ↦ U.occupiedLetters (room c)) ?_ placed
  intro c
  simpa [occupiedFeedbackPalette] using
    on_rooms_palette_subset L U U U 0 cover.hasLetterOrder
      (fun h ↦ False.elim (Nat.not_succ_le_self 0 h))
      (fun h ↦ False.elim (Nat.not_succ_le_self 0 ((Nat.le_succ 1).trans h)))
      chart part inside room sub c

/-- The third output uses the primary and the actual second field. -/
theorem third_return_carried (L : Site) (U V : Weight) (cover : MixedPrimaryCover L U)
    (two : V.hasLetterOrder 2)
    (chart : Cut → idx) (part : SmoothPartitionOfUnity Cut IM M univ)
    (inside : ∀ c, tsupport (part c) ⊆ (L.chart (chart c)).source)
    (room window : Cut → Set M) (sub : ∀ c, tsupport (part c) ⊆ room c) :
    let G := thirdPriceGrid L U V cover two chart part inside
    ∀ (w : Fin G.count → ℝ) (Q : QuarticMeanField n M)
      (q : Fin G.count → QuarticModeField n M),
      (∀ a, tsupport (q a).realField ∪ tsupport (q a).imagField ⊆
        window (mixedGridCell G.labels a)) →
      (G.pricedReturn w Q q).carriedByRooms window
        (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c)) := by
  intro G w Q q placed
  refine G.output_carried w Q q window
    (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c)) ?_ placed
  intro c
  simpa [occupiedFeedbackPalette] using
    on_rooms_palette_subset L U V U 1 cover.hasLetterOrder (fun _ ↦ two)
      (fun h ↦ False.elim (Nat.not_succ_le_self 1 h)) chart part inside room sub c

/-- One primary price controls every active selection of the fourth
spectrum. Use the very windows in which the two returns were placed. -/
theorem fourth_count_of_placed_returns (L : Site) (U : Weight) (cover : MixedPrimaryCover L U)
    (chart : Cut → idx) (part : SmoothPartitionOfUnity Cut IM M univ)
    (inside : ∀ c, tsupport (part c) ⊆ (L.chart (chart c)).source)
    (room w₂ w₃ : Cut → Set M) (sub : ∀ c, tsupport (part c) ⊆ room c)
    (price : ℝ) (cap : ∀ c, ((U.occupiedModes
      (returnSourceRegion room w₂ (returnSourceRegion room w₃ (room c)))).card:ℝ) ≤ price) :
    ∀ (v : Fin (secondPriceGrid L U cover chart part inside).count → ℝ) (P : QuarticMeanField n M)
      (p : Fin (secondPriceGrid L U cover chart part inside).count → QuarticModeField n M),
      (∀ a, tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
        w₂ (mixedGridCell (secondPriceGrid L U cover chart part inside).labels a)) →
      ∀ (w : Fin (thirdPriceGrid L U ((secondPriceGrid L U cover chart part inside).pricedReturn v P p) cover ((secondPriceGrid L U cover chart part inside).hasLetterOrder v P p) chart part inside).count → ℝ) (Q : QuarticMeanField n M)
        (q : Fin (thirdPriceGrid L U ((secondPriceGrid L U cover chart part inside).pricedReturn v P p) cover ((secondPriceGrid L U cover chart part inside).hasLetterOrder v P p) chart part inside).count → QuarticModeField n M),
        (∀ a, tsupport (q a).realField ∪ tsupport (q a).imagField ⊆
          w₃ (mixedGridCell (thirdPriceGrid L U ((secondPriceGrid L U cover chart part inside).pricedReturn v P p) cover ((secondPriceGrid L U cover chart part inside).hasLetterOrder v P p) chart part inside).labels a)) →
        ∀ (slots : Finset (Fin (fourthPriceGrid L U ((secondPriceGrid L U cover chart part inside).pricedReturn v P p) ((thirdPriceGrid L U ((secondPriceGrid L U cover chart part inside).pricedReturn v P p) cover ((secondPriceGrid L U cover chart part inside).hasLetterOrder v P p) chart part inside).pricedReturn w Q q) cover ((secondPriceGrid L U cover chart part inside).hasLetterOrder v P p) ((thirdPriceGrid L U ((secondPriceGrid L U cover chart part inside).pricedReturn v P p) cover ((secondPriceGrid L U cover chart part inside).hasLetterOrder v P p) chart part inside).hasLetterOrder w Q q) chart part inside).count)) (cells : Finset Cut),
          (∀ a ∈ slots, mixedGridCell (fourthPriceGrid L U ((secondPriceGrid L U cover chart part inside).pricedReturn v P p) ((thirdPriceGrid L U ((secondPriceGrid L U cover chart part inside).pricedReturn v P p) cover ((secondPriceGrid L U cover chart part inside).hasLetterOrder v P p) chart part inside).pricedReturn w Q q) cover ((secondPriceGrid L U cover chart part inside).hasLetterOrder v P p) ((thirdPriceGrid L U ((secondPriceGrid L U cover chart part inside).pricedReturn v P p) cover ((secondPriceGrid L U cover chart part inside).hasLetterOrder v P p) chart part inside).hasLetterOrder w Q q) chart part inside).labels a ∈ cells) →
          slots.card ≤ cells.card * (1+2*⌊price⌋₊)^4 ∧
          (slots.card:ℝ) ≤ (cells.card:ℝ) * (1+2*price)^4 := by
  intro v P p placed₂ w Q q placed₃ slots cells used
  let G₂ := secondPriceGrid L U cover chart part inside
  let V := G₂.pricedReturn v P p
  let G₃ := thirdPriceGrid L U V cover (G₂.hasLetterOrder v P p) chart part inside
  let Z := G₃.pricedReturn w Q q
  let G₄ := fourthPriceGrid L U V Z cover (G₂.hasLetterOrder v P p) (G₃.hasLetterOrder w Q q) chart part inside
  have second := second_return_carried L U cover chart part inside room w₂ sub v P p placed₂
  have third := third_return_carried L U V cover (G₂.hasLetterOrder v P p)
    chart part inside room w₃ sub w Q q placed₃
  exact G₄.count_from_primary_real cover room w₂ w₃ (fun _ ↦ second) (fun _ ↦ third)
    (on_rooms_palette_subset L U V Z 2 cover.hasLetterOrder
      (fun _ ↦ G₂.hasLetterOrder v P p) (fun _ ↦ G₃.hasLetterOrder w Q q)
      chart part inside room sub)
    slots cells used price (fun c _ ↦ cap c)

#print axioms on_rooms_palette_subset
#print axioms second_return_carried
#print axioms third_return_carried
#print axioms fourth_count_of_placed_returns
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end


noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

variable {κ idx S F Cut M : Type*} {n q : ℕ} [DecidableEq κ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Word" => MixedIntegerWord κ idx S F n q
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M

/-- Both quadratures of the purchased mixed word use the same folded
body. The mask may include a further cutoff inside the partition. -/
theorem registered_paid_folded_partition
    (word : {d : Word // 2 ≤ d.label.support.card})
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (L : Site) (U V Z : Weight) (i : Fin 3)
    (part : SmoothPartitionOfUnity Cut IM M univ) (c : Cut)
    (mask : X → ℝ)
    (vanishes : ∀ y ∈ word.val.domain,
      part c ((L.chart word.val.source).symm y) = 0 → mask y = 0)
    (m depth : ℕ) (C K : ℝ) :
    let W := word.val.withFoldedSource j L U V Z i mask
    let e := L.chart W.source
    ∀ (op : IsOpen W.domain) (domain : W.domain ⊆ e.target)
      (inside : W.body ⊆ e.target)
      (paid : W.sourcePlaced j e L.G m depth L.slope L.amplitude C K),
      let piece := W.purchasedPiece j e L.G m depth L.slope L.amplitude C K op domain paid
      tsupport piece.paid.mode.realField ∪ tsupport piece.paid.mode.imagField ⊆
        tsupport (part c) := by
  intro W e op domain inside paid piece
  have folded : e.symm '' W.body ⊆ tsupport (part c) :=
    mixedFoldedBody_subset_partition word.val j L U V Z i part c mask vanishes inside
  have held : tsupport piece.paid.mode.realField ∪ tsupport piece.paid.mode.imagField ⊆
      e.symm '' W.body :=
    Set.union_subset piece.paid.realSupport piece.paid.imagSupport
  exact held.trans folded

/-- Use the selected grid cell itself as the mask. The slot must be
mixed, and the word must have its actual label and source chart. -/
theorem RegisteredGridSpectrum.paid_mixed_partition [Fintype Cut]
    {L : Site} {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut) (a : Fin G.count)
    (mixed : 2 ≤ (mixedGridLabel G.labels a).support.card)
    (word : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (named : word.label = mixedGridLabel G.labels a)
    (source : word.source = G.origin (mixedGridCell G.labels a))
    (m depth : ℕ) (C K : ℝ) :
    let c := mixedGridCell G.labels a
    let mask := fun y => G.partition c ((L.chart (G.origin c)).symm y)
    let W := word.withFoldedSource j L U V Z i mask
    let e := L.chart W.source
    ∀ (op : IsOpen W.domain) (domain : W.domain ⊆ e.target)
      (inside : W.body ⊆ e.target)
      (paid : W.sourcePlaced j e L.G m depth L.slope L.amplitude C K),
      let piece := W.purchasedPiece j e L.G m depth L.slope L.amplitude C K op domain paid
      tsupport piece.paid.mode.realField ∪ tsupport piece.paid.mode.imagField ⊆
        tsupport (G.partition c) := by
  intro c mask W e op domain inside paid piece
  have many : 2 ≤ word.label.support.card := by rw [named]; exact mixed
  have zero : ∀ y ∈ word.domain, G.partition c ((L.chart word.source).symm y) = 0 →
      mask y = 0 := by
    intro y _ h
    rw [source] at h
    exact h
  exact registered_paid_folded_partition ⟨word,many⟩ j L U V Z i G.partition c mask zero
    m depth C K op domain inside paid

#print axioms registered_paid_folded_partition
#print axioms RegisteredGridSpectrum.paid_mixed_partition
end CriticalEmbedding.Convergence
end


noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

/-- Pay for a displacement of C times the scaled mesh. The spatial
factor stays 9*T in each coordinate, with the enlargement paid in tags. -/
theorem registered_coarse_box_payment {T : ℝ} (ht : 1 ≤ T)
    (C rooms sheets angles : ℕ) :
    ((rooms*sheets*angles:ℕ):ℝ) * (2*(3*T+(C:ℝ)*T)+1)^n ≤
      (((C+1)^n*rooms*sheets*angles:ℕ):ℝ) * (9*T)^n := by
  have tp : 0 < T := zero_lt_one.trans_le ht
  have extra : 0 ≤ (C:ℝ)*T := mul_nonneg (Nat.cast_nonneg _) tp.le
  have width : 2*(3*T+(C:ℝ)*T)+1 ≤ ((C:ℝ)+1)*(9*T) := by
    rw [add_mul,one_mul,mul_left_comm (C:ℝ) (9:ℝ) T]
    linarith only [ht,extra]
  calc
    _ ≤ ((rooms*sheets*angles:ℕ):ℝ) * (((C:ℝ)+1)*(9*T))^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) width n) (Nat.cast_nonneg _)
    _ = _ := by
      rw [mul_pow]
      push_cast
      ring

/-- The enlarged region uses the original loss exponent. Its extra
factor depends only on C and dimension, independently of the amplitude. -/
theorem registered_coarse_box_price {h β : ℝ} (positive : 0 < h) (small : h ≤ 1)
    (hβ : 0 ≤ β) (C rooms sheets angles : ℕ) :
    let T := h^(-(β+β))
    let rate := primaryGridCountRate n ((C+1)^n*rooms*sheets*angles) 2 2
    ((rooms*sheets*angles:ℕ):ℝ) * (2*(3*T+(C:ℝ)*T)+1)^n ≤
      (rate.coefficient:ℝ)*h^(-((rate.loss*⟨β,hβ⟩:ℝ≥0):ℝ)) := by
  intro T rate
  have ht : 1 ≤ T := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge positive small
      (show -(β+β) ≤ (0:ℝ) by linarith only [hβ])
  exact (registered_coarse_box_payment (n:=n) ht C rooms sheets angles).trans_eq
    (registered_primary_count_price (n:=n) positive hβ ((C+1)^n*rooms*sheets*angles))

/-- Count both quadratures in a region seen from a center for each tag.
The original halo and the observation spread are added before rounding. -/
theorem MixedPrimaryCover.occupied_price_on_coarse_region
    {L : Site} {U : Weight} (cover : MixedPrimaryCover L U) {J : Type*} [Fintype J]
    (B : Set M) (tag : Fin U.weight.count → J) (origin center : J → X)
    (mesh : J → {s : ℝ // 0 < s}) (index : Fin U.weight.count → Fin n → ℤ)
    (sheet angle : Fin U.weight.count → ℕ)
    (unique : Injective (fun a ↦ (tag a,sheet a,angle a,index a)))
    (kept : Finset J) (rooms sheets angles : ℕ) (size : kept.card ≤ rooms)
    (active : ∀ a, ∀ y ∈ cover.body a, (L.chart (cover.source a)).symm y ∈ B → tag a ∈ kept)
    (hs : ∀ a, sheet a < sheets) (ha : ∀ a, angle a < angles)
    (β : ℝ) (hβ : 0 ≤ β) (C : ℕ)
    (halo : ∀ a, ∀ y ∈ cover.body a, ∀ j,
      |(y - nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)) j| ≤
        (mesh (tag a) : ℝ) * (3*L.amplitude^(-(β+β))))
    (spread : ∀ a, ∀ y ∈ cover.body a, (L.chart (cover.source a)).symm y ∈ B →
      ∀ j, |(center (tag a) - y) j| ≤ (mesh (tag a) : ℝ) *
        ((C:ℝ)*L.amplitude^(-(β+β)))) :
    let rate := primaryGridCountRate n ((C+1)^n*rooms*sheets*angles) 2 2
    ((U.occupiedModes B).card:ℝ) ≤
      (rate.coefficient:ℝ)*L.amplitude^(-((rate.loss*⟨β,hβ⟩:ℝ≥0):ℝ)) := by
  intro rate
  let T := L.amplitude^(-(β+β))
  have tp : 0 < T := Real.rpow_pos_of_pos L.positive _
  let coord (j : J) : Fin n → ℝ := ((mesh j:ℝ)⁻¹ • (center j - origin j))
  have keeps (a) (ha₀ : a ∈ U.occupiedModes B) : tag a ∈ kept := by
    obtain ⟨_,x,hx,used⟩ := Finset.mem_filter.mp ha₀
    have incl : x ∈ (L.chart (cover.source a)).symm '' cover.body a :=
      used.elim (fun h ↦ cover.realBody a h) (fun h ↦ cover.imagBody a h)
    obtain ⟨y,hy,rfl⟩ := incl
    exact active a y hy hx
  have close (a) (ha₀ : a ∈ U.occupiedModes B) :
      ∀ j, |coord (tag a) j - (index a j:ℝ)| ≤ 3*T+(C:ℝ)*T := by
    obtain ⟨_,x,hx,used⟩ := Finset.mem_filter.mp ha₀
    have bodyHit : x ∈ (L.chart (cover.source a)).symm '' cover.body a :=
      used.elim (fun h ↦ cover.realBody a h) (fun h ↦ cover.imagBody a h)
    obtain ⟨y,hy,rfl⟩ := bodyHit
    apply primaryGrid_coordinate_bound (origin (tag a)) (center (tag a)) (mesh (tag a)) (index a)
    intro j
    let site := nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)
    have split : center (tag a) - site = (y - site) + (center (tag a) - y) := by abel
    change |(center (tag a) - site) j| ≤ _
    rw [split,PiLp.add_apply,mul_add]
    exact (abs_add_le _ _).trans (add_le_add (halo a y hy j) (spread a y hy hx j))
  have paid := registered_floor_site_count (U.occupiedModes B) kept tag sheet angle index unique
    rooms sheets angles size keeps (fun a _ ↦ hs a) (fun a _ ↦ ha a)
    coord (radius:=3*T+(C:ℝ)*T) (by positivity) close
  exact paid.trans (registered_coarse_box_price (n:=n) L.positive L.small hβ C rooms sheets angles)

#print axioms registered_coarse_box_payment
#print axioms registered_coarse_box_price
#print axioms MixedPrimaryCover.occupied_price_on_coarse_region
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {n : ℕ} {M L : Type*} [Fintype L] [DecidableEq L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M
local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
/-- The room inclusion used for counting also gives the body inclusion
for the chart image of the same partition support. -/
theorem registered_physical_body_of_support (site : Site)
    (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ)
    (f : M → ℝ) (sub : tsupport f ⊆ (site.chart o).symm ''
      physicalGridSourceBody site.atlas site.center site.scale origins b o idx) :
    (site.chart o) '' tsupport f ⊆
      physicalGridSourceBody site.atlas site.center site.scale origins b o idx := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,rfl⟩ := sub hx
  rw [(site.chart o).right_inv ((nativeGridPaletteWindow_spec site origins b o idx).2.2 hy).1]
  exact hy

/-- Recover the closed physical source from its chart image. -/
theorem registered_physical_source_closed (site : Site)
    (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ) :
    IsClosed ((site.chart o).symm ''
      physicalGridSourceBody site.atlas site.center site.scale origins b o idx) := by
  let e := site.chart o
  have back (f : M → ℝ) (inside : tsupport f ⊆ e.source) :
      IsClosed (e.symm '' (e '' tsupport f)) := by
    have eq : e.symm '' (e '' tsupport f) = tsupport f := by
      ext x
      constructor
      · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
        rw [e.left_inv (inside hp)]
        exact hp
      · exact fun hx => ⟨e x,⟨x,hx,rfl⟩,e.left_inv (inside hx)⟩
    rw [eq]
    exact isClosed_tsupport _
  apply back
  intro x hx
  exact site.atlas.subordinate o (physicalGridMask_tsupport site.atlas site.center site.scale
    origins b o idx hx)

/-- Outside the material ball the two positions need only vanish wherever
the selected partition function vanishes. The selected word supplies a
point in the original body, so the whole ball is observed in this chart. -/
theorem registered_native_mode_windows (site : Site) {J : Type*} [Fintype J]
    {U V Z : Weight} {i : Fin 3} (G : RegisteredGridSpectrum site U V Z i J)
    (origins : L → X) (b : Pos) (cell : J → Fin n → ℤ)
    (fits : 2*materialGridRadius n b ≤ site.atlas.radius)
    (sub : ∀ c, G.body c ⊆ physicalGridSourceBody site.atlas site.center site.scale
      origins b (G.origin c) (cell c)) (modes : Fin G.count → QuarticModeField n M) :
    let ball := fun c => Metric.closedBall (nativeGridCenter (origins (G.origin c)) b (cell c))
      (materialGridRadius n b)
    let window := fun c => (site.chart (G.origin c)).symm ''
      (nativeGridPaletteWindow site origins b (G.origin c) (cell c) ∪ ball c)
    (∀ a x,
      let c := mixedGridCell G.labels a
      G.partition c x = 0 → x ∉ (site.chart (G.origin c)).symm '' ball c →
        (modes a).realField x = 0 ∧ (modes a).imagField x = 0) →
    ∀ a, tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆
      window (mixedGridCell G.labels a) := by
  intro ball window off a
  let c := mixedGridCell G.labels a
  let o := G.origin c
  let e := site.chart o
  let src := physicalGridSourceBody site.atlas site.center site.scale origins b o (cell c)
  have selected : mixedGridLabel G.labels a ∈ selectedReturnWordSet (G.palette c)
      (i.val+2) (G.body c) (site.forcing U V Z i o) := (mixedGridIndex G.labels a).2.property
  obtain ⟨_,_,_,z,hz,_⟩ := selectedReturnWordSet_spec selected
  have live : src.Nonempty := ⟨z,sub c hz⟩
  have target : ball c ⊆ e.target := fun _ hx =>
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
      (physicalGrid_closedBall_observed site origins b o (cell c) live fits hx)
  have compact : IsCompact (e.symm '' ball c) :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.symm.continuousOn.mono target)
  let K := (e.symm '' src) ∪ (e.symm '' ball c)
  have closed : IsClosed K :=
    (registered_physical_source_closed site origins b o (cell c)).union compact.isClosed
  have inside : K ⊆ window c := by
    rintro _ (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩)
    · exact ⟨y,Or.inl ((nativeGridPaletteWindow_spec site origins b o (cell c)).2.2 hy),rfl⟩
    · exact ⟨y,Or.inr hy,rfl⟩
  have zero (x : M) (hx : x ∉ K) :
      (modes a).realField x = 0 ∧ (modes a).imagField x = 0 := by
    refine off a x ?_ (fun h => hx (Or.inr h))
    by_contra nz
    obtain ⟨seen,hit⟩ := G.carries c x nz
    exact hx (Or.inl ⟨e x,sub c hit,e.left_inv seen⟩)
  apply Set.Subset.trans _ inside
  apply Set.union_subset
  · apply closure_minimal _ closed
    intro x hx
    by_contra absent
    exact hx (zero x absent).1
  · apply closure_minimal _ closed
    intro x hx
    by_contra absent
    exact hx (zero x absent).2

#print axioms registered_physical_body_of_support
#print axioms registered_physical_source_closed
#print axioms registered_native_mode_windows

/-- The normalized grid coordinates have squared norm at most n.
The extra unit in the material radius puts the whole palette in the open ball. -/
theorem registered_palette_inside_material_ball (site : Site)
    (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ) :
    nativeGridPaletteWindow site origins b o idx ⊆
      Metric.ball (nativeGridCenter (origins o) b idx) (materialGridRadius n b) := by
  intro p hp
  let e := site.chart o
  let c := nativeGridCenter (origins o) b idx
  let v := nativeChart e c b (e.symm p)
  have q (j : Fin n) : |v j| ≤ 1 := (hp.2.2 j).le
  have sq : ‖v‖^2 ≤ (n:ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ j : Fin n, ‖v j‖^2 ≤ ∑ _j : Fin n, (1:ℝ)^2 := by
        apply Finset.sum_le_sum
        intro j _
        exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using q j) _
      _ = (n:ℝ) := by simp
  have bound := Real.sqrt_le_sqrt sq
  rw [Real.sqrt_sq (norm_nonneg v)] at bound
  have iden : p-c = (b:ℝ) • v := by
    change p-c=(b:ℝ) • ((b:ℝ)⁻¹ • (e (e.symm p)-c))
    rw [e.right_inv hp.1,smul_smul,mul_inv_cancel₀ b.property.ne',one_smul]
  apply Metric.mem_ball.mpr
  change dist p c < (Real.sqrt (n:ℝ)+1)*(b:ℝ)
  rw [dist_eq_norm,iden,norm_smul,Real.norm_eq_abs,abs_of_pos b.property,
    mul_comm (Real.sqrt (n:ℝ)+1)]
  exact mul_lt_mul_of_pos_left (by linarith only [bound]) b.property

/-- A subordinate partition function has compact support in the solving
chart. The physical source inclusion already places it in the chart source. -/
theorem registered_native_partition_compact (site : Site)
    (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ)
    (f : M → ℝ) (sub : tsupport f ⊆ (site.chart o).symm ''
      physicalGridSourceBody site.atlas site.center site.scale origins b o idx) :
    IsCompact ((site.chart o) '' tsupport f) ∧
    (site.chart o) '' tsupport f ⊆
      Metric.ball (nativeGridCenter (origins o) b idx) (materialGridRadius n b) := by
  have body : physicalGridSourceBody site.atlas site.center site.scale origins b o idx ⊆
      nativeGridPaletteWindow site origins b o idx :=
    (nativeGridPaletteWindow_spec site origins b o idx).2.2
  have visible : tsupport f ⊆ (site.chart o).source := by
    intro p hp
    obtain ⟨y,hy,rfl⟩ := sub hp
    exact (site.chart o).map_target (body hy).1
  have compact : IsCompact (tsupport f) := (isClosed_tsupport f).isCompact
  refine ⟨compact.image_of_continuousOn ((site.chart o).continuousOn.mono visible),?_⟩
  exact (registered_physical_body_of_support site origins b o idx f sub).trans
    (body.trans (registered_palette_inside_material_ball site origins b o idx))

/-- Localize the mask on the actual partition image and put a second
smooth plateau around the resulting source, both in the same open ball. -/
theorem registered_native_double_masks (site : Site)
    (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ)
    (f : M → ℝ) (sub : tsupport f ⊆ (site.chart o).symm ''
      physicalGridSourceBody site.atlas site.center site.scale origins b o idx)
    (mask : X → ℝ) :
    let O := Metric.ball (nativeGridCenter (origins o) b idx) (materialGridRadius n b)
    ContDiffOn ℝ ∞ mask O →
    ∃ source χ : X → ℝ, ContDiff ℝ ∞ source ∧ HasCompactSupport source ∧
      tsupport source ⊆ O ∧ EqOn source mask ((site.chart o) '' tsupport f) ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      ∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ ↦ 1 := by
  intro O smooth
  obtain ⟨compact,inside⟩ := registered_native_partition_compact site origins b o idx f sub
  exact CriticalEmbedding.Convergence.registered_double_masks
    compact Metric.isOpen_ball inside mask smooth

#print axioms registered_palette_inside_material_ball
#print axioms registered_native_partition_compact
#print axioms registered_native_double_masks

/-- Count the fourth spectrum with both returned fields on the original cells. -/
theorem registered_fourth_count_on_physical_grid (site : Site)
    {J : Type*} [Fintype J] (U : Weight) (cover : MixedPrimaryCover site U)
    (origins : L → X) (b : Pos) (chart : J → L) (cell : J → Fin n → ℤ)
    (fits : 2*materialGridRadius n b ≤ site.atlas.radius)
    (part : SmoothPartitionOfUnity J IM M univ)
    (inside : ∀ c, tsupport (part c) ⊆ (site.chart (chart c)).source)
    (price : ℝ) :
    let room := fun j => (site.chart (chart j)).symm ''
      physicalGridSourceBody site.atlas site.center site.scale origins b (chart j) (cell j)
    let ball := fun j => Metric.closedBall (nativeGridCenter (origins (chart j)) b (cell j))
      (materialGridRadius n b)
    let window := fun j => (site.chart (chart j)).symm ''
      (nativeGridPaletteWindow site origins b (chart j) (cell j) ∪ ball j)
    (∀ c, tsupport (part c) ⊆ room c) →
    (∀ c, ((U.occupiedModes
      (returnSourceRegion room window (returnSourceRegion room window (room c)))).card:ℝ) ≤ price) →
    ∀ (v : Fin (RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).count → ℝ) (P : QuarticMeanField n M)
      (p : Fin (RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).count → QuarticModeField n M),
      (∀ a x,
        let c := mixedGridCell (RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).labels a
        part c x = 0 → x ∉ (site.chart (chart c)).symm '' ball c →
          (p a).realField x = 0 ∧ (p a).imagField x = 0) →
      ∀ (w : Fin (RegisteredGridSpectrum.thirdPriceGrid site U ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).hasLetterOrder v P p) chart part inside).count → ℝ) (Q : QuarticMeanField n M)
        (q : Fin (RegisteredGridSpectrum.thirdPriceGrid site U ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).hasLetterOrder v P p) chart part inside).count → QuarticModeField n M),
        (∀ a x,
          let c := mixedGridCell (RegisteredGridSpectrum.thirdPriceGrid site U ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).hasLetterOrder v P p) chart part inside).labels a
          part c x = 0 → x ∉ (site.chart (chart c)).symm '' ball c →
            (q a).realField x = 0 ∧ (q a).imagField x = 0) →
        ∀ (slots : Finset (Fin (RegisteredGridSpectrum.fourthPriceGrid site U ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).pricedReturn v P p) ((RegisteredGridSpectrum.thirdPriceGrid site U ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).hasLetterOrder v P p) chart part inside).pricedReturn w Q q) cover ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).hasLetterOrder v P p) ((RegisteredGridSpectrum.thirdPriceGrid site U ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).hasLetterOrder v P p) chart part inside).hasLetterOrder w Q q) chart part inside).count)) (cells : Finset J),
          (∀ a ∈ slots, mixedGridCell (RegisteredGridSpectrum.fourthPriceGrid site U ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).pricedReturn v P p) ((RegisteredGridSpectrum.thirdPriceGrid site U ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).hasLetterOrder v P p) chart part inside).pricedReturn w Q q) cover ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).hasLetterOrder v P p) ((RegisteredGridSpectrum.thirdPriceGrid site U ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside).hasLetterOrder v P p) chart part inside).hasLetterOrder w Q q) chart part inside).labels a ∈ cells) →
          slots.card ≤ cells.card * (1+2*⌊price⌋₊)^4 ∧
          (slots.card:ℝ) ≤ (cells.card:ℝ) * (1+2*price)^4 := by
  intro room ball window sub cap v P p off₂ w Q q off₃ slots cells used
  let G₂ := RegisteredGridSpectrum.secondPriceGrid site U cover chart part inside
  let V := G₂.pricedReturn v P p
  let G₃ := RegisteredGridSpectrum.thirdPriceGrid site U V cover (G₂.hasLetterOrder v P p) chart part inside
  let Z := G₃.pricedReturn w Q q
  let G₄ := RegisteredGridSpectrum.fourthPriceGrid site U V Z cover (G₂.hasLetterOrder v P p) (G₃.hasLetterOrder w Q q) chart part inside
  have bodySub := fun c => registered_physical_body_of_support site origins b (chart c)
    (cell c) (part c) (sub c)
  have placed₂ := registered_native_mode_windows site G₂ origins b cell fits bodySub p off₂
  have placed₃ := registered_native_mode_windows site G₃ origins b cell fits bodySub q off₃
  exact RegisteredGridSpectrum.fourth_count_of_placed_returns site U cover chart part inside
    room window window sub price cap v P p placed₂ w Q q placed₃ slots cells used

#print axioms registered_fourth_count_on_physical_grid

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "Pos" => {t : ℝ // 0 < t}

/-- A fixed compact smooth function pays for all its centered rescalings.
The order zero estimate is included, even outside the original support. -/
private theorem registered_plateau_rescaling {n : ℕ} (N : ℕ)
    (f : CriticalEmbedding.E n → ℝ) (reg : ContDiff ℝ ∞ f) (cc : HasCompactSupport f) :
    ∃ C : ℝ≥0, ∀ (x₀ : CriticalEmbedding.E n) (b : Pos),
      ForcingJet N b univ univ (fun y ↦ f (x₀+(b:ℝ)⁻¹ • y)) C := by
  have compact : IsCompact (tsupport f) := cc
  obtain ⟨cost,nn,jet⟩ := GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
    compact isOpen_univ (Set.subset_univ _) f reg.contDiffOn
  let C := ∑ k ∈ Finset.range (N+1), cost k
  have hC : 0 ≤ C := Finset.sum_nonneg fun k _ ↦ nn k
  have price (k : ℕ) (hk : k ≤ N) (z : CriticalEmbedding.E n) :
      ‖iteratedFDeriv ℝ k f z‖ ≤ C := by
    by_cases active : z ∈ tsupport f
    · exact (jet k z active).trans (Finset.single_le_sum (fun l _ ↦ nn l)
        (by simpa using hk : k ∈ Finset.range (N+1)))
    have eq := (notMem_tsupport_iff_eventuallyEq.mp active).iteratedFDeriv ℝ k
    rw [eq.eq_of_nhds]
    cases k with
    | zero =>
      change ‖iteratedFDeriv ℝ 0 (0 : CriticalEmbedding.E n → ℝ) z‖ ≤ C
      simpa only [norm_iteratedFDeriv_zero,Pi.zero_apply,norm_zero] using hC
    | succ k =>
      change ‖iteratedFDeriv ℝ (k+1) (fun _ : CriticalEmbedding.E n ↦ (0:ℝ)) z‖ ≤ C
      simpa only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0:ℝ),Pi.zero_apply,norm_zero] using hC
  refine ⟨⟨C,hC⟩,?_⟩
  intro x₀ b
  have smooth : ContDiff ℝ ∞ (fun y : CriticalEmbedding.E n ↦ f (x₀+(b:ℝ)⁻¹ • y)) :=
    reg.comp (contDiff_const.add (contDiff_id.const_smul _))
  refine ⟨smooth.contDiffOn,smooth.contDiffOn.of_le (by simp),hC,?_⟩
  intro k hk y _
  rw [GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling f x₀ b.property.ne' k y,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr b.property.le) _)]
  calc
    _ = ‖iteratedFDeriv ℝ k f (x₀+(b:ℝ)⁻¹ • y)‖ := by
      rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ b.property.ne',one_pow,one_mul]
    _ ≤ _ := price k hk _

/-- The model cutoff is chosen before either the center or the spacing.
Its plateau contains a neighborhood of the entire inner closed ball. -/
theorem exists_registered_ball_plateau_prices (n N : ℕ) :
    ∃ C : ℝ≥0, ∀ (c : CriticalEmbedding.E n) (b : Pos),
      ∃ χ : CriticalEmbedding.E n → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ Metric.ball c (materialGridRadius n b) ∧
        (∀ z ∈ Metric.closedBall c (Real.sqrt (n:ℝ)*(b:ℝ)), χ =ᶠ[𝓝 z] fun _ ↦ 1) ∧
        ForcingJet N b univ univ χ C := by
  let r := Real.sqrt (n:ℝ)
  have inside : Metric.closedBall (0 : CriticalEmbedding.E n) r ⊆ Metric.ball 0 (r+1) := by
    intro z hz
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by linarith))
  obtain ⟨f,V,reg,cc,supp,_,op,sub,flat⟩ :=
    Smoothing.exists_buffer_cutoff (isCompact_closedBall (0 : CriticalEmbedding.E n) r)
      Metric.isOpen_ball inside
  obtain ⟨C,paid⟩ := registered_plateau_rescaling N f reg cc
  refine ⟨C,?_⟩
  intro c b
  let x₀ := -((b:ℝ)⁻¹ • c)
  let read := fun z : CriticalEmbedding.E n ↦ x₀+(b:ℝ)⁻¹ • z
  let χ := fun z ↦ f (read z)
  have smooth : ContDiff ℝ ∞ read := contDiff_const.add (contDiff_id.const_smul _)
  have radial (z : CriticalEmbedding.E n) : dist (read z) 0 = dist z c / (b:ℝ) := by
    have eq : read z = (b:ℝ)⁻¹ • (z-c) := by
      dsimp only [read,x₀]
      rw [smul_sub]
      abel
    rw [dist_zero_right,eq,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos b.property,
      inv_mul_eq_div,← dist_eq_norm]
  have closed : tsupport χ ⊆ read ⁻¹' tsupport f := by
    refine closure_minimal ?_ ((isClosed_tsupport f).preimage smooth.continuous)
    intro z hz
    change read z ∈ tsupport f
    exact subset_tsupport f hz
  have placed : tsupport χ ⊆ Metric.ball c (materialGridRadius n b) := by
    intro z hz
    have active : read z ∈ tsupport f := closed hz
    have withinBall : dist (read z) 0 < r+1 := Metric.mem_ball.mp (supp active)
    rw [radial] at withinBall
    exact Metric.mem_ball.mpr ((div_lt_iff₀ b.property).mp withinBall)
  have compact : IsCompact (tsupport χ) :=
    (isCompact_closedBall c (materialGridRadius n b)).of_isClosed_subset
      (isClosed_tsupport χ) (fun _ hz ↦ Metric.mem_closedBall.mpr (Metric.mem_ball.mp (placed hz)).le)
  refine ⟨χ,reg.comp smooth,compact,placed,?_,paid x₀ b⟩
  intro z hz
  have core : read z ∈ Metric.closedBall (0 : CriticalEmbedding.E n) r := by
    apply Metric.mem_closedBall.mpr
    rw [radial]
    exact (div_le_iff₀ b.property).mpr (Metric.mem_closedBall.mp hz)
  exact (flat.eventuallyEq_of_mem (op.mem_nhds (sub core))).comp_tendsto
    (smooth.continuous.continuousAt : ContinuousAt read z)

/-- A single price for all physical grid cells. The closed support of the
physical source lies in the inner ball, including boundary grid points. -/
theorem exists_registered_native_plateau_prices (n N : ℕ) :
    ∃ C : ℝ≥0, ∀ {κ : Type*} {M : Type*} {L : Type*}
      [DecidableEq κ] [Fintype L] [DecidableEq L]
      [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
      [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [CompactSpace M] [T2Space M]
      (site : MixedPhysicalSite κ L n M) (origins : L → CriticalEmbedding.E n)
      (b : Pos) (o : L) (idx : Fin n → ℤ),
      ∃ χ : CriticalEmbedding.E n → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ Metric.ball (nativeGridCenter (origins o) b idx) (materialGridRadius n b) ∧
        (∀ z ∈ physicalGridSourceBody site.atlas site.center site.scale origins b o idx,
          χ =ᶠ[𝓝 z] fun _ ↦ 1) ∧ ForcingJet N b univ univ χ C := by
  obtain ⟨C,model⟩ := exists_registered_ball_plateau_prices n N
  refine ⟨C,?_⟩
  intro κ M L _ _ _ _ _ _ _ _ site origins b o idx
  let c := nativeGridCenter (origins o) b idx
  obtain ⟨χ,smooth,cc,placed,flat,jet⟩ := model c b
  refine ⟨χ,smooth,cc,placed,?_,jet⟩
  intro z hz
  let v := z-c
  have each (k : Fin n) : (v k)^2 ≤ (b:ℝ)^2 := by
    have bound := physicalGridSourceBody_coordinate site origins b o idx hz k
    exact sq_le_sq.mpr (by rw [abs_of_pos b.property]; exact bound.trans (by linarith only [b.property.le]))
  have sum : ‖v‖^2 ≤ (n:ℝ)*(b:ℝ)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) ↦ each k)
  apply flat z
  apply Metric.mem_closedBall.mpr
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) b.property.le)).mp
  simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)] using sum

#print axioms exists_registered_ball_plateau_prices
#print axioms exists_registered_native_plateau_prices
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {n : ℕ} {M L : Type*} [Fintype L] [DecidableEq L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M
local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M

section RegisteredModePlacement

/-- The chart formula is for the original fields of P. It includes the
extension by zero off the source, independently for both quadratures. -/
def RegisteredCutoffMode (e : OpenPartialHomeomorph M X) (z : X) (r : ℝ)
    (P : QuarticModeField n M) : Prop :=
  ∃ (χ : X → ℝ) (A B : X → CriticalEmbedding.E (criticalDim n)),
    tsupport χ ⊆ Metric.ball z r ∧
    (∀ y ∈ e.target, P.realField (e.symm y) = χ y • A y ∧
      P.imagField (e.symm y) = χ y • B y) ∧
    ∀ x ∉ e.source, P.realField x = 0 ∧ P.imagField x = 0

/-- A compact visible ball controls the topological support across
the chart boundary as well as inside the chart. -/
theorem registered_cutoff_mode_support (e : OpenPartialHomeomorph M X)
    (z : X) (r : ℝ) (P : QuarticModeField n M)
    (target : Metric.closedBall z r ⊆ e.target)
    (formula : RegisteredCutoffMode e z r P) :
    tsupport P.realField ∪ tsupport P.imagField ⊆ e.symm '' Metric.closedBall z r := by
  obtain ⟨χ,A,B,cut,onChart,away⟩ := formula
  have compact : IsCompact (e.symm '' Metric.closedBall z r) :=
    (isCompact_closedBall z r).image_of_continuousOn (e.symm.continuousOn.mono target)
  have zero (x : M) (hx : x ∉ e.symm '' Metric.closedBall z r) :
      P.realField x = 0 ∧ P.imagField x = 0 := by
    by_cases seen : x ∈ e.source
    · have gone : e x ∉ tsupport χ := fun hit =>
        hx ⟨e x,Metric.ball_subset_closedBall (cut hit),e.left_inv seen⟩
      have eqs := onChart (e x) (e.map_source seen)
      rw [e.left_inv seen,image_eq_zero_of_notMem_tsupport gone,zero_smul,zero_smul] at eqs
      exact eqs
    · exact away x seen
  apply Set.union_subset
  · apply closure_minimal _ compact.isClosed
    intro x hx
    by_contra absent
    exact hx (zero x absent).1
  · apply closure_minimal _ compact.isClosed
    intro x hx
    by_contra absent
    exact hx (zero x absent).2

/-- The support of a paid mixed mode is contained in the partition
support. Its selected physical body puts that support in the same ball
as the harmonic cutoff. The two cases keep the given modes unchanged. -/
theorem registered_split_mode_windows (site : Site) {J : Type*} [Fintype J]
    {U V Z : Weight} {i : Fin 3} (G : RegisteredGridSpectrum site U V Z i J)
    (origins : L → X) (b : Pos) (cell : J → Fin n → ℤ)
    (fits : 2*materialGridRadius n b ≤ site.atlas.radius)
    (sub : ∀ c, G.body c ⊆ physicalGridSourceBody site.atlas site.center site.scale
      origins b (G.origin c) (cell c))
    (modes : Fin G.count → QuarticModeField n M) :
    let e := fun c => site.chart (G.origin c)
    let center := fun c => nativeGridCenter (origins (G.origin c)) b (cell c)
    let radius := materialGridRadius n b
    let ball := fun c => Metric.closedBall (center c) radius
    let window := fun c => (e c).symm ''
      (nativeGridPaletteWindow site origins b (G.origin c) (cell c) ∪ ball c)
    (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      let c := mixedGridCell G.labels a
      RegisteredCutoffMode (e c) (center c) radius (modes a)) →
    (∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
      tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆
        tsupport (G.partition (mixedGridCell G.labels a))) →
    (∀ a,
      let c := mixedGridCell G.labels a
      tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆ (e c).symm '' ball c) ∧
    (∀ a, tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆
      window (mixedGridCell G.labels a)) ∧
    ∀ a x,
      let c := mixedGridCell G.labels a
      G.partition c x = 0 → x ∉ (e c).symm '' ball c →
        (modes a).realField x = 0 ∧ (modes a).imagField x = 0 := by
  intro e center radius ball window single mixed
  have all (a : Fin G.count) :
      let c := mixedGridCell G.labels a
      tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆ (e c).symm '' ball c := by
    intro c
    let o := G.origin c
    let src := physicalGridSourceBody site.atlas site.center site.scale origins b o (cell c)
    by_cases small : (mixedGridLabel G.labels a).support.card ≤ 1
    · have selected : mixedGridLabel G.labels a ∈ selectedReturnWordSet (G.palette c)
          (i.val+2) (G.body c) (site.forcing U V Z i o) :=
        (mixedGridIndex G.labels a).2.property
      obtain ⟨_,_,_,z,hz,_⟩ := selectedReturnWordSet_spec selected
      have live : src.Nonempty := ⟨z,sub c hz⟩
      have target : ball c ⊆ (e c).target := fun _ hx =>
        nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
          (physicalGrid_closedBall_observed site origins b o (cell c) live fits hx)
      exact registered_cutoff_mode_support (e c) (center c) radius (modes a) target (single a small)
    · have body : tsupport (G.partition c) ⊆ (e c).symm '' src := by
        apply closure_minimal _ (registered_physical_source_closed site origins b o (cell c))
        intro x hx
        obtain ⟨visible,hit⟩ := G.carries c x hx
        exact ⟨e c x,sub c hit,(e c).left_inv visible⟩
      apply (mixed a (by omega)).trans
      apply body.trans
      rintro _ ⟨y,hy,rfl⟩
      have palette := (nativeGridPaletteWindow_spec site origins b o (cell c)).2.2 hy
      have inBall := registered_palette_inside_material_ball site origins b o (cell c) palette
      exact ⟨y,Metric.ball_subset_closedBall inBall,rfl⟩
  refine ⟨all,?_,?_⟩
  · intro a
    apply (all a).trans
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,Or.inr hy,rfl⟩
  · intro a x c _ outside
    exact ⟨image_eq_zero_of_notMem_tsupport (fun h => outside (all a (Or.inl h))),
      image_eq_zero_of_notMem_tsupport (fun h => outside (all a (Or.inr h)))⟩

#print axioms registered_cutoff_mode_support
#print axioms registered_split_mode_windows
end RegisteredModePlacement

/-- Extend the same pair of local profiles across the chart boundary.
Both components use the full priced cutoff, with no support restriction
on the profiles before multiplication. -/
theorem registered_plateau_mode (site : Site) (o : L) (z : X) (r : ℝ)
    (target : Metric.ball z r ⊆ (site.chart o).target)
    (χ : X → ℝ) (compact : HasCompactSupport χ) (smooth : ContDiff ℝ ∞ χ)
    (sub : tsupport χ ⊆ Metric.ball z r)
    (raw : Bool → X → CriticalEmbedding.E (criticalDim n))
    (reg : ∀ a, ContDiffOn ℝ ∞ (raw a) (Metric.ball z r)) :
    let e := site.chart o
    ∃ V : QuarticModeField n M,
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ V.imagField ∧
      RegisteredCutoffMode e z r V ∧
      EqOn (V.realField ∘ (e.symm : X → M)) (fun y => χ y • raw false y) e.target ∧
      EqOn (V.imagField ∘ (e.symm : X → M)) (fun y => χ y • raw true y) e.target := by
  classical
  intro e
  let K := e.symm '' tsupport χ
  let localField := fun a y => χ y • raw a y
  let field := fun a => e.source.indicator (localField a ∘ (e : M → X))
  have tight : IsCompact (tsupport χ) := compact
  have bounded : IsClosed K :=
    (tight.image_of_continuousOn (e.symm.continuousOn.mono (sub.trans target))).isClosed
  have held (a) : tsupport (field a) ⊆ K := by
    apply closure_minimal _ bounded
    intro x hx
    by_cases seen : x ∈ e.source
    · have hit : e x ∈ tsupport χ := by
        apply subset_tsupport
        intro zero
        exact hx (by simp [field,seen,localField,zero])
      exact ⟨e x,hit,e.left_inv seen⟩
    · exact (hx (Set.indicator_of_notMem seen _)).elim
  have good (a) : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ (field a) := by
    apply contMDiff_of_tsupport
    intro x live
    obtain ⟨y,hy,rfl⟩ := held a live
    have seen := e.map_target (target (sub hy))
    have here : e (e.symm y) ∈ Metric.ball z r := by
      rw [e.right_inv (target (sub hy))]
      exact sub hy
    have atPoint : ContDiffAt ℝ ∞ (localField a) (e (e.symm y)) :=
      smooth.contDiffAt.smul ((reg a).contDiffAt (Metric.isOpen_ball.mem_nhds here))
    have chart : ContMDiffAt IM 𝓘(ℝ,X) ∞ (e : M → X) (e.symm y) :=
      contMDiffAt_of_mem_maximalAtlas (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale) seen
    apply (atPoint.contMDiffAt.comp (e.symm y) chart).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds seen] with p hp
    exact Set.indicator_of_mem hp _
  have read (a) : EqOn (field a ∘ (e.symm : X → M)) (localField a) e.target := by
    intro y hy
    simp only [field,Function.comp_apply,Set.indicator_of_mem (e.map_target hy),e.right_inv hy]
  refine ⟨⟨field false,field true,good false⟩,good true,?_,read false,read true⟩
  exact ⟨χ,raw false,raw true,sub,fun _ hy => ⟨read false hy,read true hy⟩,
    fun _ hx => ⟨Set.indicator_of_notMem hx _,Set.indicator_of_notMem hx _⟩⟩

/-- The cutoff keeps its normalized price at every finer width. -/
theorem registered_plateau_product {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {b d : Pos} {O Z : Set X}
    (op : IsOpen O) (incl : Z ⊆ O) (fit : (d:ℝ) ≤ (b:ℝ))
    {χ : X → ℝ} {f g : X → V} {C A : ℝ}
    (guardJet : ForcingJet N b Set.univ Set.univ χ C)
    (jet : ForcingJet N d O Z f A) (read : EqOn g (fun y => χ y • f y) O) :
    ForcingJet N d O Z g ((2:ℝ)^N*C*A) := by
  have paid := guardJet.change_width (v:=d) (le_refl N) (Set.subset_univ O) (Set.subset_univ Z)
  have ratio : (d:ℝ)/(b:ℝ) ≤ 1 := (div_le_one b.property).mpr fit
  have small : ForcingJet N d O Z χ C := by
    simpa only [max_eq_left ratio,one_pow,one_mul] using paid
  exact ForcingJet.congr op incl (ForcingJet.product op incl small jet) (fun y hy ↦ read hy)

#print axioms registered_plateau_mode
#print axioms registered_plateau_product

/-- A single numerical charge chosen before the cell. Both local
profiles give the same fields on the physical source, with all germs.
Their zero extensions are supported in the material ball. -/
theorem exists_registered_priced_slot (N : ℕ) :
    ∃ C : ℝ≥0, ∀ (site : Site) (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ),
    let e := site.chart o
    let cell := physicalGridSourceBody site.atlas site.center site.scale origins b o idx
    let c := nativeGridCenter (origins o) b idx
    let r := materialGridRadius n b
    let O := Metric.ball c r
    cell.Nonempty → 2*r ≤ site.atlas.radius →
    ∀ (d : Pos) (Z : Set X), (d:ℝ) ≤ 2*(b:ℝ) → Z ⊆ O →
    ∀ (raw : Bool → X → CriticalEmbedding.E (criticalDim n)) (A : Bool → ℝ),
    (∀ a, ForcingJet N d O Z (raw a) (A a)) →
    ∃ V : QuarticModeField n M,
      RegisteredCutoffMode e c r V ∧
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ V.imagField ∧
      tsupport V.realField ∪ tsupport V.imagField ⊆ e.symm '' Metric.closedBall c r ∧
      (∀ z ∈ cell, V.realField ∘ (e.symm : X → M) =ᶠ[𝓝 z] raw false ∧
        V.imagField ∘ (e.symm : X → M) =ᶠ[𝓝 z] raw true) ∧
      ForcingJet N d O Z (V.realField ∘ (e.symm : X → M)) ((2:ℝ)^N*C*A false) ∧
      ForcingJet N d O Z (V.imagField ∘ (e.symm : X → M)) ((2:ℝ)^N*C*A true) := by
  obtain ⟨C,plateau⟩ := exists_registered_native_plateau_prices n N
  let B : ℝ≥0 := (2:ℝ≥0)^N*C
  refine ⟨B,?_⟩
  intro site origins b o idx e cell c r O live fits d Z db incl raw A jets
  obtain ⟨χ,smooth,cc,sub,flat,price⟩ := plateau site origins b o idx
  have priceD : ForcingJet N d Set.univ Set.univ χ (B:ℝ) := by
    apply (price.change_width (v:=d) (le_refl N) Subset.rfl Subset.rfl).increase
    have ratio : max 1 ((d:ℝ)/(b:ℝ)) ≤ 2 :=
      max_le (by norm_num) ((div_le_iff₀ b.property).mpr db)
    have cast : (B:ℝ) = (2:ℝ)^N*(C:ℝ) := by simp only [B,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_ofNat]
    rw [cast]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) ratio N) C.property
  have seen : Metric.closedBall c r ⊆ e.target := fun _ hx =>
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
      (physicalGrid_closedBall_observed site origins b o idx live fits hx)
  have target : O ⊆ e.target := Metric.ball_subset_closedBall.trans seen
  obtain ⟨V,imag,formula,re,im⟩ := registered_plateau_mode site o c r target χ cc smooth sub
    raw (fun a => (jets a).smooth)
  refine ⟨V,formula,imag,registered_cutoff_mode_support e c r V seen formula,?_,
    registered_plateau_product Metric.isOpen_ball incl le_rfl priceD (jets false) (re.mono target),
    registered_plateau_product Metric.isOpen_ball incl le_rfl priceD (jets true) (im.mono target)⟩
  intro z hz
  have chart := e.open_target.mem_nhds (target (physicalGridSourceBody_ball site origins b o idx hz))
  constructor
  · filter_upwards [chart,flat z hz] with y hy one
    rw [re hy,show χ y = 1 from one,one_smul]
  · filter_upwards [chart,flat z hz] with y hy one
    rw [im hy,show χ y = 1 from one,one_smul]

#print axioms exists_registered_priced_slot

private theorem registered_affine_jet_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (c : X) (d : Pos) (l : ℕ) (y : X) :
    ‖iteratedFDeriv ℝ l (fun z ↦ f (c+(d:ℝ) • z)) y‖ =
      (d:ℝ)^l * ‖iteratedFDeriv ℝ l f (c+(d:ℝ) • y)‖ := by
  let shift := fun z : X ↦ f (c+z)
  change ‖iteratedFDeriv ℝ l (shift ∘ GlobalEmbedding.Continuation.slowDilation (d:ℝ) d.property.ne') y‖ = _
  have step : iteratedFDeriv ℝ l shift ((d:ℝ) • y) = iteratedFDeriv ℝ l f (c+(d:ℝ) • y) :=
    iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) l c ((d:ℝ) • y)
  rw [GlobalEmbedding.Continuation.norm_iteratedFDeriv_slowDilation shift (d:ℝ) d.property l y,step]

private theorem registered_profile_at {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J p : ℕ) (U : Set X) (c y : X) (d : Pos) (h : SchwartzMap X V) :
    ∃ A : ℝ, ForcingJet J d U {c+(d:ℝ) • y} (fun u ↦ h ((d:ℝ)⁻¹ • (u-c))) A ∧
      ‖y‖^p*A ≤ ∑ i ∈ Finset.range (J+1), SchwartzMap.seminorm ℝ p i h := by
  let f := fun u : X ↦ h ((d:ℝ)⁻¹ • (u-c))
  have sm : ContDiff ℝ ∞ f := h.smooth'.comp ((contDiff_id.sub contDiff_const).const_smul _)
  have same : (fun z : X ↦ f (c+(d:ℝ) • z)) = (h : X → V) := by
    funext z
    simp only [f,add_comm c,add_sub_cancel,smul_smul,inv_mul_cancel₀ d.property.ne',one_smul]
  let cost := fun i ↦ ‖iteratedFDeriv ℝ i (h : X → V) y‖
  refine ⟨∑ i ∈ Finset.range (J+1), cost i,?_,?_⟩
  · refine ⟨sm.contDiffOn,sm.contDiffOn.of_le (by simp),Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _),?_⟩
    intro i hi x hx
    rw [Set.mem_singleton_iff.mp hx]
    change (d:ℝ)^i * ‖iteratedFDeriv ℝ i f (c+(d:ℝ) • y)‖ ≤ _
    rw [← registered_affine_jet_norm f c d i y,same]
    exact Finset.single_le_sum (f := cost) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ SchwartzMap.le_seminorm ℝ p i h y


/-- The profile charge is computed on the given Schwartz field.
Only orders up to the requested order enter the charge. -/
theorem registered_schwartz_slot_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (N : ℕ) (O : Set X) (c : X) (d : Pos) (h : SchwartzMap X V) :
    ForcingJet N d O O (fun u ↦ h ((d:ℝ)⁻¹ • (u-c)))
      (∑ i ∈ Finset.range (N+1), SchwartzMap.seminorm ℝ 0 i h) := by
  obtain ⟨A₀,j₀,p₀⟩ := registered_profile_at N 0 O c (0:X) d h
  refine ⟨j₀.smooth,j₀.budget.1,j₀.budget.2.1.trans ?_,?_⟩
  · simpa only [pow_zero,one_mul,mul_one] using p₀
  intro k hk x _
  let y := (d:ℝ)⁻¹ • (x-c)
  have here : x = c+(d:ℝ) • y := by
    simp only [y,smul_smul,mul_inv_cancel₀ d.property.ne',one_smul]
    abel
  obtain ⟨A,jet,pay⟩ := registered_profile_at N 0 O c y d h
  exact (jet.budget.2.2 k hk x (Set.mem_singleton_iff.mpr here)).trans
    (by simpa only [pow_zero,one_mul] using pay)

#print axioms registered_schwartz_slot_jet

/-- Place any pair of elected Schwartz profiles at the actual harmonic
width. Both positions are supported in the closed material ball. -/
theorem exists_registered_harmonic_slot (N : ℕ) :
    ∃ C : ℝ≥0, ∀ (site : Site) (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ),
    let e := site.chart o
    let cell := physicalGridSourceBody site.atlas site.center site.scale origins b o idx
    let c := nativeGridCenter (origins o) b idx
    let r := materialGridRadius n b
    let O := Metric.ball c r
    cell.Nonempty → 2*r ≤ site.atlas.radius → (b:ℝ) ≤ 1 →
    ∀ (W : ℝ) (h : ℤ), 1 ≤ h → h ≤ 4 → 0 < W → Real.sqrt W ≤ 1/2 → Real.sqrt W ≤ (b:ℝ) →
    ∀ (y : X) (profile : Bool → SchwartzMap X (CriticalEmbedding.E (criticalDim n))),
    let fee := fun a => ∑ i ∈ Finset.range (N+1), SchwartzMap.seminorm ℝ 0 i (profile a)
    ∃ (d : Pos) (V : QuarticModeField n M), (d:ℝ) = registeredHarmonicScale W h ∧
      RegisteredCutoffMode e c r V ∧
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ V.imagField ∧
      tsupport V.realField ∪ tsupport V.imagField ⊆ e.symm '' Metric.closedBall c r ∧
      (∀ z ∈ cell, V.realField ∘ (e.symm : X → M) =ᶠ[𝓝 z]
          (fun u => profile false ((d:ℝ)⁻¹ • (u-y))) ∧
        V.imagField ∘ (e.symm : X → M) =ᶠ[𝓝 z]
          (fun u => profile true ((d:ℝ)⁻¹ • (u-y)))) ∧
      ForcingJet N d O O (V.realField ∘ (e.symm : X → M)) ((2:ℝ)^N*C*fee false) ∧
      ForcingJet N d O O (V.imagField ∘ (e.symm : X → M)) ((2:ℝ)^N*C*fee true) := by
  obtain ⟨C,make⟩ := exists_registered_priced_slot (n:=n) (M:=M) (L:=L) N
  refine ⟨C,?_⟩
  intro site origins b o idx e cell c r O live fits small W h lo hi pos tiny fit y profile fee
  obtain ⟨dp,_,_,_,db,_,_,upper,_⟩ := registered_harmonic_scale lo hi pos tiny fit small
  let d : Pos := ⟨registeredHarmonicScale W h,dp⟩
  let raw := fun (a : Bool) (u : X) => profile a ((d:ℝ)⁻¹ • (u-y))
  obtain ⟨V,placed,smooth,supported,same,re,im⟩ := make site origins b o idx live fits
    d O (db.trans upper) Subset.rfl raw fee (fun a => registered_schwartz_slot_jet N O y d (profile a))
  exact ⟨d,V,rfl,placed,smooth,supported,same,re,im⟩

#print axioms exists_registered_harmonic_slot

/-- Buy the plateau before selecting the scale, chart and cell.
The same scalar function provides the support and the normalized jets. -/
theorem exists_registered_grid_gate_chart_prices (N : ℕ) :
    ∃ C : ℝ≥0, ∀ (site : Site) (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ),
    2*materialGridRadius n b ≤ site.atlas.radius →
    let body := tsupport (physicalGridMask site.atlas site.center site.scale origins b o idx)
    let e := site.chart o
    ∃ θ : M → ℝ,
      (body.Nonempty → ∃ η : X → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        tsupport η ⊆ Metric.ball (nativeGridCenter (origins o) b idx) (materialGridRadius n b) ∧
        tsupport η ⊆ e.target ∧
        (∀ z ∈ physicalGridSourceBody site.atlas site.center site.scale origins b o idx,
          η =ᶠ[𝓝 z] fun _ ↦ 1) ∧ θ = e.source.indicator (η ∘ (e : M → X))) ∧
      ContMDiff IM 𝓘(ℝ,ℝ) ∞ θ ∧
      (∀ x ∈ body, θ =ᶠ[𝓝 x] fun _ ↦ 1) ∧
      (∀ x ∈ tsupport θ, body.Nonempty ∧ x ∈ e.symm ''
        Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b)) ∧
      (∀ χ : M → ℝ, tsupport (fun x ↦ θ x * χ x) ⊆ tsupport θ ∩ tsupport χ) ∧
      ForcingJet N b e.target e.target (θ ∘ (e.symm : X → M)) C := by
  classical
  obtain ⟨C,plateau⟩ := exists_registered_native_plateau_prices n N
  refine ⟨C,?_⟩
  intro site origins b o idx fits body e
  have product (θ χ : M → ℝ) :
      tsupport (fun x ↦ θ x * χ x) ⊆ tsupport θ ∩ tsupport χ := by
    apply subset_inter
    · apply closure_mono
      exact fun x hx hz ↦ hx (by simp [hz])
    · apply closure_mono
      exact fun x hx hz ↦ hx (by simp [hz])
  by_cases live : body.Nonempty
  · let c := nativeGridCenter (origins o) b idx
    let closed := Metric.closedBall c (materialGridRadius n b)
    have active : (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty := by
      obtain ⟨x,hx⟩ := live
      exact ⟨e x,x,hx,rfl⟩
    obtain ⟨η,reg,cc,held,flat,prices⟩ := plateau site origins b o idx
    have inside : closed ⊆ e.target := fun _ hz ↦
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
        (physicalGrid_closedBall_observed site origins b o idx active fits hz)
    have compact : IsCompact (e.symm '' closed) :=
      (isCompact_closedBall _ _).image_of_continuousOn (e.symm.continuousOn.mono inside)
    have buffer : closure (e.symm '' closed) ⊆ e.source := by
      rw [compact.isClosed.closure_eq]
      rintro _ ⟨z,hz,rfl⟩
      exact e.map_target (inside hz)
    have supported : tsupport η ⊆ closed := held.trans Metric.ball_subset_closedBall
    obtain ⟨smooth,supp,_,germ⟩ :=
      CriticalEmbedding.NewBatch09.chartSourceIndicator_contMDiff_of_support_buffer
        e (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale)
        η reg.contDiffOn supported buffer
    rw [compact.isClosed.closure_eq] at supp
    let θ := e.source.indicator (η ∘ (e : M → X))
    refine ⟨θ,fun _ ↦ ⟨η,reg,cc,held,supported.trans inside,flat,rfl⟩,smooth,?_,fun x hx ↦ ⟨live,supp hx⟩,product θ,?_⟩
    · intro x hx
      have src : x ∈ e.source := site.atlas.subordinate o
        (physicalGridMask_tsupport site.atlas site.center site.scale origins b o idx hx)
      have member : e x ∈ physicalGridSourceBody site.atlas site.center site.scale origins b o idx :=
        ⟨x,hx,rfl⟩
      have one := (flat (e x) member).comp_tendsto (e.continuousAt src)
      filter_upwards [e.open_source.mem_nhds src,one] with y hy he
      exact (Set.indicator_of_mem hy (η ∘ (e : M → X))).trans he
    · have restricted : ForcingJet N b e.target e.target η C :=
        ⟨prices.smooth.mono (Set.subset_univ _),prices.budget.1.mono (Set.subset_univ _),
          prices.budget.2.1,fun k hk y _ ↦ prices.budget.2.2 k hk y (Set.mem_univ _)⟩
      apply ForcingJet.congr e.open_target Subset.rfl restricted
      intro y hy
      exact (germ y hy).eq_of_nhds.symm
  · refine ⟨fun _ ↦ 0,fun h ↦ (live h).elim,contMDiff_const,fun x hx ↦ (live ⟨x,hx⟩).elim,?_,product _,?_⟩
    · intro x hx
      have zero : (fun _ : M ↦ (0:ℝ)) =ᶠ[𝓝 x] fun _ ↦ 0 := by rfl
      exact ((notMem_tsupport_iff_eventuallyEq.mpr zero) hx).elim
    · exact (ForcingJet.const (N:=N) (ell:=b) (U:=e.target) (Z:=e.target) (0:ℝ)).increase
        (by simpa only [norm_zero] using C.property)

#print axioms exists_registered_grid_gate_chart_prices

theorem exists_registered_grid_gate_prices (N : ℕ) :
    ∃ C : ℝ≥0, ∀ (site : Site) (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ),
    2*materialGridRadius n b ≤ site.atlas.radius →
    let body := tsupport (physicalGridMask site.atlas site.center site.scale origins b o idx)
    let e := site.chart o
    ∃ θ : M → ℝ, ContMDiff IM 𝓘(ℝ,ℝ) ∞ θ ∧
      (∀ x ∈ body, θ =ᶠ[𝓝 x] fun _ ↦ 1) ∧
      (∀ x ∈ tsupport θ, body.Nonempty ∧ x ∈ e.symm ''
        Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b)) ∧
      (∀ χ : M → ℝ, tsupport (fun x ↦ θ x * χ x) ⊆ tsupport θ ∩ tsupport χ) ∧
      ForcingJet N b e.target e.target (θ ∘ (e.symm : X → M)) C := by
  obtain ⟨C,build⟩ := exists_registered_grid_gate_chart_prices (n:=n) (L:=L) (M:=M) N
  refine ⟨C,?_⟩
  intro site origins b o idx fits body e
  obtain ⟨θ,_,rest⟩ := build site origins b o idx fits
  exact ⟨θ,rest⟩

#print axioms exists_registered_grid_gate_prices

section RegisteredSharedGate

local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- The support clause of the chosen grid gate already places its
entire support in the solving chart, including when the cell is empty. -/
theorem registered_grid_gate_source (site : Site)
    (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ)
    (fits : 2*materialGridRadius n b ≤ site.atlas.radius) (θ : M → ℝ)
    (placed : ∀ x ∈ tsupport θ,
      (tsupport (physicalGridMask site.atlas site.center site.scale origins b o idx)).Nonempty ∧
      x ∈ (site.chart o).symm '' Metric.closedBall (nativeGridCenter (origins o) b idx)
        (materialGridRadius n b)) :
    tsupport θ ⊆ (site.chart o).source := by
  intro x hx
  obtain ⟨⟨p,hp⟩,y,hy,rfl⟩ := placed x hx
  have active : (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty :=
    ⟨site.chart o p,p,hp,rfl⟩
  exact (site.chart o).map_target
    (nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
      (physicalGrid_closedBall_observed site origins b o idx active fits hy))

/-- Use a single previously chosen physical gate for both profiles.
The chart jets give smoothness on the support, and charge the very
same fields on the full chart target. -/
theorem registered_shared_gate_mode (site : Site) (o : L) {N : ℕ} {b d : Pos} {C : ℝ}
    (θ : M → ℝ) (inside : tsupport θ ⊆ (site.chart o).source)
    (fit : (d:ℝ) ≤ 2*(b:ℝ)) (raw : Bool → X → Y) (A : Bool → ℝ) :
    let e := site.chart o
    ForcingJet N b e.target e.target (θ ∘ (e.symm : X → M)) C →
    (∀ a, ForcingJet N d e.target e.target (raw a) (A a)) →
    ∃ V : QuarticModeField n M,
      (∀ x, V.realField x = θ x • raw false (e x) ∧
        V.imagField x = θ x • raw true (e x)) ∧
      ContMDiff IM 𝓘(ℝ,Y) ∞ V.imagField ∧
      tsupport V.realField ∪ tsupport V.imagField ⊆ tsupport θ ∧
      EqOn (V.realField ∘ (e.symm : X → M)) (fun y ↦ θ (e.symm y) • raw false y) e.target ∧
      EqOn (V.imagField ∘ (e.symm : X → M)) (fun y ↦ θ (e.symm y) • raw true y) e.target ∧
      ForcingJet N d e.target e.target (V.realField ∘ (e.symm : X → M))
        ((2:ℝ)^N*((2:ℝ)^N*C)*A false) ∧
      ForcingJet N d e.target e.target (V.imagField ∘ (e.symm : X → M))
        ((2:ℝ)^N*((2:ℝ)^N*C)*A true) := by
  intro e gate jets
  let field := fun (a : Bool) (x : M) ↦ θ x • raw a (e x)
  have held (a : Bool) : tsupport (field a) ⊆ tsupport θ := by
    apply closure_mono
    intro x hx
    change θ x ≠ 0
    intro zero
    exact hx (by simp only [field,zero,zero_smul])
  have read (a : Bool) : EqOn (field a ∘ (e.symm : X → M))
      (fun y ↦ θ (e.symm y) • raw a y) e.target := by
    intro y hy
    simp only [Function.comp_apply,field,e.right_inv hy]
  have scaled : ForcingJet N d e.target e.target (θ ∘ (e.symm : X → M)) ((2:ℝ)^N*C) := by
    apply (gate.change_width (v:=d) (le_refl N) Subset.rfl Subset.rfl).increase
    have ratio : max 1 ((d:ℝ)/(b:ℝ)) ≤ 2 :=
      max_le (by norm_num) ((div_le_iff₀ b.property).mpr fit)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) ratio N) gate.budget.2.1
  have paid (a : Bool) : ForcingJet N d e.target e.target (field a ∘ (e.symm : X → M))
      ((2:ℝ)^N*((2:ℝ)^N*C)*A a) :=
    ForcingJet.congr e.open_target Subset.rfl
      (ForcingJet.product e.open_target Subset.rfl scaled (jets a)) (fun y hy ↦ read a hy)
  have good (a : Bool) : ContMDiff IM 𝓘(ℝ,Y) ∞ (field a) := by
    apply contMDiff_of_tsupport
    intro x hx
    have seen : x ∈ e.source := inside (held a hx)
    have chart : ContMDiffAt IM 𝓘(ℝ,X) ∞ (e : M → X) x :=
      contMDiffAt_of_mem_maximalAtlas
        (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale) seen
    have localSmooth := (paid a).smooth.contDiffAt (e.open_target.mem_nhds (e.map_source seen))
    apply (localSmooth.contMDiffAt.comp x chart).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds seen] with y hy
    simp only [Function.comp_apply,e.left_inv hy]
  exact ⟨⟨field false,field true,good false⟩,fun _ ↦ ⟨rfl,rfl⟩,good true,
    Set.union_subset (held false) (held true),read false,read true,paid false,paid true⟩

#print axioms registered_grid_gate_source
#print axioms registered_shared_gate_mode


/-- Both components use the gate chosen for the physical return count.
The charge measures each actual profile at the elected harmonic width. -/
theorem registered_shared_harmonic_slot (site : Site) (o : L) {N : ℕ} {b : Pos} {C : ℝ}
    (θ : M → ℝ) (inside : tsupport θ ⊆ (site.chart o).source)
    (body : Set M) (flat : ∀ x ∈ body, θ =ᶠ[𝓝 x] fun _ ↦ 1)
    (gate : ForcingJet N b (site.chart o).target (site.chart o).target
      (θ ∘ ((site.chart o).symm : X → M)) C) (small : (b:ℝ) ≤ 1)
    {W : ℝ} {h : ℤ} (lo : 1 ≤ h) (hi : h ≤ 4) (pos : 0 < W)
    (tiny : Real.sqrt W ≤ 1/2) (fit : Real.sqrt W ≤ (b:ℝ))
    (y : X) (profile : Bool → SchwartzMap X Y) :
    let e := site.chart o
    let fee := fun a => ∑ i ∈ Finset.range (N+1), SchwartzMap.seminorm ℝ 0 i (profile a)
    ∃ (d : Pos) (V : QuarticModeField n M),
      let raw := fun (a : Bool) (x : M) ↦ profile a ((d:ℝ)⁻¹ • (e x-y))
      (d:ℝ) = registeredHarmonicScale W h ∧
      V.realField = (fun x => θ x • raw false x) ∧ V.imagField = (fun x => θ x • raw true x) ∧
      ContMDiff IM 𝓘(ℝ,Y) ∞ V.imagField ∧
      tsupport V.realField ∪ tsupport V.imagField ⊆ tsupport θ ∧
      (∀ x ∈ body, V.realField =ᶠ[𝓝 x] raw false ∧ V.imagField =ᶠ[𝓝 x] raw true) ∧
      ForcingJet N d e.target e.target (V.realField ∘ (e.symm : X → M))
        ((2:ℝ)^N*((2:ℝ)^N*C)*fee false) ∧
      ForcingJet N d e.target e.target (V.imagField ∘ (e.symm : X → M))
        ((2:ℝ)^N*((2:ℝ)^N*C)*fee true) := by
  intro e fee
  obtain ⟨dp,_,_,_,db,_,_,upper,_⟩ := registered_harmonic_scale lo hi pos tiny fit small
  let d : Pos := ⟨registeredHarmonicScale W h,dp⟩
  let f := fun (a : Bool) (u : X) => profile a ((d:ℝ)⁻¹ • (u-y))
  obtain ⟨V,formula,imag,held,_,_,rea,ima⟩ :=
    registered_shared_gate_mode site o (d:=d) θ inside (db.trans upper) f fee gate
      (fun a => registered_schwartz_slot_jet N e.target y d (profile a))
  refine ⟨d,V,rfl,funext (fun x ↦ (formula x).1),funext (fun x ↦ (formula x).2),
    imag,held,?_,rea,ima⟩
  intro x hx
  constructor
  · filter_upwards [flat x hx] with z hz
    exact (formula z).1.trans (by simp only [hz,one_smul,f])
  · filter_upwards [flat x hx] with z hz
    exact (formula z).2.trans (by simp only [hz,one_smul,f])

#print axioms registered_shared_harmonic_slot

/-- Pull back even the boundary of the source support. In particular
the physical plateau of a partition mask applies to a source cut out
by that mask anywhere inside the solving window. -/
theorem registered_source_image_subset (e : OpenPartialHomeomorph M X)
    (mask : M → ℝ) (source : X → ℝ) (inside : tsupport source ⊆ e.target)
    (zero : ∀ y ∈ tsupport source, mask (e.symm y) = 0 → source y = 0) :
    e.symm '' tsupport source ⊆ tsupport mask := by
  rintro _ ⟨z,hz,rfl⟩
  by_contra off
  have dead := (notMem_tsupport_iff_eventuallyEq.mp off).comp_tendsto
    (e.continuousAt_symm (inside hz))
  have vanish : source =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [dead] with y h
    by_cases hy : y ∈ tsupport source
    · exact zero y hy h
    · exact image_eq_zero_of_notMem_tsupport hy
  exact (notMem_tsupport_iff_eventuallyEq.mpr vanish) hz

/-- Read support back through the chart, including zeros on the
boundary of the model cutoff. No compactness is needed this way. -/
theorem registered_gate_image_subset (e : OpenPartialHomeomorph M X)
    (θ : M → ℝ) (η : X → ℝ)
    (gate : θ = e.source.indicator (η ∘ (e : M → X)))
    (inside : tsupport η ⊆ e.target) :
    e.symm '' tsupport η ⊆ tsupport θ := by
  apply registered_source_image_subset e θ η inside
  intro z hz h
  rw [gate,Set.indicator_of_mem (e.map_target (inside hz)),Function.comp_apply,
    e.right_inv (inside hz)] at h
  exact h

/-- Store both original quadratures of the harmonic solver verbatim. -/
def registeredHarmonicMode (U V : M → Y) (sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U) :
    QuarticModeField n M := ⟨U,V,sU⟩

/-- Apply directly to either return with the solver's own cutoff η. -/
theorem registered_harmonic_mode_in_gate (site : Site) (o : L)
    (θ : M → ℝ) (η : X → ℝ)
    (gate : θ = (site.chart o).source.indicator (η ∘ (site.chart o : M → X)))
    (inside : tsupport η ⊆ (site.chart o).target)
    (U V : M → Y) (sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U) (sV : ContMDiff IM 𝓘(ℝ,Y) ∞ V)
    (ku : tsupport U ⊆ (site.chart o).symm '' tsupport η)
    (kv : tsupport V ⊆ (site.chart o).symm '' tsupport η) :
    let W := registeredHarmonicMode U V sU
    W.realField = U ∧ W.imagField = V ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ W.imagField ∧
      tsupport W.realField ∪ tsupport W.imagField ⊆ tsupport θ := by
  exact ⟨rfl,rfl,sV,(Set.union_subset ku kv).trans
    (registered_gate_image_subset (site.chart o) θ η gate inside)⟩

private theorem registered_harmonic_cutoff_core (site : Site) (o : L)
    (θ : M → ℝ) (window : Set X) (source : X → ℝ) (cs : HasCompactSupport source)
    (core : ∀ z ∈ tsupport source, ∀ᶠ y in 𝓝 z,
      y ∈ window ∩ (site.chart o).target ∧ θ ((site.chart o).symm y) = 1) :
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ window ∩ (site.chart o).target ∧
      (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ ↦ 1) ∧
      ∀ (U V : M → Y) (sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U), ContMDiff IM 𝓘(ℝ,Y) ∞ V →
        tsupport U ⊆ (site.chart o).symm '' tsupport χ →
        tsupport V ⊆ (site.chart o).symm '' tsupport χ →
        let W := registeredHarmonicMode U V sU
        W.realField = (fun x ↦ θ x • U x) ∧ W.imagField = (fun x ↦ θ x • V x) ∧
        ContMDiff IM 𝓘(ℝ,Y) ∞ W.imagField ∧
        tsupport W.realField ∪ tsupport W.imagField ⊆ tsupport θ := by
  let e := site.chart o
  let activeSet := {y : X | y ∈ window ∩ e.target ∧ θ (e.symm y) = 1}
  have inner : tsupport source ⊆ interior activeSet :=
    fun z hz ↦ mem_interior_iff_mem_nhds.mpr (core z hz)
  obtain ⟨χ,H,reg,cc,supp,_,opened,sub,one⟩ :=
    Smoothing.exists_buffer_cutoff (show IsCompact (tsupport source) from cs) isOpen_interior inner
  have held : tsupport χ ⊆ activeSet := supp.trans interior_subset
  refine ⟨χ,reg,cc,fun _ hz ↦ (held hz).1,
    fun _ hz ↦ one.eventuallyEq_of_mem (opened.mem_nhds (sub hz)),?_⟩
  intro U V sU sV ku kv
  have fixed : ∀ x ∈ e.symm '' tsupport χ, θ x = 1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact (held hz).2
  have keep (f : M → Y) (kf : tsupport f ⊆ e.symm '' tsupport χ) :
      f = fun x ↦ θ x • f x := by
    funext x
    by_cases hx : x ∈ tsupport f
    · rw [fixed x (kf hx),one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx,smul_zero]
  have small : e.symm '' tsupport χ ⊆ tsupport θ := by
    intro x hx
    exact subset_tsupport θ (show θ x ≠ 0 by rw [fixed x hx]; exact one_ne_zero)
  exact ⟨keep U ku,keep V kv,sV,(Set.union_subset ku kv).trans small⟩

/-- Choose the solver cutoff before either solve. Its support lies
where the common gate equals one, so the pure-slot amplitudes can be
the original solver fields themselves. -/
theorem exists_registered_harmonic_inner_gate (site : Site) (o : L)
    (θ : M → ℝ) (η : X → ℝ)
    (gate : θ = (site.chart o).source.indicator (η ∘ (site.chart o : M → X)))
    (window : Set X) (inside : tsupport η ⊆ window ∩ (site.chart o).target)
    (source : X → ℝ) (cs : HasCompactSupport source)
    (hnear : ∀ z ∈ tsupport source, η =ᶠ[𝓝 z] fun _ ↦ 1) :
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ window ∩ (site.chart o).target ∧
      (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ ↦ 1) ∧
      ∀ (U V : M → Y) (sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U), ContMDiff IM 𝓘(ℝ,Y) ∞ V →
        tsupport U ⊆ (site.chart o).symm '' tsupport χ →
        tsupport V ⊆ (site.chart o).symm '' tsupport χ →
        let W := registeredHarmonicMode U V sU
        W.realField = (fun x ↦ θ x • U x) ∧ W.imagField = (fun x ↦ θ x • V x) ∧
        ContMDiff IM 𝓘(ℝ,Y) ∞ W.imagField ∧
        tsupport W.realField ∪ tsupport W.imagField ⊆ tsupport θ := by
  apply registered_harmonic_cutoff_core site o θ window source cs
  intro z hz
  filter_upwards [hnear z hz] with y hy
  have h : y ∈ window ∩ (site.chart o).target := inside (subset_tsupport η
    (show η y ≠ 0 by rw [show η y = 1 from hy]; exact one_ne_zero))
  refine ⟨h,?_⟩
  rw [gate,Set.indicator_of_mem ((site.chart o).map_target h.2),
    Function.comp_apply,(site.chart o).right_inv h.2]
  exact hy

/-- The already priced physical gate suffices even when its own
support extends past the chosen open solver window. -/
theorem exists_registered_harmonic_cutoff_of_physical_gate (site : Site) (o : L)
    (θ : M → ℝ) (window : Set X) (op : IsOpen window)
    (source : X → ℝ) (cs : HasCompactSupport source)
    (sub : tsupport source ⊆ window ∩ (site.chart o).target)
    (flat : ∀ z ∈ tsupport source, θ =ᶠ[𝓝 ((site.chart o).symm z)] fun _ ↦ 1) :
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ window ∩ (site.chart o).target ∧
      (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ ↦ 1) ∧
      ∀ (U V : M → Y) (sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U), ContMDiff IM 𝓘(ℝ,Y) ∞ V →
        tsupport U ⊆ (site.chart o).symm '' tsupport χ →
        tsupport V ⊆ (site.chart o).symm '' tsupport χ →
        let W := registeredHarmonicMode U V sU
        W.realField = (fun x ↦ θ x • U x) ∧ W.imagField = (fun x ↦ θ x • V x) ∧
        ContMDiff IM 𝓘(ℝ,Y) ∞ W.imagField ∧
        tsupport W.realField ∪ tsupport W.imagField ⊆ tsupport θ := by
  apply registered_harmonic_cutoff_core site o θ window source cs
  intro z hz
  have nearby := (flat z hz).comp_tendsto ((site.chart o).continuousAt_symm (sub hz).2)
  filter_upwards [(op.inter (site.chart o).open_target).mem_nhds (sub hz),nearby] with y hy hit
  exact ⟨hy,hit⟩

#print axioms registered_source_image_subset
#print axioms registered_gate_image_subset
#print axioms registered_harmonic_mode_in_gate
#print axioms exists_registered_harmonic_inner_gate
#print axioms exists_registered_harmonic_cutoff_of_physical_gate


end RegisteredSharedGate

section RegisteredGateSupports
variable {Cell : Type*} [Fintype Cell] {baseSite : Site} {U V Z : Weight} {i : Fin 3}
local notation "ModeVector" => CriticalEmbedding.E (criticalDim n)

/-- Only pure slots have raw amplitudes. The modes are the actual two
quadratures used by the next spectrum. -/
structure RegisteredGatedModes (G : RegisteredGridSpectrum baseSite U V Z i Cell)
    (θ : Cell → M → ℝ) (p : Fin G.count → QuarticModeField n M) where
  A : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 → M → ModeVector
  B : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 → M → ModeVector
  single : ∀ a (h : (mixedGridLabel G.labels a).support.card ≤ 1), (p a).realField = (fun x => θ (mixedGridCell G.labels a) x • A a h x) ∧
    (p a).imagField = (fun x => θ (mixedGridCell G.labels a) x • B a h x)
  mixed : ∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
    tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
      tsupport (G.partition (mixedGridCell G.labels a))

variable {G : RegisteredGridSpectrum baseSite U V Z i Cell} {θ : Cell → M → ℝ}
    {p : Fin G.count → QuarticModeField n M}

def RegisteredGatedModes.extra (d : RegisteredGatedModes G θ p) (c : Cell) : Set M :=
  {x | ∃ (a : Fin G.count) (h : (mixedGridLabel G.labels a).support.card ≤ 1),
    mixedGridCell G.labels a = c ∧ x ∈ tsupport (d.A a h) ∪ tsupport (d.B a h)}

theorem RegisteredGatedModes.in_room (d : RegisteredGatedModes G θ p)
    (body extra : Cell → Set M) (sub : ∀ c, tsupport (G.partition c) ⊆ body c)
    (keep : ∀ c, d.extra c ⊆ extra c) :
    ∀ a,
      let c := mixedGridCell G.labels a
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
        body c ∪ (tsupport (θ c) ∩ extra c) := by
  have hold (g : M → ℝ) (f : M → ModeVector) :
      tsupport (fun x => g x • f x) ⊆ tsupport g ∩ tsupport f := by
    apply subset_inter
    · apply closure_mono
      exact fun x hx hz => hx (by simp [hz])
    · apply closure_mono
      exact fun x hx hz => hx (by simp [hz])
  intro a c x hit
  by_cases h : (mixedGridLabel G.labels a).support.card ≤ 1
  · rw [(d.single a h).1,(d.single a h).2] at hit
    rcases hit with re | im
    · have t := hold (θ c) (d.A a h) re
      exact Or.inr ⟨t.1,keep c ⟨a,h,rfl,Or.inl t.2⟩⟩
    · have t := hold (θ c) (d.B a h) im
      exact Or.inr ⟨t.1,keep c ⟨a,h,rfl,Or.inr t.2⟩⟩
  · exact Or.inl (sub c (d.mixed a (by omega) hit))

/-- Choose the union after both outputs have been fixed. The original
joint receipt then applies to the resulting room at both returns. -/
theorem registered_fourth_count_of_gated_modes (baseSite : Site) (U : Weight)
    (cover : MixedPrimaryCover baseSite U) (chart : Cell → L)
    (part : SmoothPartitionOfUnity Cell IM M univ)
    (inside : ∀ c, tsupport (part c) ⊆ (baseSite.chart (chart c)).source)
    (body window : Cell → Set M) (sub : ∀ c, tsupport (part c) ⊆ body c)
    (θ : Cell → M → ℝ) (price : ℝ)
    (joint : ∀ extra : Cell → Set M,
      let room := fun c => body c ∪ (tsupport (θ c) ∩ extra c)
      (∀ c, room c ⊆ window c) ∧ ∀ c,
        let B := returnSourceRegion room window (returnSourceRegion room window (room c))
        ((U.occupiedModes B).card:ℝ) ≤ price ∧ ((U.occupiedLetters B).card:ℝ) ≤ price) :
    ∀ (v : Fin (RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).count → ℝ) (P : QuarticMeanField n M)
      (p : Fin (RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).count → QuarticModeField n M), RegisteredGatedModes (RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside) θ p →
      ∀ (w : Fin (RegisteredGridSpectrum.thirdPriceGrid baseSite U ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).hasLetterOrder v P p) chart part inside).count → ℝ) (Q : QuarticMeanField n M)
        (q : Fin (RegisteredGridSpectrum.thirdPriceGrid baseSite U ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).hasLetterOrder v P p) chart part inside).count → QuarticModeField n M), RegisteredGatedModes (RegisteredGridSpectrum.thirdPriceGrid baseSite U ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).hasLetterOrder v P p) chart part inside) θ q →
        ∀ (slots : Finset (Fin (RegisteredGridSpectrum.fourthPriceGrid baseSite U ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).pricedReturn v P p) ((RegisteredGridSpectrum.thirdPriceGrid baseSite U ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).hasLetterOrder v P p) chart part inside).pricedReturn w Q q) cover ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).hasLetterOrder v P p) ((RegisteredGridSpectrum.thirdPriceGrid baseSite U ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).hasLetterOrder v P p) chart part inside).hasLetterOrder w Q q) chart part inside).count)) (cells : Finset Cell),
          (∀ a ∈ slots, mixedGridCell (RegisteredGridSpectrum.fourthPriceGrid baseSite U ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).pricedReturn v P p) ((RegisteredGridSpectrum.thirdPriceGrid baseSite U ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).hasLetterOrder v P p) chart part inside).pricedReturn w Q q) cover ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).hasLetterOrder v P p) ((RegisteredGridSpectrum.thirdPriceGrid baseSite U ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).hasLetterOrder v P p) chart part inside).hasLetterOrder w Q q) chart part inside).labels a ∈ cells) →
          slots.card ≤ cells.card * (1+2*⌊price⌋₊)^4 ∧
          (slots.card:ℝ) ≤ (cells.card:ℝ) * (1+2*price)^4 := by
  intro v P p d₂ w Q q d₃ slots cells used
  let G₂ := RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside
  let V := G₂.pricedReturn v P p
  let G₃ := RegisteredGridSpectrum.thirdPriceGrid baseSite U V cover (G₂.hasLetterOrder v P p) chart part inside
  let Z := G₃.pricedReturn w Q q
  let G₄ := RegisteredGridSpectrum.fourthPriceGrid baseSite U V Z cover (G₂.hasLetterOrder v P p) (G₃.hasLetterOrder w Q q) chart part inside
  let extra := fun c => d₂.extra c ∪ d₃.extra c
  let room := fun c => body c ∪ (tsupport (θ c) ∩ extra c)
  obtain ⟨fits,caps⟩ := joint extra
  have left := d₂.in_room body extra sub (fun _ => Set.subset_union_left)
  have right := d₃.in_room body extra sub (fun _ => Set.subset_union_right)
  exact RegisteredGridSpectrum.fourth_count_of_placed_returns baseSite U cover chart part inside
    room window window (fun c => (sub c).trans Set.subset_union_left) price (fun c => (caps c).1)
    v P p (fun a => (left a).trans (fits (mixedGridCell G₂.labels a)))
    w Q q (fun a => (right a).trans (fits (mixedGridCell G₃.labels a)))
    slots cells used

#print axioms RegisteredGatedModes.in_room
#print axioms registered_fourth_count_of_gated_modes
end RegisteredGateSupports


end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end


noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers CriticalEmbedding.Phase1
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}

/-- The physical path used by ModeReady differentiates to the same
normalized strain that the ordinary solver reads. -/
theorem registered_metric_deriv_strain (F U : M → Y)
    (sF : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U)
    (σ : ℝ) (ob : OpenPartialHomeomorph M X) (u v z : X) :
    deriv (fun t : ℝ => quarticPacketComponent ob u v
      (inducedMetric (I:=IM) (fun x => F x + t • U x)) z) 0 / σ =
      quarticPacketComponent ob u v (linearStrain (I:=IM) σ F U) z := by
  change _ = σ⁻¹ * metricCrossTerm (I:=IM) F U (ob.symm z)
    (inverseChartTangent ob z u) (inverseChartTangent ob z v)
  rw [← deriv_actual_metric_path F U sF sU,div_eq_mul_inv,mul_comm]
  <;> rfl

/-- The ordinary solver uses x = c + d y. Return to the chart variable
without dropping the factor two or the homogeneous drift. -/
theorem registered_harmonic_offset_parts (F U V : M → Y) (σ : ℝ)
    (e : OpenPartialHomeomorph M X) (Ω : Set X) (c : X) {d : ℝ} (hd : 0 < d)
    (carrier : X → ℂ) (row rem rowDrift homDrift : X → X → X → ℂ)
    (residual : ∀ y u v : X,
      let x := c+d • y
      x ∈ Ω →
      let strain := fun f => quarticPacketComponent e u v (linearStrain (I:=IM) σ F f) x
      (strain U : ℂ)+Complex.I*(strain V : ℂ)-carrier x*row u v x =
        2*carrier x*rem u v y + carrier x*rowDrift u v x - 2*homDrift u v x) :
    let kernel := fun u v x => 2*carrier x*rem u v (d⁻¹ • (x-c))
    let drift := fun u v x => carrier x*rowDrift u v x - 2*homDrift u v x
    ∀ x ∈ Ω, ∀ u v : X,
      let strain := fun f => quarticPacketComponent e u v (linearStrain (I:=IM) σ F f) x
      (strain U : ℂ)+Complex.I*(strain V : ℂ)-carrier x*row u v x =
        kernel u v x + drift u v x := by
  intro kernel drift x hx u v strain
  let y := d⁻¹ • (x-c)
  have back : c+d • y = x := by
    dsimp only [y]
    rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    abel
  have got := residual y u v (by rwa [back])
  rw [back] at got
  exact got.trans (add_sub_assoc _ _ _)

/-- Transport both slots by the derivative of the owner chart composed
with the observer inverse. Off the overlap the actual metric path has
zero derivative, by the support of its real field. -/
theorem registered_observed_harmonic_parts
    (F U V : M → Y) (sF : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U)
    (σ : ℝ) (e ob : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas IM ∞ M) (ho : ob ∈ maximalAtlas IM ∞ M)
    (Ω : Set X) (inside : Ω ⊆ e.target) (placed : tsupport U ⊆ e.symm '' Ω)
    (carrier : X → ℂ) (row kernel drift : X → X → X → ℂ)
    (actual : ∀ x ∈ Ω, ∀ u v : X,
      let strain := fun f => quarticPacketComponent e u v (linearStrain (I:=IM) σ F f) x
      (strain U : ℂ)+Complex.I*(strain V : ℂ)-carrier x*row u v x =
        kernel u v x + drift u v x)
    (u v z : X) (hz : z ∈ ob.target) :
    deriv (fun t : ℝ => quarticPacketComponent ob u v
      (inducedMetric (I:=IM) (fun x => F x + t • U x)) z) 0 / σ -
      (observedIntegerCarrier e ob Ω carrier z * observedIntegerPrincipal e ob Ω row u v z).re =
      (observedIntegerPrincipal e ob Ω kernel u v z +
        observedIntegerPrincipal e ob Ω drift u v z).re := by
  by_cases hit : z ∈ integerModeSolveOverlap e ob Ω
  · let x := e (ob.symm z)
    let J := fderiv ℝ ((e : M → X) ∘ (ob.symm : X → M)) z
    have move : quarticPacketComponent ob u v (linearStrain (I:=IM) σ F U) z =
        quarticPacketComponent e (J u) (J v) (linearStrain (I:=IM) σ F U) x :=
      quarticPacketComponent_chart_transition e ob he ho (linearStrain (I:=IM) σ F U)
        z u v hz hit.1.2
    rw [registered_metric_deriv_strain F U sF sU,move]
    simp only [observedIntegerCarrier,observedIntegerPrincipal,if_pos hit]
    change quarticPacketComponent e (J u) (J v) (linearStrain (I:=IM) σ F U) x -
      (carrier x*row (J u) (J v) x).re = (kernel (J u) (J v) x + drift (J u) (J v) x).re
    have real := congrArg Complex.re (actual x hit.2 (J u) (J v))
    simpa only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero] using real
  · have outside : ob.symm z ∉ tsupport U := by
      intro active
      obtain ⟨x,hx,back⟩ := placed active
      have seen : ob.symm z ∈ e.source := by rw [← back]; exact e.map_target (inside hx)
      have here : e (ob.symm z) ∈ Ω := by rw [← back,e.right_inv (inside hx)]; exact hx
      exact hit ⟨⟨hz,seen⟩,here⟩
    have dead : deriv (fun t : ℝ => quarticPacketComponent ob u v
        (inducedMetric (I:=IM) (fun x => F x + t • U x)) z) 0 = 0 :=
      quarticMetricPath_off_support F U (ob.symm z) outside
        (inverseChartTangent ob z u) (inverseChartTangent ob z v)
    rw [dead]
    simp [observedIntegerCarrier,observedIntegerPrincipal,hit]

/-- Only the two transported complex jets and the movement estimate
remain to be priced. The real residual identity is derived on every
observer, including points outside the solving overlap. -/
theorem RegisteredGridSpectrum.modeReady_of_owner_parts
    {κ idx Cut : Type*} [DecidableEq κ] [Fintype Cut]
    {L : MixedPhysicalSite κ idx n M} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut)
    (data : QuarticComponentData n idx G.count) (a : Fin G.count)
    (P : QuarticModeField n M) (m : ℕ) (hw : data.wavelength a ≠ 0)
    (hc : ∀ b y, data.carrier b a y ≠ 0)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    (Ω : Set X) (inside : Ω ⊆ e.target) (placed : tsupport P.realField ⊆ e.symm '' Ω)
    (carrier : X → ℂ) (row kernel drift : X → X → X → ℂ)
    (matched : ∀ b y, y ∈ (L.chart b).target → ∀ u v,
      (data.carrier b a y * data.principal b a u v y).re =
        (observedIntegerCarrier e (L.chart b) Ω carrier y *
          observedIntegerPrincipal e (L.chart b) Ω row u v y).re)
    (actual : ∀ x ∈ Ω, ∀ u v : X,
      let strain := fun f => quarticPacketComponent e u v
        (linearStrain (I:=IM) L.σ L.reference f) x
      (strain P.realField : ℂ)+Complex.I*(strain P.imagField : ℂ)-carrier x*row u v x =
        kernel u v x + drift u v x)
    (move : ∀ b z, z ∈ L.obs b →
      NativePacketBound (L.chart b) z (m+2) L.δ P.realField (data.packetValue b z a))
    (jets : ∀ b z, z ∈ L.obs b → ∀ k ≤ m, ∀ u v : X,
      ∃ (O : Set X) (d₁ d₂ : Pos) (p q : ℝ),
        IsOpen O ∧ z ∈ O ∧
        ForcingJet k d₁ O {z} (observedIntegerPrincipal e (L.chart b) Ω kernel u v) p ∧
        ForcingJet k d₂ O {z} (observedIntegerPrincipal e (L.chart b) Ω drift u v) q ∧
        (max 1 (L.δ/(d₁:ℝ)))^k * (‖Complex.reCLM‖*p) +
          (max 1 (L.δ/(d₂:ℝ)))^k * (‖Complex.reCLM‖*q) ≤
            data.packetError b z k a * (‖u‖*‖v‖)) :
    data.ModeReady L.chart L.obs L.reference L.σ L.δ m a P := by
  apply G.modeReady_of_harmonic_parts data a P m hw hc move
  intro b z hz k hk u v
  let ob := L.chart b
  have ho : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale
  have seen : z ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _ hz
  obtain ⟨O,d₁,d₂,p,q,op,hit,left,right,pay⟩ := jets b z hz k hk u v
  have trim {d : Pos} {f : X → ℂ} {C : ℝ} (jet : ForcingJet k d O {z} f C) :
      ForcingJet k d (O ∩ ob.target) {z} f C :=
    ⟨jet.smooth.mono inter_subset_left,jet.budget.1.mono inter_subset_left,jet.budget.2.1,
      fun j hj y hy => jet.budget.2.2 j hj y hy⟩
  refine ⟨O ∩ ob.target,observedIntegerPrincipal e ob Ω kernel u v,
    observedIntegerPrincipal e ob Ω drift u v,d₁,d₂,p,q,op.inter ob.open_target,
    ⟨hit,seen⟩,?_,trim left,trim right,pay⟩
  intro y hy
  rw [matched b y hy.2 u v]
  exact registered_observed_harmonic_parts L.reference P.realField P.imagField
    L.smooth P.realSmooth L.σ e ob he ho Ω inside placed carrier row kernel drift actual u v y hy.2

#print axioms registered_metric_deriv_strain
#print axioms registered_harmonic_offset_parts
#print axioms registered_observed_harmonic_parts
#print axioms RegisteredGridSpectrum.modeReady_of_owner_parts
end CriticalEmbedding.Convergence
end
