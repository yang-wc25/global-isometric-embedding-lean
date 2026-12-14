import CriticalEmbedding.Feedback.HistoryFineReturnRead
import CriticalEmbedding.Feedback.HistoryFineReturnLedger
import CriticalEmbedding.Feedback.HistoryFineReturnGrowth

/-! # Consume the full-order split in the actual next observation book

The only new coefficient is a function of the fixed chart inventory,
the cost book and a previously purchased harmonic bound. Neither the
state, the installed fields nor the retained slots enter its definition.
The returned table keeps the very same material solve.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.RegisteredGridSpectrum
open Smoothing Installation Endpoint Correction.Phase1 Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

section Early
variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Module.Basis (Fin n) ℝ (E n))
  (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
  (r m : ℕ) (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
local notation "depthₛ" => (nativeGridFeedbackDepth n r)
local notation "ratesₛ" => (fun t : Fin 3 ↦ (raw t).buffered)
local notation "cutsₛ" => (nativeGridCountRate «ι» n)
local notation:max "pricesₛ" K:arg => (NativeGridSeedCosts.physicalAtlasPrices K atlas win.window win.closed win.inside r m)
local notation:max "bookₛ" K:arg => (prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M) j β basis m depthₛ ratesₛ (pricesₛ K) cutsₛ)
local notation:max "parₛ" K:arg => (pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) j β basis atlas win r m raw K)


def historyFineReturnExtra (t : Fin 2) (fixed : ℝ≥0) : ℝ≥0 :=
  let quote := pricesₛ cost
  let count := historyFineCellRate «ι» n quote.primaryCount
  let src := ((bookₛ cost).1 t.castSucc).positiveRate
  let rate := historyFineSingleRate src (quarticFeedbackBase m depthₛ t.castSucc) fixed 0
  quote.chart t * (count.times rate).coefficient

#print axioms historyFineReturnExtra

end Early

variable {«ι» Cut M : Type*} {S : Type} {n q : ℕ} [DecidableEq Cut] [Fintype Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Word" => MixedIntegerWord (ℕ⊕ℕ) «ι» S (E n) n q
local notation "Weight" => MixedPhysicalWeight (ℕ⊕ℕ) n M

variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Module.Basis (Fin n) ℝ (E n))
  {U V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M} {t : Fin 2} (site : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M)
  (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
local notation "live" => site.withMaterialPhases phase wave
local notation "ii" => t.castSucc
variable (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
local notation "grade₀" => (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) ii)
local notation "depthₛ" => (nativeGridFeedbackDepth n r)
local notation "orderₛ" => (quarticFeedbackSourceOrder m₀ depthₛ ii)
local notation "ratesₛ" => (fun t : Fin 3 ↦ (rawRates t).buffered)
local notation "windowsₛ" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "pricesₛ" => (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
local notation "countₛ" => (nativeGridCountRate «ι» n)
local notation "parsₛ" => (pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) j β basis site.atlas windowsₛ r m₀ rawRates cost)
local notation "tauₛ" => ((parsₛ).β+(parsₛ).η)
local notation "bookₛ" => (prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M) j β basis m₀ depthₛ ratesₛ pricesₛ countₛ)
local notation "offerₛ" => (prepaidGridReturn (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M) j β basis (ratesₛ ii) grade₀ depthₛ ((pricesₛ).det ii))

local notation "fineₛ" => (blockExponent r+2*(parsₛ).β)
local notation "sourceₛ" => ((bookₛ).1 ii).positiveRate

variable (A : RegisteredSplitStage (q:=q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
local notation "pairsₛ" => ((sourceₛ).times (offerₛ).2)
local notation "cutsₛ" => ForcingSeedRate.fixed countₛ
local notation "manyₛ" => mixedActiveSeedRate (t.val+2) (pricesₛ).primaryCount cutsₛ pairsₛ
local notation "lab" => mixedGridLabel A.spectrum.labels
local notation "cut" => mixedGridCell A.spectrum.labels
local notation "Index" => Fin A.spectrum.count
local notation "tabₛ" => (fun o => WeightCarrierTable.integer A.output.weight A.output.label ((live).phase o) ((live).wavelength o))

local notation "singleCount" => historyFineCellRate «ι» n (pricesₛ).primaryCount
local notation "finePower" => (site.amplitude^fineₛ)
local notation "meshFine" => (⟨Real.sqrt finePower,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)

theorem history_fine_return_installed
    (zero : (cost.mean 0).loss = 0)
    (initial : cost.primary.loss = cost.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ:ℕ):ℝ≥0))
    (reserve : ((8*(quarticFeedbackBase m₀ depthₛ 0+3):ℕ):ℝ≥0) ≤ (cost.mean 1).loss)
    (fixed : ℝ≥0) {s : ℕ} (steps : s ≤ 2*depthₛ+2)
    (actual : HistoryFineReceipts j β basis site phase wave r m₀ rawRates cost A)
    (cover : MixedPrimaryCover (live) U)
    (rooms : roomPaletteBound site phase wave A.spectrum cover)
    (overlap : ∀ x, (A.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (charged : cover.countRate ≤ (pricesₛ).primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ ((pricesₛ).primaryCount.loss:ℝ)*tauₛ)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (unique : Injective (fun c => (A.spectrum.origin c,idx c)))
    (sourceBody : ∀ c, A.spectrum.body c =
      site.chart (A.spectrum.origin c) '' tsupport (A.spectrum.partition c))
    (width : site.exponent = fineₛ)

    (one : HistoryHarmonicReceipts j β basis site phase wave r m₀ rawRates cost A
      origin mesh idx fixed ((s+1:ℕ):ℝ≥0)) :
    let extra := historyFineReturnExtra (q:=q) j β basis site.atlas windowsₛ r m₀ rawRates cost t fixed
    let next := historyFineReturnBook cost t extra
    let B := historyFineReturnStage j β basis r m₀ rawRates cost site phase wave t extra A
    let after := next.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let table := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M) j β basis m₀ depthₛ ratesₛ after countₛ
    let par := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) j β basis site.atlas windowsₛ r m₀ rawRates next
    B.spectrum = A.spectrum ∧ B.output = A.output ∧ B.mean.value = A.mean.value ∧
      B.mean.error = A.mean.error ∧
    par = parsₛ ∧
    (∀ a, a < t.succ → table.2 a = (bookₛ).2 a) ∧
    table.1 ii = (bookₛ).1 ii ∧
    (∀ fraction : Pos,
      pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=q) j β basis site.atlas windowsₛ r m₀ rawRates next fraction =
      pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=q) j β basis site.atlas windowsₛ r m₀ rawRates cost fraction) ∧
    ∀ k : Fin 3, ii < k → ∀ b z, z ∈ site.obs b →
      (live).observedVelocityWindow B.output b (quarticFeedbackSourceOrder m₀ depthₛ k)
        meshFine (table.2 t.succ) tauₛ (t.val+1) z := by
  intro extra next B after table par
  let growth : ℝ≥0 := (s+1:ℕ)
  let rate := historyFineSingleRate sourceₛ grade₀ fixed growth
  have charge : ((singleCount).times rate).loss ≤ max (cost.mean t).loss (manyₛ).loss := by
    change 0+(pricesₛ).primaryCount.loss + ((sourceₛ).loss + growth) ≤ _
    rw [zero_add]
    exact history_fine_return_loss (q:=q) j β basis site.atlas windowsₛ r m₀ rawRates cost
      zero initial reserve t steps
  have paid := history_fine_return_book (q:=q) j β basis site.atlas windowsₛ r m₀ rawRates cost
    t singleCount rate
  have params := history_fine_return_parameters (q:=q) j β basis site.atlas windowsₛ r m₀ rawRates cost
    t extra
  have eq : table.2 t.succ =
      (cost.mean t).plus ((ForcingSeedRate.fixed ((pricesₛ).chart t)).times
        (((singleCount).times rate).plus manyₛ)) := paid.2.2.2 charge
  refine ⟨rfl,rfl,rfl,rfl,params.1,params.2.1,params.2.2.1,params.2.2.2.1,?_⟩
  rw [eq]
  exact history_fine_return_read j β basis site phase wave r m₀ rawRates cost A
    actual cover rooms overlap charged loss origin mesh idx unique sourceBody width fixed growth one

#print axioms history_fine_return_installed

end CriticalEmbedding.Convergence.RegisteredGridSpectrum
