import CriticalEmbedding.Feedback.HistoryReturnWindows
import CriticalEmbedding.Feedback.HistoryReturnDiscount

/-! # Fund the actual one-letter slots

Use the number of active supported harmonics in the receiving chart.
The only scalar thresholds use the quoted chart, source and counting
prices. The fields and their supports occur after this purchase.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.RegisteredGridSpectrum
open Smoothing Installation Endpoint Correction.Phase1 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {κ «ι» Cut M : Type*} {n : ℕ} [DecidableEq κ] [DecidableEq Cut] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Weight" => MixedPhysicalWeight κ n M

theorem history_return_bill (primary source : ForcingSeedRate) (i : Fin 3)
    (price : ℝ≥0) :
    ∃ limit : Pos, ∀ τ : ℝ, 0 ≤ τ →
    ∀ extra : ℝ≥0, (primary.loss:ℝ)*τ + ((source.loss:ℝ)+(extra:ℝ))*τ ≤ 1/80 →
    ∀ (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ),
    site.amplitude ≤ (limit:ℝ) →
    let live := site.withMaterialPhases phase wave
    let velocity := (source.times ⟨price,extra⟩).value site.amplitude site.δ τ i.succ.val
    let error := (price:ℝ)*site.amplitude^(historyReturnDecay i)
    ∀ {U V Z : Weight} (G : RegisteredGridSpectrum live U V Z i Cut)
      (cover : MixedPrimaryCover live U),
    roomPaletteBound site phase wave G cover →
    cover.countRate ≤ primary.coefficient → (cover.loss:ℝ) ≤ (primary.loss:ℝ)*τ →
    ∀ (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ),
    Injective (fun c => (G.origin c,idx c)) →
    ∀ p : Fin G.count → QuarticModeField n M,
    (∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh
      (G.origin c) (idx c)) →
    (∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh
      (G.origin c) (idx c)) →
    2*materialGridRadius n mesh ≤ site.atlas.radius →
    let cell := mixedGridCell G.labels
    let keep := fun a => (mixedGridLabel G.labels a).support.card ≤ 1
    (∀ a, keep a →
      let c := cell a
      let z := nativeGridCenter (origin (G.origin c)) mesh (idx c)
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
        (site.chart (G.origin c)).symm '' ball z (materialGridRadius n mesh)) →
    ∀ (data : QuarticComponentData n «ι» G.count) (m : ℕ),
    (∀ b z, z ∈ site.obs b → ∀ a, keep a → (site.chart b).symm z ∈ historyReturnWindow G p (cell a) →
      data.packetValue b z a ≤ velocity ∧ ∀ k ≤ m, data.packetError b z k a ≤ error) →
    quarticModeBill live i.succ m (G.windowPrices data (historyReturnWindow G p)) keep := by
  let count := historyFineCellRate «ι» n primary
  obtain ⟨limit,buy⟩ := history_return_harmonic_gate count source i price
  refine ⟨limit,?_⟩
  intro τ tn extra paid site phase wave entered live velocity error U V Z G cover rooms charged loss
    origin mesh idx unique p body mask fits cell keep placed data m prices
  have nn : 0 ≤ site.δ := Real.rpow_nonneg site.positive.le _
  have allowance : (count.loss:ℝ)*τ + ((source.loss:ℝ)+(extra:ℝ))*τ ≤ 1/80 := by
    change ((0+primary.loss:ℝ≥0):ℝ)*τ + _ ≤ _
    rw [zero_add]
    exact paid
  have early := buy site.amplitude site.δ τ site.positive entered nn tn extra allowance
  let W := historyReturnWindow G p
  apply quarticModeBill_of_active_prices
  intro b z hz
  let x := (site.chart b).symm z
  let active := Finset.univ.filter (fun a : Fin G.count => keep a ∧ x ∈ W (cell a))
  let scale := (Real.sqrt site.amplitude)^(i.succ.val+1)
  have sn : 0 ≤ scale := pow_nonneg (Real.sqrt_nonneg _) _
  have pn : 0 ≤ velocity :=
    (source.times ⟨price,extra⟩).value_nonneg site.positive.le nn _ _
  have en : 0 ≤ error := mul_nonneg price.property (Real.rpow_nonneg site.positive.le _)
  have countBound := history_return_count site phase wave G cover rooms τ primary charged loss
    origin mesh idx unique p body mask fits placed x
  have both := early active.card countBound
  refine ⟨active,active.card,scale*velocity,scale*error,
    fun _ ha => (Finset.mem_filter.mp ha).2.1,le_rfl,?_,?_,
    mul_nonneg sn pn,mul_nonneg sn en,both.1,both.2⟩
  · intro a ha off
    have outside : (live.chart b).symm z ∉ W (cell a) :=
      fun hit => off (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hit⟩)
    simp only [RegisteredGridSpectrum.windowPrices,if_neg outside,implies_true,and_self]
  · intro a ha
    obtain ⟨_,selected,hit⟩ := Finset.mem_filter.mp ha
    have inside : (live.chart b).symm z ∈ W (cell a) := hit
    obtain ⟨left,right⟩ := prices b z hz a selected hit
    simp only [RegisteredGridSpectrum.windowPrices,if_pos inside]
    exact ⟨mul_le_mul_of_nonneg_left left sn,fun k hk => mul_le_mul_of_nonneg_left (right k hk) sn⟩

#print axioms history_return_bill

end CriticalEmbedding.Convergence.RegisteredGridSpectrum
