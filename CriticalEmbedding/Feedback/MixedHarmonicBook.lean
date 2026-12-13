import CriticalEmbedding.Feedback.SignedHarmonicSlots
import CriticalEmbedding.Feedback.SplitVelocity

noncomputable section
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {κ «ι» J S F M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Row" => κ →₀ ℤ
local notation "Pos" => {t : ℝ // 0 < t}

local notation "Word" => MixedIntegerWord κ «ι» S F n q

open Correction.IntegerCarriers
open scoped Classical
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 13000

variable {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)
  (site : (MixedPhysicalSite κ «ι» n M)) (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ)
  (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
local notation "L" => site.withMaterialPhases phase wave
local notation "d" => nativeGridFeedbackDepth n r
local notation "Q" => rawCost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "R" => (fun i : Fin 3 ↦ (rawRates i).buffered)
local notation "P" => nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R Q (nativeGridCountRate «ι» n)
local notation "τ" => ((P).β+(P).η)
local notation "book" => prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d R Q (nativeGridCountRate «ι» n)
local notation "order" => quarticFeedbackSourceOrder m d
local notation "grade" => quarticFeedbackBase m d
local notation "coarse" => (blockExponent r)
local notation "fine" => (blockExponent r+2*(P).β)
local notation "coarseRadius" => Real.sqrt (site.amplitude^coarse)

variable {i : Fin 2}
local notation "cuts" => ForcingSeedRate.fixed (nativeGridCountRate «ι» n)
local notation "indexDepth" => (if i = 0 then d-520 else d)
local notation "slot" => (prepaidGridReturn (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
  j β basis (R i.castSucc) (grade i.castSucc) indexDepth ((Q).det i.castSucc)).2
local notation "sourceFee" => ((book).1 i.castSucc).positiveRate
local notation "modeFee" => (sourceFee).times slot
local notation "mixedFee" => mixedActiveSeedRate (i.val+2) (Q).primaryCount cuts modeFee


/-- Combining the single count with its purchased tariff never changes
the loss of the elected output. The mean reserve therefore changes
only the coefficient and leaves every earlier observer untouched. -/
theorem registered_gaussian_split_reserve (factor fixed : ℝ≥0) :
    let count := (ForcingSeedRate.fixed factor).times (Q).primaryCount
    let rate := (sourceFee).times (registeredGaussianSlot (grade i.castSucc) fixed)
    let combined := (count.times rate).plus mixedFee
    let fee := (rawCost.mean i).plus ((ForcingSeedRate.fixed ((Q).chart i)).times combined)
    let old := (book).2 i.succ
    let extra := ((fee.coefficient:ℝ) - (old.coefficient:ℝ)).toNNReal
    let K := rawCost.registeredSplitReserve i extra
    let bought := K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let later := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m d R bought
      (nativeGridCountRate «ι» n)
    nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis r m R bought (nativeGridCountRate «ι» n) = P ∧
    (∀ a : Fin 3, a < i.succ → later.2 a = (book).2 a) ∧
    (later.2 i.succ).coefficient = old.coefficient+extra ∧
    (later.2 i.succ).loss = old.loss ∧
    fee.loss ≤ old.loss ∧ (∀ (W : Weight) o N v prior z,
      (L).observedVelocityWindow W o N v fee τ prior z →
      (L).observedVelocityWindow W o N v (later.2 i.succ) τ prior z) := by
  intro count rate combined fee old extra K bought later
  have loss : fee.loss ≤ old.loss := registered_split_return_loss
    (q:=q) (j:=j) (β:=β) (basis:=basis) (site:=site) (r:=r) (m:=m)
    (rawRates:=rawRates) (rawCost:=rawCost) (i:=i) count rate
    (by change 0 + (Q).primaryCount.loss ≤ (Q).primaryCount.loss; exact (zero_add _).le) le_rfl
  obtain ⟨par,past,coeff,power,move⟩ := registered_split_observer_reserve
    (q:=q) (j:=j) (β:=β) (basis:=basis) (site:=site) (phase:=phase) (wave:=wave) (r:=r) (m:=m)
    (rawRates:=rawRates) (rawCost:=rawCost) i fee
  exact ⟨par,past,coeff,power,loss,move loss⟩


/-- Only one primary count is used by a single-letter room. This is
the exact spare exponent before comparison with the mean entry. -/
theorem registered_gaussian_loss_iff (factor : ℝ≥0) (rate : ForcingSeedRate) :
    let count := (ForcingSeedRate.fixed factor).times (Q).primaryCount
    (count.times rate).loss ≤ (mixedFee).loss ↔
      rate.loss ≤ (sourceFee).loss + ((grade i.castSucc+2:ℕ):ℝ≥0) +
        ((i.val+1:ℕ):ℝ≥0)*(Q).primaryCount.loss := by
  intro count
  have s : (slot).loss = ((grade i.castSucc+2:ℕ):ℝ≥0) := (prepaidGridReturn_spec (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis (R i.castSucc) (grade i.castSucc) indexDepth ((Q).det i.castSucc)).2
  change (0+(Q).primaryCount.loss)+rate.loss ≤
    (0+((i.val+2:ℕ):ℝ≥0)*(Q).primaryCount.loss)+((sourceFee).loss+(slot).loss) ↔ _
  rw [s,zero_add,zero_add]
  have eq : ((i.val+2:ℕ):ℝ≥0)*(Q).primaryCount.loss +
      ((sourceFee).loss+((grade i.castSucc+2:ℕ):ℝ≥0)) =
      (Q).primaryCount.loss + ((sourceFee).loss+((grade i.castSucc+2:ℕ):ℝ≥0) +
        ((i.val+1:ℕ):ℝ≥0)*(Q).primaryCount.loss) := by
    push_cast
    ring
  rw [eq]
  simp only [add_le_add_iff_left,add_le_add_iff_right]

theorem ForcingSeedRate.Pays.registered_growth {incoming : ForcingSeedRate}
    {h δ τ₀ seed : ℝ} {k : ℕ} (paid : incoming.Pays h δ τ₀ k seed)
    (hp : 0 < h) (dp : 0 < δ) (growth : ℝ≥0) :
    (incoming.times ⟨1,growth⟩).Pays h δ τ₀ k (seed*h^(-(growth:ℝ)*τ₀)) := by
  have price : (⟨1,growth⟩ : ForcingSeedRate).Pays h δ τ₀ 0 (h^(-(growth:ℝ)*τ₀)) :=
    ⟨Real.rpow_nonneg hp.le _,by simp [ForcingSeedRate.value]⟩
  exact paid.mul hp dp price

theorem registered_gaussian_growth_reserve (factor fixed growth : ℝ≥0)
    (room : growth ≤ ((i.val+1:ℕ):ℝ≥0)*(Q).primaryCount.loss) :
    let count := (ForcingSeedRate.fixed factor).times (Q).primaryCount
    let rate := ((sourceFee).times ⟨1,growth⟩).times (registeredGaussianSlot (grade i.castSucc) fixed)
    let combined := (count.times rate).plus mixedFee
    let fee := (rawCost.mean i).plus ((ForcingSeedRate.fixed ((Q).chart i)).times combined)
    let old := (book).2 i.succ
    let extra := ((fee.coefficient:ℝ) - (old.coefficient:ℝ)).toNNReal
    let K := rawCost.registeredSplitReserve i extra
    let bought := K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let later := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m d R bought
      (nativeGridCountRate «ι» n)
    nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis r m R bought (nativeGridCountRate «ι» n) = P ∧
    (∀ a : Fin 3, a < i.succ → later.2 a = (book).2 a) ∧
    (later.2 i.succ).coefficient = old.coefficient+extra ∧
    (later.2 i.succ).loss = old.loss ∧
    fee.loss ≤ old.loss ∧ (∀ (W : Weight) o N v prior z,
      (L).observedVelocityWindow W o N v fee τ prior z →
      (L).observedVelocityWindow W o N v (later.2 i.succ) τ prior z) := by
  intro count rate combined fee old extra K bought later
  have within : (count.times rate).loss ≤ (mixedFee).loss := by
    apply (registered_gaussian_loss_iff (q:=q) (j:=j) (β:=β) (basis:=basis)
      (site:=site) (r:=r) (m:=m) (rawRates:=rawRates) (rawCost:=rawCost) (i:=i) factor rate).2
    change (sourceFee).loss + growth + ((grade i.castSucc+2:ℕ):ℝ≥0) ≤ _
    rw [add_right_comm]
    exact add_le_add le_rfl room
  have loss : fee.loss ≤ old.loss := by
    let full := (prepaidGridReturn (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis (R i.castSucc) (grade i.castSucc) d ((Q).det i.castSucc)).2
    let chart := ForcingSeedRate.fixed ((Q).chart i)
    let before := mixedActiveSeedRate (i.val+2) (Q).primaryCount cuts (chart.times ((sourceFee).times full))
    have oldEq : (book).2 i.succ = (rawCost.mean i).plus before := by fin_cases i <;> rfl
    have s : (slot).loss = ((grade i.castSucc+2:ℕ):ℝ≥0) := (prepaidGridReturn_spec (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis (R i.castSucc) (grade i.castSucc) indexDepth ((Q).det i.castSucc)).2
    have eq : (slot).loss = full.loss := s.trans (prepaidGridReturn_spec (κ:=κ) («ι»:=«ι»)
      (q:=q) (M:=M) j β basis (R i.castSucc) (grade i.castSucc) d ((Q).det i.castSucc)).2.symm
    let head := (cuts).loss+((i.val+2:ℕ):ℝ≥0)*(Q).primaryCount.loss
    have prior : chart.loss + (mixedFee).loss = before.loss := by
      change chart.loss + (head + ((sourceFee).loss + (slot).loss)) =
        head + (chart.loss + ((sourceFee).loss + full.loss))
      rw [eq]
      exact (add_left_comm _ _ _)
    unfold old
    rw [oldEq]
    change max (rawCost.mean i).loss (chart.loss+max (count.times rate).loss (mixedFee).loss) ≤
      max (rawCost.mean i).loss before.loss
    rw [max_eq_right within,prior]
  obtain ⟨par,past,coeff,power,move⟩ := registered_split_observer_reserve
    (q:=q) (j:=j) (β:=β) (basis:=basis) (site:=site) (phase:=phase) (wave:=wave) (r:=r) (m:=m)
    (rawRates:=rawRates) (rawCost:=rawCost) i fee
  exact ⟨par,past,coeff,power,loss,move loss⟩

#print axioms registered_gaussian_growth_reserve
#print axioms registered_gaussian_split_reserve

/-- The count uses the actual expanded grid balls. The harmonic growth
uses exactly the loss left after paying a single primary count. No state
or chosen grid enters the two quoted coefficients. -/
def registeredCoarseSplitPrice (prices : NativeGridSeedCosts) (fixed : Fin 2 → ℝ≥0)
    (t : Fin 2) : ForcingSeedRate :=
  let prior := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis m d R prices (nativeGridCountRate «ι» n)
  let source := (prior.1 t.castSucc).positiveRate
  let depth₀ := if t = 0 then d-520 else d
  let word := (prepaidGridReturn (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis (R t.castSucc) (grade t.castSucc) depth₀ (prices.det t.castSucc)).2
  let mixed := mixedActiveSeedRate (t.val+2) prices.primaryCount cuts (source.times word)
  let factor : ℝ≥0 := ⟨8*((Fintype.card «ι»:ℝ)*(2*(Real.sqrt (n:ℝ)+1)+5)^n),by positivity⟩
  let count := (ForcingSeedRate.fixed factor).times prices.primaryCount
  let growth := ((t.val+1:ℕ):ℝ≥0)*prices.primaryCount.loss
  let rate := (source.times ⟨1,growth⟩).times (registeredGaussianSlot (grade t.castSucc) (fixed t))
  let combined := (count.times rate).plus mixed
  (rawCost.mean t).plus ((ForcingSeedRate.fixed (prices.chart t)).times combined)

local notation "coarseFees" => registeredCoarseSplitPrice (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
  j β basis r m rawRates rawCost Q

include phase wave in
theorem registered_coarse_split_loss (fixed : Fin 2 → ℝ≥0) :
    ∀ t : Fin 2, (coarseFees fixed t).loss ≤ ((book).2 t.succ).loss := by
  intro t
  let factor : ℝ≥0 := ⟨8*((Fintype.card «ι»:ℝ)*(2*(Real.sqrt (n:ℝ)+1)+5)^n),by positivity⟩
  exact (registered_gaussian_growth_reserve (q:=q) (j:=j) (β:=β) (basis:=basis)
    (site:=site) (phase:=phase) (wave:=wave) (r:=r) (m:=m) (rawRates:=rawRates) (rawCost:=rawCost)
    (i:=t) factor (fixed t) (((t.val+1:ℕ):ℝ≥0)*(Q).primaryCount.loss) le_rfl).2.2.2.2.1

variable {U V Z : MixedPhysicalWeight κ n M}
  (A : RegisteredSplitStage (q:=q) j β basis site phase wave r m rawRates rawCost U V Z i.castSucc Cut)

local notation "Out" => A.output
local notation "G" => A.spectrum
local notation "Index" => Fin (G).count
local notation "cell" => mixedGridCell (G).labels
local notation "label" => mixedGridLabel (G).labels
local notation "many" => (fun a : Index => 2 ≤ (label a).support.card)
local notation "single" => (fun a : Index => (label a).support.card ≤ 1)
local notation "tab" => (fun o => WeightCarrierTable.integer (Out).weight (Out).label ((L).phase o) ((L).wavelength o))

/-- Place each single mode in the expanded ball of its selected cell.
Use the true width of each returned row and change to the coarse
observation width only after charging the row. -/
theorem RegisteredSplitStage.coarse_gaussian_observation
    (fixed : Fin 2 → ℝ≥0) (width : site.exponent = fine)
    (cover : MixedPrimaryCover L U)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    (overlap : ∀ x, ((G).partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (charged : cover.countRate ≤ (Q).primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ ((Q).primaryCount.loss:ℝ)*τ)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (unique : Injective (fun c => ((G).origin c,idx c)))
    (source : Index → «ι») (domain samples body : Index → Set X)
    (geometry : ∀ a, IsOpen (domain a) ∧ body a ⊆ samples a ∧ samples a ⊆ domain a ∧
      domain a ⊆ (site.chart (source a)).target ∧ (site.chart (source a)).symm '' body a ⊆ site.window (source a))
    (support : ∀ a, tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆
      (site.chart (source a)).symm '' body a)
    (mask : ∀ a, many a → (site.chart (source a)).symm '' body a ⊆ tsupport ((G).partition (cell a)))
    (located : ∀ a, single a → (tsupport ((G).partition (cell a))).Nonempty ∧
      ∀ p ∈ (site.chart (source a)).symm '' body a,
        site.chart ((G).origin (cell a)) p ∈ Metric.closedBall
          (nativeGridCenter (origin ((G).origin (cell a))) mesh (idx (cell a))) (materialGridRadius n mesh)) :
    let N := order 2
    let v : Pos := ⟨coarseRadius,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let jets := fun (a : Index) (u : Pos) (amount : ℝ) =>
      let e := site.chart (source a)
      ForcingJet N u (domain a) (samples a)
        (fun x => (fullIntegerVelocityOperators (tab (source a)) e x (some a)).1) amount ∧
      ForcingJet N u (domain a) (samples a)
        (fun x => (fullIntegerVelocityOperators (tab (source a)) e x (some a)).2) amount
    let growth := ((i.val+1:ℕ):ℝ≥0)*(Q).primaryCount.loss
    let seed := (sourceFee).value site.amplitude site.δ τ i.val
    (∀ a, single a → ∃ (x : ℝ) (u : Pos) (f : ℝ), (x = coarse ∨ x = fine) ∧
      site.amplitude^x ≤ 2*(u:ℝ)^2 ∧ jets a u f ∧
      (u:ℝ)^3*f ≤ seed*site.amplitude^(-(growth:ℝ)*τ)*(fixed i:ℝ)) →
    (∀ a, many a → ∃ x : ℝ, ∃ f : ℝ, (x = coarse ∨ x = fine) ∧
      f ≤ seed*(slot).value site.amplitude site.δ 0 1 ∧
      jets a ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ f) →
    ∀ b z, z ∈ site.obs b →
      (L).observedVelocityWindow Out b N v (coarseFees fixed i) τ (i.val+1) z := by
  intro N v jets growth seed harmonic mixed b z hz
  let p := (site.chart b).symm z
  let cells := Finset.univ.filter (fun c : Cut => (tsupport ((G).partition c)).Nonempty ∧
    site.chart ((G).origin c) p ∈ Metric.closedBall
      (nativeGridCenter (origin ((G).origin c)) mesh (idx c)) (materialGridRadius n mesh))
  have placed (a : Index) (ha : single a)
      (hit : p ∈ (site.chart (source a)).symm '' body a) : cell a ∈ cells :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(located a ha).1,(located a ha).2 p hit⟩
  have cellPrice := RegisteredSplitStage.harmonic_return_cells j β basis site phase wave r m rawRates rawCost
    A cover rooms charged loss origin mesh idx unique p cells (fun _ hc => (Finset.mem_filter.mp hc).2)
  let factor : ℝ≥0 := ⟨8*((Fintype.card «ι»:ℝ)*(2*(Real.sqrt (n:ℝ)+1)+5)^n),by positivity⟩
  let count := (ForcingSeedRate.fixed factor).times (Q).primaryCount
  let rate := ((sourceFee).times ⟨1,growth⟩).times (registeredGaussianSlot (grade i.castSucc) (fixed i))
  have later : i.castSucc < (2:Fin 3) := by fin_cases i <;> decide
  have below : N ≤ grade i.castSucc+2 := quarticFeedback_earlier_order m d i.castSucc 2 later
  refine RegisteredSplitStage.observed_split_return j β basis site phase wave r m rawRates rawCost
    A cover rooms overlap charged loss 2 later coarse (Or.inl rfl) b z hz source domain samples body
    geometry support mask count rate cells placed cellPrice ?_ ?_
  · intro a ha
    obtain ⟨x,u,f,band,span,⟨first,second⟩,bound⟩ := harmonic a ha
    have inside : site.δ ≤ site.amplitude^x := by
      change site.amplitude^site.exponent ≤ site.amplitude^x
      apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      rw [width]
      rcases band with h | h
      · rw [h]
        linarith only [(P).beta_pos]
      · exact h.le
    have dp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
    have paid : (sourceFee).Pays site.amplitude site.δ τ i.val seed :=
      ⟨(sourceFee).value_nonneg site.positive.le dp.le _ _,le_rfl⟩
    exact ⟨_,⟨first.change_width (v:=v) le_rfl Subset.rfl Subset.rfl,
      second.change_width (v:=v) le_rfl Subset.rfl Subset.rfl⟩,
      registered_gaussian_across_bands (e:=coarse) (x:=x) (y:=coarse) (β:=(P).β) (η:=(P).η)
        site.positive site.small dp (P).beta_pos.le (P).eta_pos.le band (Or.inl rfl)
        inside u.property span _ (fixed i) below (paid.registered_growth site.positive dp growth)
        first.budget.2.1 bound⟩
  · intro a ha
    obtain ⟨x,f,band,upper,first,second⟩ := mixed a ha
    exact ⟨x,f,band,first.budget.2.1,upper,
      first.change_width (v:=v) le_rfl Subset.rfl Subset.rfl,
      second.change_width (v:=v) le_rfl Subset.rfl Subset.rfl⟩

#print axioms registered_coarse_split_loss
#print axioms RegisteredSplitStage.coarse_gaussian_observation
section MixedGridChargedReturn

local notation:max "baseAt" sh:arg => ((mixedGridWord L (G).labels (G).origin sh) : Index → Word)
local notation "maskAt" => (fun a : Index => fun y : X =>
  (G).partition (cell a) ((site.chart ((G).origin (cell a))).symm y))
local notation:max "entryAt" sh:arg => (fun a : Index =>
  (baseAt sh a).prepaidMaterialCell j L U V Z i.castSucc (maskAt a) (order i.castSucc)
    ((Q).mask i.castSucc) ((book).2 0) ((book).2 1) ((book).2 2) τ)
local notation "entryOrder" => (grade i.castSucc+3+indexDepth)

set_option maxHeartbeats 68000000 in
/-- Actual mixed and singleton costs at every later observer. All active
cells are counted using their original centre and the enlarged harmonic
radius. The extra mean coefficient preserves both the parameters and
every prior entry of the velocity book. -/
theorem RegisteredSplitStage.mixed_gaussian_book
    (shape : Cut → Row → Word)
    (blank : ∀ a, many a → (R i.castSucc).words j β basis
      ({(baseAt shape a).blank with seed := 1} : Word) (site.chart ((G).origin (cell a)))
      site.G site.slope site.amplitude entryOrder)
    (outer : ∀ a, many a → (baseAt shape a).domain ∩ tsupport (maskAt a) ⊆ (baseAt shape a).outerBody)
    (inside : ∀ a, many a → (site.chart ((G).origin (cell a))).symm '' (baseAt shape a).outerBody ⊆
      site.window ((G).origin (cell a)))
    (bands : ∀ a, many a → (baseAt shape a).exponent = coarse ∨ (baseAt shape a).exponent = fine)
    (rows : ∀ a, many a →
      let D₀ := entryAt shape a
      let e := site.chart D₀.source
      let T := tab D₀.source
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' D₀.body ∧
      ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed*(slot).value site.amplitude site.δ 0 1 ∧
        ∀ N ≤ grade i.castSucc+2, ∀ v : Pos,
          let fee := (max 1 ((v:ℝ)/Real.sqrt (site.amplitude^D₀.exponent)))^N*f
          ForcingJet N v D₀.domain D₀.samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).1) fee ∧
          ForcingJet N v D₀.domain D₀.samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) fee)
    (fixed : Fin 2 → ℝ≥0) (width : site.exponent = fine)
    (cover : MixedPrimaryCover L U)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    (overlap : ∀ x, ((G).partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (charged : cover.countRate ≤ (Q).primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ ((Q).primaryCount.loss:ℝ)*τ)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (unique : Injective (fun c => ((G).origin c,idx c)))
    (source : Index → «ι») (domain samples body : Index → Set X)
    (geometry : ∀ a, single a → IsOpen (domain a) ∧ body a ⊆ samples a ∧ samples a ⊆ domain a ∧
      domain a ⊆ (site.chart (source a)).target ∧ (site.chart (source a)).symm '' body a ⊆ site.window (source a))
    (support : ∀ a, single a → tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆
      (site.chart (source a)).symm '' body a)
    (located : ∀ a, single a → (tsupport ((G).partition (cell a))).Nonempty ∧
      ∀ p ∈ (site.chart (source a)).symm '' body a,
        site.chart ((G).origin (cell a)) p ∈ Metric.closedBall
          (nativeGridCenter (origin ((G).origin (cell a))) mesh (idx (cell a))) (materialGridRadius n mesh)) :

    let fee := coarseFees fixed i
    let old := (book).2 i.succ
    let extra := ((fee.coefficient:ℝ) - (old.coefficient:ℝ)).toNNReal
    let K := rawCost.registeredSplitReserve i extra
    let bought := K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let later := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m d R bought
      (nativeGridCountRate «ι» n)
    nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis r m R bought (nativeGridCountRate «ι» n) = P ∧
    (∀ a : Fin 3, a < i.succ → later.2 a = (book).2 a) ∧
    (later.2 i.succ).coefficient = old.coefficient+extra ∧
    (later.2 i.succ).loss = old.loss ∧
    ∀ k : Fin 3, i.castSucc < k →
    let N := order k
    let jets := fun (a : Index) (u : Pos) (amount : ℝ) =>
      let e := site.chart (source a)
      ForcingJet N u (domain a) (samples a)
        (fun x => (fullIntegerVelocityOperators (tab (source a)) e x (some a)).1) amount ∧
      ForcingJet N u (domain a) (samples a)
        (fun x => (fullIntegerVelocityOperators (tab (source a)) e x (some a)).2) amount
    let growth := ((i.val+1:ℕ):ℝ≥0)*(Q).primaryCount.loss
    let seed := (sourceFee).value site.amplitude site.δ τ i.val
    (∀ a, single a → ∃ (x : ℝ) (u : Pos) (f : ℝ), (x = coarse ∨ x = fine) ∧
      site.amplitude^x ≤ 2*(u:ℝ)^2 ∧ jets a u f ∧
      (u:ℝ)^3*f ≤ seed*site.amplitude^(-(growth:ℝ)*τ)*(fixed i:ℝ)) →
    ∀ y : ℝ, (y = coarse ∨ y = fine) →
    let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ b z, z ∈ site.obs b →
      (L).observedVelocityWindow Out b N v (later.2 i.succ) τ (i.val+1) z := by
  intro fee old extra K bought later
  have purchased := registered_split_observer_reserve (q:=q) j β basis site phase wave r m
    rawRates rawCost i fee
  refine ⟨purchased.1,purchased.2.1,purchased.2.2.1,purchased.2.2.2.1,?_⟩
  intro k laterK N jets growth seed harmonic y kind v b z hz
  have leFee := registered_coarse_split_loss (q:=q) j β basis site phase wave r m rawRates rawCost fixed i
  apply purchased.2.2.2.2 leFee Out b N v (i.val+1) z
  let p := (site.chart b).symm z
  let cells := Finset.univ.filter (fun c : Cut => (tsupport ((G).partition c)).Nonempty ∧
    site.chart ((G).origin c) p ∈ Metric.closedBall
      (nativeGridCenter (origin ((G).origin c)) mesh (idx c)) (materialGridRadius n mesh))
  have placed (a : Index) (ha : single a)
      (hit : p ∈ (site.chart (source a)).symm '' body a) : cell a ∈ cells :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(located a ha).1,(located a ha).2 p hit⟩
  have cellPrice := RegisteredSplitStage.harmonic_return_cells j β basis site phase wave r m rawRates rawCost
    A cover rooms charged loss origin mesh idx unique p cells (fun _ hc => (Finset.mem_filter.mp hc).2)
  let factor : ℝ≥0 := ⟨8*((Fintype.card «ι»:ℝ)*(2*(Real.sqrt (n:ℝ)+1)+5)^n),by positivity⟩
  let count := (ForcingSeedRate.fixed factor).times (Q).primaryCount
  let rate := ((sourceFee).times ⟨1,growth⟩).times (registeredGaussianSlot (grade i.castSucc) (fixed i))
  have below : N ≤ grade i.castSucc+2 := quarticFeedback_earlier_order m d i.castSucc k laterK
  refine RegisteredSplitStage.observed_from_mixed_slots j β basis site phase wave r m rawRates rawCost
    A shape blank outer inside bands rows cover rooms overlap charged loss k laterK y kind b z hz
    source domain samples body geometry support count rate cells placed cellPrice ?_
  · intro a ha
    obtain ⟨x,u,f,band,span,⟨first,second⟩,bound⟩ := harmonic a ha
    have inside : site.δ ≤ site.amplitude^x := by
      change site.amplitude^site.exponent ≤ site.amplitude^x
      apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      rw [width]
      rcases band with h | h
      · rw [h]
        linarith only [(P).beta_pos]
      · exact h.le
    have dp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
    have paid : (sourceFee).Pays site.amplitude site.δ τ i.val seed :=
      ⟨(sourceFee).value_nonneg site.positive.le dp.le _ _,le_rfl⟩
    exact ⟨_,⟨first.change_width (v:=v) le_rfl Subset.rfl Subset.rfl,
      second.change_width (v:=v) le_rfl Subset.rfl Subset.rfl⟩,
      registered_gaussian_across_bands (e:=coarse) (x:=x) (y:=y) (β:=(P).β) (η:=(P).η)
        site.positive site.small dp (P).beta_pos.le (P).eta_pos.le band kind
        inside u.property span _ (fixed i) below (paid.registered_growth site.positive dp growth)
        first.budget.2.1 bound⟩

#print axioms RegisteredSplitStage.mixed_gaussian_book

open Coefficients.FlagStarRows.SmallPaths in
set_option maxHeartbeats 32000000 in
/-- Transport the home-cell pair through a split at either feedback
stage. The same two rows pay for every later order and both widths. -/
theorem RegisteredSplitStage.mixed_harmonic_book
    (shape : Cut → Row → Word)
    (blank : ∀ a, many a → (R i.castSucc).words j β basis
      ({(baseAt shape a).blank with seed := 1} : Word) (site.chart ((G).origin (cell a)))
      site.G site.slope site.amplitude entryOrder)
    (outer : ∀ a, many a → (baseAt shape a).domain ∩ tsupport (maskAt a) ⊆ (baseAt shape a).outerBody)
    (inside : ∀ a, many a → (site.chart ((G).origin (cell a))).symm '' (baseAt shape a).outerBody ⊆
      site.window ((G).origin (cell a)))
    (bands : ∀ a, many a → (baseAt shape a).exponent = coarse ∨ (baseAt shape a).exponent = fine)
    (rows : ∀ a, many a →
      let D₀ := entryAt shape a
      let e := site.chart D₀.source
      let T := tab D₀.source
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' D₀.body ∧
      ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed*(slot).value site.amplitude site.δ 0 1 ∧
        ∀ N ≤ grade i.castSucc+2, ∀ v : Pos,
          let fee := (max 1 ((v:ℝ)/Real.sqrt (site.amplitude^D₀.exponent)))^N*f
          ForcingJet N v D₀.domain D₀.samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).1) fee ∧
          ForcingJet N v D₀.domain D₀.samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) fee)
    (fixed : Fin 2 → ℝ≥0) (width : site.exponent = fine)
    (cover : MixedPrimaryCover L U)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    (overlap : ∀ x, ((G).partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (charged : cover.countRate ≤ (Q).primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ ((Q).primaryCount.loss:ℝ)*τ)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (unique : Injective (fun c => ((G).origin c,idx c)))
    (sourceBody : ∀ c, (G).body c =
      site.chart ((G).origin c) '' tsupport ((G).partition c))
    (W : Cut → Set M) (domain samples : Cut → Set X)
    (geometry : ∀ c, (tsupport ((G).partition c)).Nonempty →
      let e := site.chart ((G).origin c)
      IsOpen (domain c) ∧ samples c ⊆ domain c ∧ domain c ⊆ e.target ∧
      e.symm '' samples c ⊆ site.window ((G).origin c) ∧
      W c ⊆ e.symm '' samples c ∧ samples c ⊆ Metric.closedBall
        (nativeGridCenter (origin ((G).origin c)) mesh (idx c)) (materialGridRadius n mesh))
    (home : ∀ a, single a →
      let c := cell a
      let growth := ((i.val+1:ℕ):ℝ≥0)*(Q).primaryCount.loss
      let seed := (sourceFee).value site.amplitude site.δ τ i.val
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ W c ∧
      RegisteredHarmonicPairJet L (grade i.castSucc) coarse fine
        (seed*site.amplitude^(-(growth:ℝ)*τ)*(fixed i:ℝ))
        ((G).origin c) (domain c) (samples c) (label a) (A.modes a)) :
    let fee := coarseFees fixed i
    let old := (book).2 i.succ
    let extra := ((fee.coefficient:ℝ) - (old.coefficient:ℝ)).toNNReal
    let K := rawCost.registeredSplitReserve i extra
    let bought := K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let later := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m d R bought
      (nativeGridCountRate «ι» n)
    nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis r m R bought (nativeGridCountRate «ι» n) = P ∧
    (∀ a : Fin 3, a < i.succ → later.2 a = (book).2 a) ∧
    (later.2 i.succ).coefficient = old.coefficient+extra ∧
    (later.2 i.succ).loss = old.loss ∧
    ∀ k : Fin 3, i.castSucc < k →
    let N := order k
    ∀ y : ℝ, (y = coarse ∨ y = fine) →
    let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ b z, z ∈ site.obs b →
      (L).observedVelocityWindow Out b N v (later.2 i.succ) τ (i.val+1) z := by
  intro fee old extra K bought later
  have active (a : Index) : (tsupport ((G).partition (cell a))).Nonempty := by
    have selected : label a ∈ (G).labels (cell a) := (mixedGridIndex (G).labels a).2.property
    unfold RegisteredGridSpectrum.labels at selected
    obtain ⟨_,_,_,z,hz,_⟩ := selectedReturnWordSet_spec selected
    rw [sourceBody] at hz
    obtain ⟨x,hx,_⟩ := hz
    exact ⟨x,hx⟩
  obtain ⟨par,prior,coeff,power,read⟩ :=
    RegisteredSplitStage.mixed_gaussian_book j β basis site phase wave r m rawRates rawCost
      A shape blank outer inside bands rows fixed width cover rooms overlap charged loss origin mesh idx unique
      (fun a => (G).origin (cell a)) (fun a => domain (cell a))
      (fun a => samples (cell a)) (fun a => samples (cell a))
      (fun a _ => by
        obtain ⟨op,sub,target,contained,_,_⟩ := geometry _ (active a)
        exact ⟨op,Subset.rfl,sub,target,contained⟩)
      (fun a ha => (home a ha).1.trans (geometry _ (active a)).2.2.2.2.1)
      (fun a _ => by
        obtain ⟨_,sub,target,_,_,ball⟩ := geometry _ (active a)
        refine ⟨active a,?_⟩
        rintro z ⟨y,hy,rfl⟩
        have chartEq := (site.chart ((G).origin (cell a))).right_inv (target (sub hy))
        exact (congrArg (fun u => u ∈ Metric.closedBall
          (nativeGridCenter (origin ((G).origin (cell a))) mesh (idx (cell a)))
          (materialGridRadius n mesh)) chartEq).mpr (ball hy))
  refine ⟨par,prior,coeff,power,?_⟩
  intro k laterK N
  have below : N ≤ grade i.castSucc+2 := quarticFeedback_earlier_order m d i.castSucc k laterK
  refine read k laterK ?_
  intro a ha
  obtain ⟨x,u,f,band,span,first,second,paid⟩ := (home a ha).2
  refine ⟨x,u,f,band,span,⟨?_,?_⟩,paid⟩
  · exact ⟨first.smooth,first.smooth.of_le (by simp),first.budget.2.1,
      fun t ht z hz => first.budget.2.2 t (ht.trans below) z hz⟩
  · exact ⟨second.smooth,second.smooth.of_le (by simp),second.budget.2.1,
      fun t ht z hz => second.budget.2.2 t (ht.trans below) z hz⟩

#print axioms RegisteredSplitStage.mixed_harmonic_book
end MixedGridChargedReturn

section SequentialReturn

set_option maxHeartbeats 18000000 in
/-- The quadratic observer can increase only the coefficient of the first
mean. A cubic return therefore keeps its own mean account, including the
whole table of coarse jets. -/
theorem RegisteredSplitStage.restore_cubic
    {U V Z : Weight}
    (extra : ℝ≥0)
    (third : RegisteredSplitStage (q:=q) j β basis site phase wave r m rawRates
      (rawCost.registeredSplitReserve 0 extra) U V Z 1 Cut) :
    ∃ original : RegisteredSplitStage (q:=q) j β basis site phase wave r m rawRates rawCost U V Z 1 Cut,
      original.output = third.output ∧ original.spectrum = third.spectrum := by
  let K := rawCost.registeredSplitReserve 0 extra
  let bought := K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
  let par := nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis r m R bought (nativeGridCountRate «ι» n)
  have eq : par = P := by
    apply Coefficients.FlagStarRows.SmallPaths.original_native_grid_parameters_of_losses
      (Key₁:=κ) (Atlas₁:=«ι») (codim₁:=q) (Manifold₁:=M) j β basis r m
    · intro a
      rfl
    · rfl
    · rfl
    · intro a
      fin_cases a <;> rfl
  have jets : MaterialGridMeanJets (q:=q) j β basis site phase wave r m rawRates rawCost 1
      third.mean.summands := by
    intro t ht a z hz
    have one : t = 1 := by
      have hv := congrArg Fin.val ht
      exact Fin.ext hv
    subst t
    obtain ⟨f,paid,derivatives⟩ := third.mean.jets 1 ht a z hz
    refine ⟨f,?_,derivatives⟩
    rw [← eq]
    exact paid
  let mean : MaterialGridMeanData (q:=q) j β basis site phase wave r m rawRates rawCost U V Z 1 :=
    ⟨third.mean.count,third.mean.summands,third.mean.value,third.mean.error,
      third.mean.movement,third.mean.remaining,third.mean.paidPosition,third.mean.paidError,jets⟩
  let original : RegisteredSplitStage (q:=q) j β basis site phase wave r m rawRates rawCost U V Z 1 Cut :=
    ⟨third.spectrum,mean,third.data,third.modes,third.read,third.value,third.error,
     third.movement,third.comparison,third.singleMode,third.mixedMode,third.singlePrice,third.mixedPrice⟩
  exact ⟨original,rfl,rfl⟩

#print axioms RegisteredSplitStage.restore_cubic

/-- The second quote uses the updated first-mean coefficient. This is
computed from prices, before choosing a state or observing a field. -/
def registeredSequentialSplitPrice (prices : NativeGridSeedCosts) (fixed : Fin 2 → ℝ≥0) :
    Fin 2 → ForcingSeedRate :=
  let start := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis m d R prices (nativeGridCountRate «ι» n)
  let fee := registeredCoarseSplitPrice (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis r m rawRates rawCost prices fixed 0
  let extra := ((fee.coefficient:ℝ)-((start.2 1).coefficient:ℝ)).toNNReal
  let updated := rawCost.registeredSplitReserve 0 extra
  let bought := prices.registeredSplitReserve 0 extra
  fun t => if t = 0 then fee else
    registeredCoarseSplitPrice (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis r m rawRates updated bought fixed t


set_option maxHeartbeats 18000000 in
include phase wave in
theorem registered_sequential_split_loss (fixed : Fin 2 → ℝ≥0) :
    let fee := registeredSequentialSplitPrice (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis r m rawRates rawCost Q fixed
    let extra := (((coarseFees fixed 0).coefficient:ℝ)-(((book).2 1).coefficient:ℝ)).toNNReal
    let updated := rawCost.registeredSplitReserve 0 extra
    let bought := updated.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    fee 0 = coarseFees fixed 0 ∧
    fee 1 = registeredCoarseSplitPrice (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis r m rawRates updated bought fixed 1 ∧
    ∀ t : Fin 2, (fee t).loss ≤ ((book).2 t.succ).loss := by
  intro fee extra updated bought
  have later : fee 1 = registeredCoarseSplitPrice (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis r m rawRates updated bought fixed 1 := by rfl
  have same := Coefficients.FlagStarRows.SmallPaths.original_prepaid_grid_book_losses
    (Key₁:=κ) (Atlas₁:=«ι») (codim₁:=q) (Manifold₁:=M) j β basis m d R R
    bought Q (nativeGridCountRate «ι» n) (nativeGridCountRate «ι» n) (fun _ => rfl)
    rfl rfl (fun a => by fin_cases a <;> rfl)
  refine ⟨rfl,later,?_⟩
  intro t
  fin_cases t
  · exact registered_coarse_split_loss (q:=q) j β basis site phase wave r m rawRates rawCost fixed 0
  · change (fee 1).loss ≤ ((book).2 (1 : Fin 2).succ).loss
    rw [later]
    exact (registered_coarse_split_loss (q:=q) j β basis site phase wave r m rawRates updated fixed 1).trans_eq
      (same (1 : Fin 2).succ).2

#print axioms registered_sequential_split_loss

/-- Keep the coefficients of the actual updated velocity book at the
fourth observer. This avoids requiring the reverse of a fee increase. -/
def registeredSplitExitPrices (prices : NativeGridSeedCosts) (fixed : Fin 2 → ℝ≥0) :
    Fin 2 → ForcingSeedRate :=
  let table := fun K => prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis m d R K (nativeGridCountRate «ι» n)
  let fee := registeredSequentialSplitPrice (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis r m rawRates rawCost prices fixed
  let extra := ((fee 0).coefficient:ℝ) - ((table prices).2 1).coefficient
  let updated := prices.registeredSplitReserve 0 extra.toNNReal
  let increase := ((fee 1).coefficient:ℝ) - ((table updated).2 2).coefficient
  let finalCost := updated.registeredSplitReserve 1 increase.toNNReal
  fun t => if t = 0 then (table updated).2 1 else (table finalCost).2 2

set_option maxHeartbeats 20000000 in
theorem registered_split_exit_prices (fixed : Fin 2 → ℝ≥0) :
    let table := fun K : NativeGridSeedCosts => prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis m d R (K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m)
      (nativeGridCountRate «ι» n)
    let amounts := registeredSplitExitPrices (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis r m rawRates rawCost Q fixed
    let extra := (((coarseFees fixed 0).coefficient:ℝ)-(((book).2 1).coefficient:ℝ)).toNNReal
    let updated := rawCost.registeredSplitReserve 0 extra
    let bought := updated.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let fee := registeredCoarseSplitPrice (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis r m rawRates updated bought fixed 1
    let increment := ((fee.coefficient:ℝ)-(((table updated).2 2).coefficient:ℝ)).toNNReal
    let finalCost := updated.registeredSplitReserve 1 increment
    amounts 0 = (table updated).2 1 ∧ amounts 1 = (table finalCost).2 2 ∧
    ∀ t : Fin 2, (amounts t).loss ≤ ((book).2 t.succ).loss := by
  intro table amounts extra updated bought fee increment finalCost
  have equal (K : NativeGridSeedCosts)
      (means : ∀ a, (K.mean a).loss = (rawCost.mean a).loss)
      (count : K.primaryCount = rawCost.primaryCount)
      (primary : K.primary = rawCost.primary) (a : Fin 3) :
      ((table K).2 a).loss = ((book).2 a).loss := by
    let priced := K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    exact (Coefficients.FlagStarRows.SmallPaths.original_prepaid_grid_book_losses
      (Key₁:=κ) (Atlas₁:=«ι») (codim₁:=q) (Manifold₁:=M) j β basis m d R R
      priced Q (nativeGridCountRate «ι» n) (nativeGridCountRate «ι» n)
      (fun _ => rfl) (congrArg ForcingSeedRate.loss primary)
      (congrArg ForcingSeedRate.loss count) means a).2
  refine ⟨rfl,rfl,?_⟩
  intro t
  fin_cases t
  · exact (equal updated (fun a => by fin_cases a <;> rfl) rfl rfl 1).le
  · exact (equal finalCost (fun a => by fin_cases a <;> rfl) rfl rfl 2).le

#print axioms registered_split_exit_prices
end SequentialReturn


end CriticalEmbedding.Convergence
end
