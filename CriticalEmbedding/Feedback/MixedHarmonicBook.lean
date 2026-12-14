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

/-!
The two split purchases below keep the original material phases and the full
masked source.  At the second purchase the shorter inverse order does not
shorten the input table.  At the third purchase those tables are read from
the actual preceding velocity windows.  A grid of singleton labels, including
an empty spectrum, never needs an inhabitant of the type of mixed words.
-/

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

open Correction.IntegerCarriers Coefficients.FlagStarRows.SmallPaths
open scoped Classical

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
local notation "pricesAt" => (registeredCoarseSplitPrice (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
  j β basis r m rawRates rawCost Q)
local notation "allowanceAt" => (fun (t : Fin 2) (fixed : Fin 2 → ℝ≥0) =>
  let growth := ((t.val+1:ℕ):ℝ≥0)*(Q).primaryCount.loss
  let seed := ((book).1 t.castSucc).positiveRate.value site.amplitude site.δ τ t.val
  seed*site.amplitude^(-(growth:ℝ)*τ)*(fixed t:ℝ))

variable {U V : MixedPhysicalWeight κ n M}
section Singleton

variable {i : Fin 2}
local notation "sourceFee" => ((book).1 i.castSucc).positiveRate

/-- Build the stage directly when the mixed part is empty.  In particular
the mean is still installed, and the singleton velocities still use the
same incoming count and the same outgoing coefficient reserve. -/
private theorem purchased_singleton_windows
    (G : RegisteredGridSpectrum L U V U i.castSucc Cut)
    (mean : MaterialGridMeanData (q:=q) j β basis site phase wave r m rawRates rawCost U V U i.castSucc)
    (move : (rawCost.meanMovement i.castSucc:ℝ) ≤ 3) (last : (rawCost.meanError i.castSucc:ℝ) ≤ 3)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (single : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ (grade i.castSucc) a (p a))
    (one : quarticModeBill L (i.castSucc : Fin 3).succ (grade i.castSucc) harm
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (fixed : Fin 2 → ℝ≥0) (width : site.exponent = fine)
    (cover : MixedPrimaryCover L U)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (charged : cover.countRate ≤ (Q).primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ ((Q).primaryCount.loss:ℝ)*τ)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (unique : Injective (fun c => (G.origin c,idx c)))
    (body : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (mask : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (W : Cut → Set M) (domain samples : Cut → Set X)
    (covers : ∀ c, tsupport (G.partition c) ⊆ W c)
    (geometry : ∀ c, (tsupport (G.partition c)).Nonempty →
      let e := site.chart (G.origin c)
      IsOpen (domain c) ∧ samples c ⊆ domain c ∧ domain c ⊆ e.target ∧
      e.symm '' samples c ⊆ site.window (G.origin c) ∧
      W c ⊆ e.symm '' samples c ∧ samples c ⊆ Metric.closedBall
        (nativeGridCenter (origin (G.origin c)) mesh (idx c)) (materialGridRadius n mesh))
    (home : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      let c := mixedGridCell G.labels a
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ W c ∧
      RegisteredHarmonicPairJet L (grade i.castSucc) coarse fine (allowanceAt i fixed)
        (G.origin c) (domain c) (samples c) (mixedGridLabel G.labels a) (p a))
    (pureGrid : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) :
    let fee := pricesAt fixed i
    let old := (book).2 i.succ
    let extra := ((fee.coefficient:ℝ) - (old.coefficient:ℝ)).toNNReal
    let K := rawCost.registeredSplitReserve i extra
    let bought := K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let later := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m d R bought
      (nativeGridCountRate «ι» n)
    ∃ A : RegisteredSplitStage (q:=q) j β basis site phase wave r m rawRates rawCost U V U i.castSucc Cut,
      A.spectrum = G ∧ A.mean = mean ∧ A.output.hasLetterOrder (i.val+2) ∧
      A.output.carriedByRooms W G.palette ∧
      nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
        j β basis r m R bought (nativeGridCountRate «ι» n) = P ∧
      (∀ a : Fin 3, a < i.succ → later.2 a = (book).2 a) ∧
      (later.2 i.succ).coefficient = old.coefficient+extra ∧
      (later.2 i.succ).loss = old.loss ∧
      ∀ k : Fin 3, i.castSucc < k → ∀ y : ℝ, (y = coarse ∨ y = fine) →
      let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ∀ b z, z ∈ site.obs b →
        (L).observedVelocityWindow A.output b (order k) v (later.2 i.succ) τ (i.val+1) z := by
  intro fee old extra K bought later
  let data := {harm with meanValue := mean.value, meanError := mean.error}
  have noMixed : (Finset.univ.filter fun a : Fin G.count =>
      2 ≤ (mixedGridLabel G.labels a).support.card) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    exact fun a _ h => Nat.not_succ_le_self 1 (h.trans (pureGrid a))
  have zero : quarticModeBill L i.castSucc.succ (grade i.castSucc) data
      (fun a ↦ 2 ≤ (mixedGridLabel G.labels a).support.card) := by
    intro b z hz
    simp only [noMixed,Finset.sum_empty,mul_zero]
    refine ⟨mul_nonneg (Real.rpow_nonneg site.positive.le _)
      (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _),?_⟩
    intro k hk
    exact Real.rpow_nonneg site.positive.le _
  let A : RegisteredSplitStage (q:=q) j β basis site phase wave r m rawRates rawCost U V U i.castSucc Cut :=
    ⟨G,mean,data,p,fun a => (single a (pureGrid a)).1,rfl,rfl,move,last,
      fun a ha => (single a ha).2,fun a _ => (single a (pureGrid a)).2,one,zero⟩
  let poly := finiteNormalMean Finset.univ mean.summands
  have purchased := registered_split_observer_reserve (q:=q) j β basis site phase wave r m rawRates rawCost i fee
  refine ⟨A,rfl,rfl,G.hasLetterOrder data.wavelength poly p,
    G.output_carried data.wavelength poly p W G.palette (fun _ _ h => h)
      (fun a => (home a (pureGrid a)).1),
    purchased.1,purchased.2.1,purchased.2.2.1,purchased.2.2.2.1,?_⟩
  intro k late y kind v b z hz
  have leFee := registered_coarse_split_loss (q:=q) j β basis site phase wave r m rawRates rawCost fixed i
  apply purchased.2.2.2.2 leFee A.output b (order k) v (i.val+1) z
  let atCell := mixedGridCell G.labels
  have active (a : Fin G.count) : (tsupport (G.partition (atCell a))).Nonempty := by
    have selected : mixedGridLabel G.labels a ∈ G.labels (atCell a) := (mixedGridIndex G.labels a).2.property
    unfold RegisteredGridSpectrum.labels at selected
    obtain ⟨_,_,_,x,hx,_⟩ := selectedReturnWordSet_spec selected
    rw [body] at hx
    obtain ⟨y,hy,_⟩ := hx
    exact ⟨y,by rw [mask]; exact hy⟩
  let x := (site.chart b).symm z
  let cells := Finset.univ.filter (fun c : Cut => (tsupport (G.partition c)).Nonempty ∧
    site.chart (G.origin c) x ∈ Metric.closedBall
      (nativeGridCenter (origin (G.origin c)) mesh (idx c)) (materialGridRadius n mesh))
  have membership (a : Fin G.count)
      (hit : x ∈ (site.chart (G.origin (atCell a))).symm '' samples (atCell a)) : atCell a ∈ cells := by
    obtain ⟨_,sub,target,_,_,ball⟩ := geometry _ (active a)
    obtain ⟨t,ht,eq⟩ := hit
    have he : site.chart (G.origin (atCell a)) x = t :=
      (congrArg (fun u => site.chart (G.origin (atCell a)) u) eq.symm).trans
        ((site.chart (G.origin (atCell a))).right_inv (target (sub ht)))
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,active a,?_⟩
    rw [he]
    exact ball ht
  have cellPrice := RegisteredSplitStage.harmonic_return_cells (i:=i)
    j β basis site phase wave r m rawRates rawCost A cover rooms charged loss
    origin mesh idx unique x cells (fun _ hc => (Finset.mem_filter.mp hc).2)
  let factor : ℝ≥0 := ⟨8*((Fintype.card «ι»:ℝ)*(2*(Real.sqrt (n:ℝ)+1)+5)^n),by positivity⟩
  let count := (ForcingSeedRate.fixed factor).times (Q).primaryCount
  let growth := ((i.val+1:ℕ):ℝ≥0)*(Q).primaryCount.loss
  let rate := ((sourceFee).times ⟨1,growth⟩).times (registeredGaussianSlot (grade i.castSucc) (fixed i))
  have below : order k ≤ grade i.castSucc+2 := quarticFeedback_earlier_order m d i.castSucc k late
  refine RegisteredSplitStage.observed_split_return (i:=i) j β basis site phase wave r m rawRates rawCost
    A cover rooms overlap charged loss k late y kind b z hz (fun a => G.origin (atCell a))
    (fun a => domain (atCell a)) (fun a => samples (atCell a)) (fun a => samples (atCell a))
    (fun a => by
      obtain ⟨op,sub,target,contained,_,_⟩ := geometry _ (active a)
      exact ⟨op,Subset.rfl,sub,target,contained⟩)
    (fun a => (home a (pureGrid a)).1.trans (geometry _ (active a)).2.2.2.2.1)
    (fun a ha => False.elim (Nat.not_succ_le_self 1 (ha.trans (pureGrid a))))
    count rate cells (fun a _ => membership a) cellPrice ?_
    (fun a ha => False.elim (Nat.not_succ_le_self 1 (ha.trans (pureGrid a))))
  intro a ha
  obtain ⟨e,u,f,band,span,first,second,bound⟩ := (home a ha).2
  have inside : site.δ ≤ site.amplitude^e := by
    change site.amplitude^site.exponent ≤ site.amplitude^e
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    rw [width]
    rcases band with h | h
    · rw [h]
      linarith only [(P).beta_pos]
    · exact h.le
  have dp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have paid : (sourceFee).Pays site.amplitude site.δ τ i.val
      ((sourceFee).value site.amplitude site.δ τ i.val) :=
    ⟨(sourceFee).value_nonneg site.positive.le dp.le _ _,le_rfl⟩
  exact ⟨_,⟨first.change_width (v:=v) below Subset.rfl Subset.rfl,
    second.change_width (v:=v) below Subset.rfl Subset.rfl⟩,
    registered_gaussian_across_bands (e:=coarse) (x:=e) (y:=y) (β:=(P).β) (η:=(P).η)
      site.positive site.small dp (P).beta_pos.le (P).eta_pos.le band kind inside
      u.property span _ (fixed i) below (paid.registered_growth site.positive dp growth)
      first.budget.2.1 bound⟩

end Singleton

local notation "windows₀" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "tariffs₀" => (prepaidGridRates (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
  j β basis r m d R Q (nativeGridCountRate «ι» n) P)
local notation "shortRate" => ({(tariffs₀ 0) with gap := 2*physicalFeedbackGain r} : MixedStageRates)
local notation "early₂" => (earlyMixedPrice (κ:=κ) (q:=q) j β basis site.atlas windows₀
  (R 0) shortRate (grade 0) (d-520) 2 rawCost.primaryCount.coefficient)
local notation "fast₂" => (mixedUnitFees (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
  j β basis (R 0) (grade 0) (d-520))
local notation "offer₂" => (prepaidGridReturn (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
  j β basis (R 0) (grade 0) (d-520) ((Q).det 0))
local notation "early₃" => (earlyMixedWeightPrices (κ:=κ) (q:=q) j β basis site.atlas windows₀ m d
  R tariffs₀ rawCost.primaryCount.coefficient)

/-- Use the blank seed and the precise physical mask returned by the
grid purchase.  The short inverse still reads all primary cutoff jets. -/
theorem RegisteredGridSpectrum.purchased_quadratic_rows
    (G : RegisteredGridSpectrum L U U U 0 Cut)
    (mean : MaterialGridMeanData (q:=q) j β basis site phase wave r m rawRates rawCost U U U 0)
    (move : (rawCost.meanMovement 0:ℝ) ≤ 3) (last : (rawCost.meanError 0:ℝ) ≤ 3)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (single : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ (grade 0) a (p a))
    (one : quarticModeBill L (0 : Fin 3).succ (grade 0) harm
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (fixed : Fin 2 → ℝ≥0) (width : site.exponent = fine)
    (cover : MixedPrimaryCover L U)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (charged : cover.countRate ≤ (Q).primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ ((Q).primaryCount.loss:ℝ)*τ)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (unique : Injective (fun c => (G.origin c,idx c)))
    (body : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (mask : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (W : Cut → Set M) (domain samples : Cut → Set X)
    (covers : ∀ c, tsupport (G.partition c) ⊆ W c)
    (geometry : ∀ c, (tsupport (G.partition c)).Nonempty →
      let e := site.chart (G.origin c)
      IsOpen (domain c) ∧ samples c ⊆ domain c ∧ domain c ⊆ e.target ∧
      e.symm '' samples c ⊆ site.window (G.origin c) ∧
      W c ⊆ e.symm '' samples c ∧ samples c ⊆ Metric.closedBall
        (nativeGridCenter (origin (G.origin c)) mesh (idx c)) (materialGridRadius n mesh))
    (home : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      let c := mixedGridCell G.labels a
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ W c ∧
      RegisteredHarmonicPairJet L (grade 0) coarse fine (allowanceAt (0 : Fin 2) fixed)
        (G.origin c) (domain c) (samples c) (mixedGridLabel G.labels a) (p a))
    (size : (mesh:ℝ) ≤ 1)
    (fits : ∀ y : ℝ, (y = coarse ∨ y = fine) → Real.sqrt (site.amplitude^y) ≤ mesh)
    (primary : ∀ y : ℝ, (y = coarse ∨ y = fine) → ∀ a z, z ∈ site.obs a →
      let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      (L).observedVelocityWindow U a (order 0) w ((book).2 0) τ 0 z)
    (earlyMove : (early₂).1*site.amplitude^(3/160:ℝ) ≤ 1)
    (earlyLast : (early₂).2*site.amplitude^(3/160:ℝ) ≤ 1)
    (small : site.amplitude ≤ physicalFeedbackEntryCap r ((Q).det 0) (max (fast₂).1 (offer₂).1))
    (shape : Cut → Row → Word) :
    let base := mixedGridWord L G.labels G.origin shape
    let cell := mixedGridCell G.labels
    let many := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
    let maskAt := fun (a : Fin G.count) (y : X) =>
      G.partition (cell a) ((site.chart (G.origin (cell a))).symm y)
    (∀ a, many a → (R 0).words j β basis ({(base a).blank with seed := 1} : Word)
      (site.chart (G.origin (cell a))) site.G site.slope site.amplitude (grade 0+3+(d-520))) →
    (∀ a, many a → (base a).domain ∩ tsupport (maskAt a) ⊆ (base a).outerBody) →
    (∀ a, many a → (base a).samples = G.body (cell a)) →
    (∀ a, many a → G.body (cell a) ⊆ (base a).domain) →
    (∀ a, many a → (site.chart (G.origin (cell a))).symm '' (base a).outerBody ⊆
      site.window (G.origin (cell a))) →
    (∀ a, many a → (base a).exponent = coarse ∨ (base a).exponent = fine) →
    (∀ a, many a → site.amplitude^(P).detLoss ≤ ((Q).det 0:ℝ)*(base a).determinant) →
    let fee := pricesAt fixed (0 : Fin 2)
    let old := (book).2 (0 : Fin 2).succ
    let extra := ((fee.coefficient:ℝ) - (old.coefficient:ℝ)).toNNReal
    let K := rawCost.registeredSplitReserve (0 : Fin 2) extra
    let bought := K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let later := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m d R bought
      (nativeGridCountRate «ι» n)
    ∃ A : RegisteredSplitStage (q:=q) j β basis site phase wave r m rawRates rawCost U U U 0 Cut,
      A.spectrum = G ∧ A.mean = mean ∧ A.output.hasLetterOrder (0+2) ∧
      A.output.carriedByRooms W G.palette ∧
      nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
        j β basis r m R bought (nativeGridCountRate «ι» n) = P ∧
      (∀ a : Fin 3, a < (0 : Fin 2).succ → later.2 a = (book).2 a) ∧
      (later.2 (0 : Fin 2).succ).coefficient = old.coefficient+extra ∧
      (later.2 (0 : Fin 2).succ).loss = old.loss ∧
      ∀ k : Fin 3, 0 < k → ∀ y : ℝ, (y = coarse ∨ y = fine) →
      let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ∀ b z, z ∈ site.obs b →
        (L).observedVelocityWindow A.output b (order k) v (later.2 (0 : Fin 2).succ) τ (0+1) z := by
  intro base cell many maskAt blank outer sampled located inside bands floor
  obtain ⟨A,same,hmean,letters,carried,_,_,singles,rows⟩ :=
    RegisteredGridSpectrum.exists_prepaid_quadratic_split_stage (q:=q) j β basis site phase wave
      G shape r m rawRates rawCost mean move last harm p single one cover charged loss
      earlyMove earlyLast width small origin mesh idx body mask size fits primary overlap
      blank outer sampled located inside bands floor
  have kept := carried W covers (fun a ha => (home a ha).1)
  intro fee old extra K bought later
  refine ⟨A,same,hmean,letters,kept,?_⟩
  subst G
  refine RegisteredSplitStage.mixed_harmonic_book (i:=0) (q:=q) j β basis site phase wave
    r m rawRates rawCost A shape blank outer inside bands rows fixed width cover rooms overlap
    charged loss origin mesh idx unique ?_ W domain samples geometry ?_
  · intro c
    rw [body,mask] <;> rfl
  · intro a ha c growth seed
    obtain ⟨t,cellEq,labelEq,modeEq,_⟩ := singles a ha
    have ht : (mixedGridLabel A.spectrum.labels t).support.card ≤ 1 := by
      rw [← labelEq]
      exact ha
    have ceq : c = mixedGridCell A.spectrum.labels t := cellEq
    rw [ceq,labelEq,modeEq]
    exact home t ht

#print axioms RegisteredGridSpectrum.purchased_quadratic_rows

/-- Consume the actual point tables of the cubic grid.  The two
ordered Gram products use the supplied quadratic output on that mask. -/
theorem RegisteredGridSpectrum.purchased_cubic_rows
    (G : RegisteredGridSpectrum L U V U 1 Cut)
    (mean : MaterialGridMeanData (q:=q) j β basis site phase wave r m rawRates rawCost U V U 1)
    (move : (rawCost.meanMovement 1:ℝ) ≤ 3) (last : (rawCost.meanError 1:ℝ) ≤ 3)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (single : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ (grade 1) a (p a))
    (one : quarticModeBill L (1 : Fin 3).succ (grade 1) harm
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (fixed : Fin 2 → ℝ≥0) (width : site.exponent = fine)
    (cover : MixedPrimaryCover L U)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (charged : cover.countRate ≤ (Q).primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ ((Q).primaryCount.loss:ℝ)*τ)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (unique : Injective (fun c => (G.origin c,idx c)))
    (body : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (mask : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (W : Cut → Set M) (domain samples : Cut → Set X)
    (covers : ∀ c, tsupport (G.partition c) ⊆ W c)
    (geometry : ∀ c, (tsupport (G.partition c)).Nonempty →
      let e := site.chart (G.origin c)
      IsOpen (domain c) ∧ samples c ⊆ domain c ∧ domain c ⊆ e.target ∧
      e.symm '' samples c ⊆ site.window (G.origin c) ∧
      W c ⊆ e.symm '' samples c ∧ samples c ⊆ Metric.closedBall
        (nativeGridCenter (origin (G.origin c)) mesh (idx c)) (materialGridRadius n mesh))
    (home : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      let c := mixedGridCell G.labels a
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ W c ∧
      RegisteredHarmonicPairJet L (grade 1) coarse fine (allowanceAt (1 : Fin 2) fixed)
        (G.origin c) (domain c) (samples c) (mixedGridLabel G.labels a) (p a))
    {cap u : ℝ} (hu : u ≤ 1)
    (paid : ∀ coeff gain : ℝ, coeff ≤ cap → 1/40 ≤ gain → coeff*site.amplitude^gain ≤ u)
    (budget : (∑ a, ((early₃ a).1^2 + (early₃ a).2^2)) ≤ cap)
    (fraction : Pos)
    (small : site.amplitude ≤ pricedGridAmplitudeCap (κ:=κ) (q:=q)
      j β basis site.atlas windows₀ r m rawRates rawCost fraction)
    (shape : Cut → Row → Word) :
    let base := mixedGridWord L G.labels G.origin shape
    let cell := mixedGridCell G.labels
    let many := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
    let maskAt := fun (a : Fin G.count) (y : X) =>
      G.partition (cell a) ((site.chart (G.origin (cell a))).symm y)
    (∀ a, many a → (R 1).words j β basis ({(base a).blank with seed := 1} : Word)
      (site.chart (G.origin (cell a))) site.G site.slope site.amplitude (order 1)) →
    (∀ a, many a → (base a).domain ∩ tsupport (maskAt a) ⊆ (base a).outerBody) →
    (∀ a, many a → G.body (cell a) ⊆ (base a).domain) →
    (∀ a, many a → (site.chart (G.origin (cell a))).symm '' (base a).outerBody ⊆
      site.window (G.origin (cell a))) →
    (∀ a, many a → (base a).exponent = coarse ∨ (base a).exponent = fine) →
    (∀ a, many a → site.amplitude^(P).detLoss ≤ ((Q).det 1:ℝ)*(base a).determinant) →
    (∀ a, many a → ∀ z ∈ (base a).samples ∩ tsupport (maskAt a),
      Nonempty (MixedCellPointTables (base a) L U V U 1 (order 1) (maskAt a)
        ((Q).mask 1) ((book).2 0) ((book).2 1) ((book).2 2) τ z)) →
    let fee := pricesAt fixed (1 : Fin 2)
    let old := (book).2 (1 : Fin 2).succ
    let extra := ((fee.coefficient:ℝ) - (old.coefficient:ℝ)).toNNReal
    let K := rawCost.registeredSplitReserve (1 : Fin 2) extra
    let bought := K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let later := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m d R bought
      (nativeGridCountRate «ι» n)
    ∃ A : RegisteredSplitStage (q:=q) j β basis site phase wave r m rawRates rawCost U V U 1 Cut,
      A.spectrum = G ∧ A.mean = mean ∧ A.output.hasLetterOrder (1+2) ∧
      A.output.carriedByRooms W G.palette ∧
      nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
        j β basis r m R bought (nativeGridCountRate «ι» n) = P ∧
      (∀ a : Fin 3, a < (1 : Fin 2).succ → later.2 a = (book).2 a) ∧
      (later.2 (1 : Fin 2).succ).coefficient = old.coefficient+extra ∧
      (later.2 (1 : Fin 2).succ).loss = old.loss ∧
      ∀ k : Fin 3, 1 < k → ∀ y : ℝ, (y = coarse ∨ y = fine) →
      let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ∀ b z, z ∈ site.obs b →
        (L).observedVelocityWindow A.output b (order k) v (later.2 (1 : Fin 2).succ) τ (1+1) z := by
  intro base cell many maskAt blank outer located inside bands floor points
  obtain ⟨A,same,hmean,letters,carried,_,_,singles,rows⟩ :=
    RegisteredGridSpectrum.exists_prepaid_split_stage (q:=q) j β basis site phase wave G shape
      r m rawRates rawCost mean move last harm p single one cover (Or.inr rooms) charged loss
      hu paid budget width fraction small overlap blank outer points located inside bands floor
  have kept := carried W covers (fun a ha => (home a ha).1)
  intro fee old extra K bought later
  refine ⟨A,same,hmean,letters,kept,?_⟩
  subst G
  refine RegisteredSplitStage.mixed_harmonic_book (i:=1) (q:=q) j β basis site phase wave
    r m rawRates rawCost A shape blank outer inside bands rows fixed width cover rooms overlap
    charged loss origin mesh idx unique ?_ W domain samples geometry ?_
  · intro c
    rw [body,mask] <;> rfl
  · intro a ha c growth seed
    obtain ⟨t,cellEq,labelEq,modeEq,_⟩ := singles a ha
    have ht : (mixedGridLabel A.spectrum.labels t).support.card ≤ 1 := by
      rw [← labelEq]
      exact ha
    have ceq : c = mixedGridCell A.spectrum.labels t := cellEq
    rw [ceq,labelEq,modeEq]
    exact home t ht

#print axioms RegisteredGridSpectrum.purchased_cubic_rows

/-- Purchase the selected quadratic spectrum at depth minus 520.  The
doubled determinant floor and buffered inverse are built only for the
actual mixed labels.  The primary cutoff jets retain their full order. -/
theorem RegisteredGridSpectrum.purchased_quadratic_windows
    (G : RegisteredGridSpectrum L U U U 0 Cut)
    (mean : MaterialGridMeanData (q:=q) j β basis site phase wave r m rawRates rawCost U U U 0)
    (move : (rawCost.meanMovement 0:ℝ) ≤ 3) (last : (rawCost.meanError 0:ℝ) ≤ 3)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (single : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ (grade 0) a (p a))
    (one : quarticModeBill L (0 : Fin 3).succ (grade 0) harm
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (fixed : Fin 2 → ℝ≥0) (width : site.exponent = fine)
    (cover : MixedPrimaryCover L U)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (charged : cover.countRate ≤ (Q).primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ ((Q).primaryCount.loss:ℝ)*τ)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (unique : Injective (fun c => (G.origin c,idx c)))
    (body : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (mask : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (W : Cut → Set M) (domain samples : Cut → Set X)
    (covers : ∀ c, tsupport (G.partition c) ⊆ W c)
    (geometry : ∀ c, (tsupport (G.partition c)).Nonempty →
      let e := site.chart (G.origin c)
      IsOpen (domain c) ∧ samples c ⊆ domain c ∧ domain c ⊆ e.target ∧
      e.symm '' samples c ⊆ site.window (G.origin c) ∧
      W c ⊆ e.symm '' samples c ∧ samples c ⊆ Metric.closedBall
        (nativeGridCenter (origin (G.origin c)) mesh (idx c)) (materialGridRadius n mesh))
    (home : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      let c := mixedGridCell G.labels a
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ W c ∧
      RegisteredHarmonicPairJet L (grade 0) coarse fine (allowanceAt (0 : Fin 2) fixed)
        (G.origin c) (domain c) (samples c) (mixedGridLabel G.labels a) (p a))
    (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (calibrated : rawRates 0 = MaterialGridKernelCosts.rates basis (inverse 0))
    (carry : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
    (collar : 2*materialGridRadius n mesh ≤ site.atlas.radius)
    (spacing : ∀ Δ : ℝ, site.amplitude^(P).detLoss ≤ (commonMaterialDeterminantPrice rawCost.determinant:ℝ)*Δ →
      materialGridRadius n mesh ≤ (commonMaterialSpectralFraction
        (fun k ↦ (kernel k).spectralFraction j β basis (inverse k)):ℝ)*Δ)
    (source : ∀ a : Fin G.count, 2 ≤ (mixedGridLabel G.labels a).support.card →
      let c := mixedGridCell G.labels a
      let o := G.origin c
      let center := nativeGridCenter (origin o) mesh (idx c)
      Metric.closedBall center (materialGridRadius n mesh) ⊆ site.obs o →
      ∃ x Δ : ℝ, (x = coarse ∨ x = fine) ∧ Δ ≤ 1 ∧
        site.amplitude^(P).detLoss ≤ (rawCost.det 0:ℝ)*Δ ∧
        Nonempty (MaterialGridCarrierSource (q:=q) L j β basis (inverse 0) (kernel 0)
          (grade 0+3+(d-520)) o (mixedGridLabel G.labels a) center (materialGridRadius n mesh) x Δ))
    (size : (mesh:ℝ) ≤ 1)
    (fits : ∀ y : ℝ, (y = coarse ∨ y = fine) → Real.sqrt (site.amplitude^y) ≤ mesh)
    (primary : ∀ y : ℝ, (y = coarse ∨ y = fine) → ∀ a z, z ∈ site.obs a →
      let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      (L).observedVelocityWindow U a (order 0) w ((book).2 0) τ 0 z)
    (earlyMove : (early₂).1*site.amplitude^(3/160:ℝ) ≤ 1)
    (earlyLast : (early₂).2*site.amplitude^(3/160:ℝ) ≤ 1)
    (small : site.amplitude ≤ physicalFeedbackEntryCap r ((Q).det 0) (max (fast₂).1 (offer₂).1)) :
    let fee := pricesAt fixed (0 : Fin 2)
    let old := (book).2 (0 : Fin 2).succ
    let extra := ((fee.coefficient:ℝ) - (old.coefficient:ℝ)).toNNReal
    let K := rawCost.registeredSplitReserve (0 : Fin 2) extra
    let bought := K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let later := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m d R bought
      (nativeGridCountRate «ι» n)
    ∃ A : RegisteredSplitStage (q:=q) j β basis site phase wave r m rawRates rawCost U U U 0 Cut,
      A.spectrum = G ∧ A.mean = mean ∧ A.output.hasLetterOrder (0+2) ∧
      A.output.carriedByRooms W G.palette ∧
      nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
        j β basis r m R bought (nativeGridCountRate «ι» n) = P ∧
      (∀ a : Fin 3, a < (0 : Fin 2).succ → later.2 a = (book).2 a) ∧
      (later.2 (0 : Fin 2).succ).coefficient = old.coefficient+extra ∧
      (later.2 (0 : Fin 2).succ).loss = old.loss ∧
      ∀ k : Fin 3, 0 < k → ∀ y : ℝ, (y = coarse ∨ y = fine) →
      let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ∀ b z, z ∈ site.obs b →
        (L).observedVelocityWindow A.output b (order k) v (later.2 (0 : Fin 2).succ) τ (0+1) z := by
  have unpriced := RegisteredGridSpectrum.exists_mixed_unit_blanks (q:=q) G j β basis
    inverse kernel rawCost P origin mesh idx body mask carry collar spacing
    (N:=(grade 0+3+(d-520))) (high:=(grade 0+3+(d-520))) le_rfl source
  rcases unpriced with allSingles | ⟨shape,entries⟩
  · exact purchased_singleton_windows (i:=0) (q:=q) j β basis site phase wave r m rawRates rawCost
      G mean move last harm p single one fixed width cover rooms overlap charged loss
      origin mesh idx unique body mask W domain samples covers geometry home allSingles
  let base := mixedGridWord L G.labels G.origin shape
  let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
  have blank (a : Fin G.count) (ha : keep a) :
      (rawRates 0).buffered.words j β basis ({(base a).blank with seed := 1} : Word)
        (site.chart (base a).source) site.G site.slope site.amplitude (grade 0+3+(d-520)) := by
    rw [calibrated]
    exact (entries a ha).1
  have outer (a : Fin G.count) (ha : keep a) := (entries a ha).2.1
  have located (a : Fin G.count) (ha : keep a) := (entries a ha).2.2.1
  have inside (a : Fin G.count) (ha : keep a) := (entries a ha).2.2.2.1
  have bands (a : Fin G.count) (ha : keep a) := (entries a ha).2.2.2.2.1
  have floor (a : Fin G.count) (ha : keep a) := (entries a ha).2.2.2.2.2.1
  have sampled (a : Fin G.count) (ha : keep a) := (entries a ha).2.2.2.2.2.2
  exact RegisteredGridSpectrum.purchased_quadratic_rows (q:=q) j β basis site phase wave r m rawRates rawCost
    G mean move last harm p single one fixed width cover rooms overlap charged loss
    origin mesh idx unique body mask W domain samples covers geometry home
    size fits primary earlyMove earlyLast small shape
    blank outer sampled located inside bands floor

#print axioms RegisteredGridSpectrum.purchased_quadratic_windows

/-- The cubic source reads both incoming fields on the complete masked
support.  Its two ordered Gram terms therefore use this very same
quadratic output and its updated velocity rate. -/
theorem RegisteredGridSpectrum.purchased_cubic_windows
    (G : RegisteredGridSpectrum L U V U 1 Cut)
    (mean : MaterialGridMeanData (q:=q) j β basis site phase wave r m rawRates rawCost U V U 1)
    (move : (rawCost.meanMovement 1:ℝ) ≤ 3) (last : (rawCost.meanError 1:ℝ) ≤ 3)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (single : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ (grade 1) a (p a))
    (one : quarticModeBill L (1 : Fin 3).succ (grade 1) harm
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (fixed : Fin 2 → ℝ≥0) (width : site.exponent = fine)
    (cover : MixedPrimaryCover L U)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (charged : cover.countRate ≤ (Q).primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ ((Q).primaryCount.loss:ℝ)*τ)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (unique : Injective (fun c => (G.origin c,idx c)))
    (body : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (mask : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (W : Cut → Set M) (domain samples : Cut → Set X)
    (covers : ∀ c, tsupport (G.partition c) ⊆ W c)
    (geometry : ∀ c, (tsupport (G.partition c)).Nonempty →
      let e := site.chart (G.origin c)
      IsOpen (domain c) ∧ samples c ⊆ domain c ∧ domain c ⊆ e.target ∧
      e.symm '' samples c ⊆ site.window (G.origin c) ∧
      W c ⊆ e.symm '' samples c ∧ samples c ⊆ Metric.closedBall
        (nativeGridCenter (origin (G.origin c)) mesh (idx c)) (materialGridRadius n mesh))
    (home : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      let c := mixedGridCell G.labels a
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ W c ∧
      RegisteredHarmonicPairJet L (grade 1) coarse fine (allowanceAt (1 : Fin 2) fixed)
        (G.origin c) (domain c) (samples c) (mixedGridLabel G.labels a) (p a))
    (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (calibrated : rawRates 1 = MaterialGridKernelCosts.rates basis (inverse 1))
    (carry : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
    (collar : 2*materialGridRadius n mesh ≤ site.atlas.radius)
    (spacing : ∀ Δ : ℝ, site.amplitude^(P).detLoss ≤ (commonMaterialDeterminantPrice rawCost.determinant:ℝ)*Δ →
      materialGridRadius n mesh ≤ (commonMaterialSpectralFraction
        (fun k ↦ (kernel k).spectralFraction j β basis (inverse k)):ℝ)*Δ)
    (source : ∀ a : Fin G.count, 2 ≤ (mixedGridLabel G.labels a).support.card →
      let c := mixedGridCell G.labels a
      let o := G.origin c
      let center := nativeGridCenter (origin o) mesh (idx c)
      Metric.closedBall center (materialGridRadius n mesh) ⊆ site.obs o →
      ∃ x Δ : ℝ, (x = coarse ∨ x = fine) ∧ Δ ≤ 1 ∧
        site.amplitude^(P).detLoss ≤ (rawCost.det 1:ℝ)*Δ ∧
        Nonempty (MaterialGridCarrierSource (q:=q) L j β basis (inverse 1) (kernel 1)
          (order 1) o (mixedGridLabel G.labels a) center (materialGridRadius n mesh) x Δ))
    (size : (mesh:ℝ) ≤ 1)
    (fits : ∀ y : ℝ, (y = coarse ∨ y = fine) → Real.sqrt (site.amplitude^y) ≤ mesh)
    (primary : ∀ y : ℝ, (y = coarse ∨ y = fine) → ∀ a z, z ∈ site.obs a →
      let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      (L).observedVelocityWindow U a (order 1) w ((book).2 0) τ 0 z)
    (second : ∀ y : ℝ, (y = coarse ∨ y = fine) → ∀ a z, z ∈ site.obs a →
      let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      (L).observedVelocityWindow V a (order 1) w ((book).2 1) τ 1 z)
    {cap u : ℝ} (hu : u ≤ 1)
    (paid : ∀ coeff gain : ℝ, coeff ≤ cap → 1/40 ≤ gain → coeff*site.amplitude^gain ≤ u)
    (budget : (∑ a, ((early₃ a).1^2 + (early₃ a).2^2)) ≤ cap)
    (fraction : Pos)
    (small : site.amplitude ≤ pricedGridAmplitudeCap (κ:=κ) (q:=q)
      j β basis site.atlas windows₀ r m rawRates rawCost fraction) :
    let fee := pricesAt fixed (1 : Fin 2)
    let old := (book).2 (1 : Fin 2).succ
    let extra := ((fee.coefficient:ℝ) - (old.coefficient:ℝ)).toNNReal
    let K := rawCost.registeredSplitReserve (1 : Fin 2) extra
    let bought := K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let later := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m d R bought
      (nativeGridCountRate «ι» n)
    ∃ A : RegisteredSplitStage (q:=q) j β basis site phase wave r m rawRates rawCost U V U 1 Cut,
      A.spectrum = G ∧ A.mean = mean ∧ A.output.hasLetterOrder (1+2) ∧
      A.output.carriedByRooms W G.palette ∧
      nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
        j β basis r m R bought (nativeGridCountRate «ι» n) = P ∧
      (∀ a : Fin 3, a < (1 : Fin 2).succ → later.2 a = (book).2 a) ∧
      (later.2 (1 : Fin 2).succ).coefficient = old.coefficient+extra ∧
      (later.2 (1 : Fin 2).succ).loss = old.loss ∧
      ∀ k : Fin 3, 1 < k → ∀ y : ℝ, (y = coarse ∨ y = fine) →
      let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ∀ b z, z ∈ site.obs b →
        (L).observedVelocityWindow A.output b (order k) v (later.2 (1 : Fin 2).succ) τ (1+1) z := by
  have unpriced := RegisteredGridSpectrum.exists_mixed_unit_blanks (q:=q) G j β basis
    inverse kernel rawCost P origin mesh idx body mask carry collar spacing
    (N:=(order 1)) (high:=(order 1)) le_rfl source
  rcases unpriced with allSingles | ⟨shape,entries⟩
  · exact purchased_singleton_windows (i:=1) (q:=q) j β basis site phase wave r m rawRates rawCost
      G mean move last harm p single one fixed width cover rooms overlap charged loss
      origin mesh idx unique body mask W domain samples covers geometry home allSingles
  let base := mixedGridWord L G.labels G.origin shape
  let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
  have blank (a : Fin G.count) (ha : keep a) :
      (rawRates 1).buffered.words j β basis ({(base a).blank with seed := 1} : Word)
        (site.chart (base a).source) site.G site.slope site.amplitude (order 1) := by
    rw [calibrated]
    exact (entries a ha).1
  have outer (a : Fin G.count) (ha : keep a) := (entries a ha).2.1
  have located (a : Fin G.count) (ha : keep a) := (entries a ha).2.2.1
  have inside (a : Fin G.count) (ha : keep a) := (entries a ha).2.2.2.1
  have bands (a : Fin G.count) (ha : keep a) := (entries a ha).2.2.2.2.1
  have floor (a : Fin G.count) (ha : keep a) := (entries a ha).2.2.2.2.2.1
  have sampled (a : Fin G.count) (ha : keep a) := (entries a ha).2.2.2.2.2.2
  let cellAt := mixedGridCell G.labels
  let maskAt := fun (a : Fin G.count) (x : X) =>
    G.partition (cellAt a) ((site.chart (G.origin (cellAt a))).symm x)
  have points (a : Fin G.count) (ha : keep a) (z : X)
      (hz : z ∈ (base a).samples ∩ tsupport (maskAt a)) :
      Nonempty (MixedCellPointTables (base a) L U V U 1 (order 1) (maskAt a)
        ((Q).mask 1) ((book).2 0) ((book).2 1) ((book).2 2) τ z) := by
    have inBody : z ∈ physicalGridSourceBody site.atlas site.center site.scale origin mesh
        (G.origin (cellAt a)) (idx (cellAt a)) := by
      rw [← body]
      exact (sampled a ha).le hz.1
    have seen := (physicalGridSourceBody_spec site.atlas site.center site.scale origin mesh
      (G.origin (cellAt a)) (idx (cellAt a)) site.smallScale).2.1 inBody
    have native : maskAt a = physicalGridMask site.atlas site.center site.scale origin mesh
        (G.origin (cellAt a)) (idx (cellAt a)) ∘ ((site.chart (G.origin (cellAt a))).symm : X → M) := by
      funext x
      exact congrFun (mask (cellAt a)) _
    rw [native]
    exact (base a).observedGridPointTable L origin mesh (idx (cellAt a)) (order 1) size
      (fits _ (bands a ha)) (blank a ha).openDomain (blank a ha).inChart z
      ((blank a ha).sample hz.1) inBody U V U 1 ((book).2 0) ((book).2 1) ((book).2 2) τ
      (primary _ (bands a ha) _ z seen) (fun _ => second _ (bands a ha) _ z seen) (by simp)
  exact RegisteredGridSpectrum.purchased_cubic_rows (q:=q) j β basis site phase wave r m rawRates rawCost
    G mean move last harm p single one fixed width cover rooms overlap charged loss
    origin mesh idx unique body mask W domain samples covers geometry home
    hu paid budget fraction small shape
    blank outer located inside bands floor points

#print axioms RegisteredGridSpectrum.purchased_cubic_windows

/-- The quadratic allowance is computed at the shortened depth.  Reprice
the cubic source only after the first observer has charged its positive
difference.  Both purchases are made before the grid, state or amplitude
is known. -/
theorem exists_registered_split_amplitude
    (atlas : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry atlas)
    (fixed : Fin 2 → ℝ≥0) (fraction : Pos) :
    let start := rawCost.physicalAtlasPrices atlas windows.window windows.closed windows.inside r m
    let count := nativeGridCountRate «ι» n
    let par := pricedGridParameters (κ:=κ) (q:=q) j β basis atlas windows r m rawRates rawCost
    let base := prepaidGridRates (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis r m d R start count par
    let early := earlyMixedPrice (κ:=κ) (q:=q) j β basis atlas windows (R 0)
      {(base 0) with gap := 2*physicalFeedbackGain r} (grade 0) (d-520) 2
      rawCost.primaryCount.coefficient
    let old := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m d R start count
    let fee := registeredCoarseSplitPrice (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis r m rawRates rawCost start fixed 0
    let extra := ((fee.coefficient:ℝ)-((old.2 1).coefficient:ℝ)).toNNReal
    let updated := rawCost.registeredSplitReserve 0 extra
    let bought := updated.physicalAtlasPrices atlas windows.window windows.closed windows.inside r m
    let par₃ := pricedGridParameters (κ:=κ) (q:=q) j β basis atlas windows r m rawRates updated
    let rates := prepaidGridRates (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis r m d R bought count par₃
    let later := earlyMixedWeightPrices (κ:=κ) (q:=q) j β basis atlas windows m d R rates
      updated.primaryCount.coefficient
    let budget := ∑ a, ((later a).1^2+(later a).2^2)
    let fast := mixedUnitFees (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis (R 0) (grade 0) (d-520)
    let slow := prepaidGridReturn (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis (R 0) (grade 0) (d-520) (start.det 0)
    ∃ limit : Pos, (limit:ℝ) < 1 ∧ ∀ h : ℝ, 0 < h → h ≤ limit →
      early.1*h^(3/160:ℝ) ≤ 1 ∧ early.2*h^(3/160:ℝ) ≤ 1 ∧
      h ≤ physicalFeedbackEntryCap r (start.det 0) (max fast.1 slow.1) ∧
      (∀ coeff gain : ℝ, coeff ≤ budget → 1/40 ≤ gain → coeff*h^gain ≤ 1) ∧
      h ≤ pricedGridAmplitudeCap (κ:=κ) (q:=q) j β basis atlas windows r m rawRates updated fraction := by
  intro start count par base early old fee extra updated bought par₃ rates later budget fast slow
  let cap := max 0 (max (max early.1 early.2) budget)
  have nonneg : 0 ≤ cap := le_max_left _ _
  have control := fixedSourceThreshold_spec nonneg (by norm_num : (0:ℝ) < 3/160)
    (zero_lt_one : (0:ℝ) < 1)
  have lower : 1 ≤ fast.1 := (mixedUnitFees_spec (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis (R 0) (grade 0) (d-520)).1
  have unit := physicalFeedbackEntryCap_spec (r:=r) (start.determinant 0).property
    (lower.trans (le_max_left fast.1 slow.1))
  have grid := pricedGridAmplitudeCap_spec (κ:=κ) (q:=q) j β basis atlas windows r m
    rawRates updated fraction
  let limit := min (fixedSourceThreshold cap (3/160) 1)
    (min (physicalFeedbackEntryCap r (start.det 0) (max fast.1 slow.1))
      (pricedGridAmplitudeCap (κ:=κ) (q:=q) j β basis atlas windows r m rawRates updated fraction))
  have lt : limit < 1 := (min_le_left _ _).trans_lt control.2.1
  refine ⟨⟨limit,lt_min control.1 (lt_min unit.1 grid.1)⟩,lt,?_⟩
  intro h hp small
  change h ≤ limit at small
  have paid : cap*h^(3/160:ℝ) ≤ 1 := by
    simpa only [one_mul,pow_one,mul_comm] using control.2.2 h 1 hp
      (small.trans (min_le_left _ _)) zero_lt_one le_rfl 1 le_rfl cap nonneg le_rfl
  have short : max early.1 early.2 ≤ cap := (le_max_left _ budget).trans (le_max_right _ _)
  have both := small.trans (min_le_right _ _)
  refine ⟨(mul_le_mul_of_nonneg_right ((le_max_left _ _).trans short)
    (Real.rpow_nonneg hp.le _)).trans paid,
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans short)
    (Real.rpow_nonneg hp.le _)).trans paid,both.trans (min_le_left _ _),?_,both.trans (min_le_right _ _)⟩
  intro coeff gain hc hg
  have le : budget ≤ cap := (le_max_right _ _).trans (le_max_right _ _)
  exact (mul_le_mul_of_nonneg_right (hc.trans le) (Real.rpow_nonneg hp.le _)).trans
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp
      (small.trans lt.le) ((by norm_num : (3:ℝ)/160 ≤ 1/40).trans hg)) nonneg).trans paid)

#print axioms exists_registered_split_amplitude

/-- Buy the two actual returns in order, on the same masks.  The cubic
spectrum is selected from the quadratic modes just obtained.  Its mean
vanishes by the primary character, and its seed includes both ordered
cross terms.  The three windows at the end are the inputs to the radial
fourth return, with both coefficient updates and the original loss. -/
theorem RegisteredGridSpectrum.purchased_sequential_windows
    (G : RegisteredGridSpectrum L U U U 0 Cut)
    (mean : MaterialGridMeanData (q:=q) j β basis site phase wave r m rawRates rawCost U U U 0)
    (move : (rawCost.meanMovement 0:ℝ) ≤ 3) (last : (rawCost.meanError 0:ℝ) ≤ 3)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (single : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ (grade 0) a (p a))
    (one : quarticModeBill L (0 : Fin 3).succ (grade 0) harm
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (fixed : Fin 2 → ℝ≥0) (width : site.exponent = fine)
    (cover : MixedPrimaryCover L U)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (charged : cover.countRate ≤ (Q).primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ ((Q).primaryCount.loss:ℝ)*τ)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (unique : Injective (fun c => (G.origin c,idx c)))
    (body : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (mask : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (W : Cut → Set M) (domain samples : Cut → Set X)
    (covers : ∀ c, tsupport (G.partition c) ⊆ W c)
    (geometry : ∀ c, (tsupport (G.partition c)).Nonempty →
      let e := site.chart (G.origin c)
      IsOpen (domain c) ∧ samples c ⊆ domain c ∧ domain c ⊆ e.target ∧
      e.symm '' samples c ⊆ site.window (G.origin c) ∧
      W c ⊆ e.symm '' samples c ∧ samples c ⊆ Metric.closedBall
        (nativeGridCenter (origin (G.origin c)) mesh (idx c)) (materialGridRadius n mesh))
    (home : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      let c := mixedGridCell G.labels a
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ W c ∧
      RegisteredHarmonicPairJet L (grade 0) coarse fine (allowanceAt (0 : Fin 2) fixed)
        (G.origin c) (domain c) (samples c) (mixedGridLabel G.labels a) (p a))
    (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (calibrated : rawRates 0 = MaterialGridKernelCosts.rates basis (inverse 0))
    (carry : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
    (collar : 2*materialGridRadius n mesh ≤ site.atlas.radius)
    (spacing : ∀ Δ : ℝ, site.amplitude^(P).detLoss ≤ (commonMaterialDeterminantPrice rawCost.determinant:ℝ)*Δ →
      materialGridRadius n mesh ≤ (commonMaterialSpectralFraction
        (fun k ↦ (kernel k).spectralFraction j β basis (inverse k)):ℝ)*Δ)
    (source : ∀ a : Fin G.count, 2 ≤ (mixedGridLabel G.labels a).support.card →
      let c := mixedGridCell G.labels a
      let o := G.origin c
      let center := nativeGridCenter (origin o) mesh (idx c)
      Metric.closedBall center (materialGridRadius n mesh) ⊆ site.obs o →
      ∃ x Δ : ℝ, (x = coarse ∨ x = fine) ∧ Δ ≤ 1 ∧
        site.amplitude^(P).detLoss ≤ (rawCost.det 0:ℝ)*Δ ∧
        Nonempty (MaterialGridCarrierSource (q:=q) L j β basis (inverse 0) (kernel 0)
          (grade 0+3+(d-520)) o (mixedGridLabel G.labels a) center (materialGridRadius n mesh) x Δ))
    (size : (mesh:ℝ) ≤ 1)
    (fits : ∀ y : ℝ, (y = coarse ∨ y = fine) → Real.sqrt (site.amplitude^y) ≤ mesh)
    (primary : ∀ y : ℝ, (y = coarse ∨ y = fine) → ∀ a z, z ∈ site.obs a →
      let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      (L).observedVelocityWindow U a (order 0) w ((book).2 0) τ 0 z)
    (zero : U.weight.mean = 0)
    (move₃ : (rawCost.meanMovement 1:ℝ) ≤ 3) (last₃ : (rawCost.meanError 1:ℝ) ≤ 3)
    (calibrated₃ : rawRates 1 = MaterialGridKernelCosts.rates basis (inverse 1))
    (fraction : Pos)
    (small : site.amplitude ≤ ((exists_registered_split_amplitude (κ:=κ) (q:=q)
      j β basis r m rawRates rawCost site.atlas windows₀ fixed fraction).choose:ℝ)) :
    let fee := pricesAt fixed 0
    let extra := ((fee.coefficient:ℝ)-(((book).2 1).coefficient:ℝ)).toNNReal
    let updated := rawCost.registeredSplitReserve 0 extra
    let bought := updated.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let more := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis m d R bought (nativeGridCountRate «ι» n)
    let fee₃ := registeredCoarseSplitPrice (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis r m rawRates updated bought fixed 1
    let increment := ((fee₃.coefficient:ℝ)-((more.2 2).coefficient:ℝ)).toNNReal
    let finalCost := updated.registeredSplitReserve 1 increment
    let finalPrices := finalCost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let finalBook := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis m d R finalPrices (nativeGridCountRate «ι» n)
    let exit := registeredSplitExitPrices (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis r m rawRates rawCost Q fixed
    ∃ A : RegisteredSplitStage (q:=q) j β basis site phase wave r m rawRates rawCost U U U 0 Cut,
      A.spectrum = G ∧ A.mean = mean ∧ A.output.carriedByRooms W G.palette ∧
    ∃ two : A.output.hasLetterOrder 2,
    let H := RegisteredGridSpectrum.of_occupied_modes L U A.output U 1 cover.hasLetterOrder
      (fun _ => two) (fun bad => by change 2 ≤ (1:ℕ) at bad; omega)
      G.origin G.body G.partition G.carries
    ∀ (rooms₃ : RegisteredGridSpectrum.roomPaletteBound site phase wave H cover)
      (harm₃ : QuarticComponentData n «ι» H.count) (p₃ : Fin H.count → QuarticModeField n M),
      (∀ a, (mixedGridLabel H.labels a).support.card ≤ 1 →
        H.reads harm₃ a ∧ harm₃.ModeReady site.chart site.obs site.reference site.σ site.δ
          (grade 1) a (p₃ a)) →
      quarticModeBill L (1 : Fin 3).succ (grade 1) harm₃
        (fun a ↦ (mixedGridLabel H.labels a).support.card ≤ 1) →
      (∀ a, (mixedGridLabel H.labels a).support.card ≤ 1 →
        let c := mixedGridCell H.labels a
        let growth := ((1+1:ℕ):ℝ≥0)*bought.primaryCount.loss
        let seed := (more.1 1).positiveRate.value site.amplitude site.δ τ 1
        tsupport (p₃ a).realField ∪ tsupport (p₃ a).imagField ⊆ W c ∧
        RegisteredHarmonicPairJet L (grade 1) coarse fine
          (seed*site.amplitude^(-(growth:ℝ)*τ)*(fixed 1:ℝ))
          (H.origin c) (domain c) (samples c) (mixedGridLabel H.labels a) (p₃ a)) →
      (∀ a : Fin H.count, 2 ≤ (mixedGridLabel H.labels a).support.card →
        let c := mixedGridCell H.labels a
        let o := H.origin c
        let center := nativeGridCenter (origin o) mesh (idx c)
        Metric.closedBall center (materialGridRadius n mesh) ⊆ site.obs o →
        ∃ x Δ : ℝ, (x = coarse ∨ x = fine) ∧ Δ ≤ 1 ∧
          site.amplitude^(P).detLoss ≤ (rawCost.det 1:ℝ)*Δ ∧
          Nonempty (MaterialGridCarrierSource (q:=q) L j β basis (inverse 1) (kernel 1)
            (order 1) o (mixedGridLabel H.labels a) center (materialGridRadius n mesh) x Δ)) →
      ∃ B : RegisteredSplitStage (q:=q) j β basis site phase wave r m rawRates updated U A.output U 1 Cut,
        B.spectrum = H ∧ B.output.weight.mean = 0 ∧ B.output.hasLetterOrder 3 ∧
        B.output.carriedByRooms W H.palette ∧
        (∃ original : RegisteredSplitStage (q:=q) j β basis site phase wave r m rawRates rawCost
          U A.output U 1 Cut, original.output = B.output ∧ original.spectrum = B.spectrum) ∧
        nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
          j β basis r m R finalPrices (nativeGridCountRate «ι» n) = P ∧
        finalBook.2 0 = (book).2 0 ∧ finalBook.2 1 = more.2 1 ∧
        exit 0 = more.2 1 ∧ exit 1 = finalBook.2 2 ∧
        (∀ t : Fin 2, (exit t).loss ≤ ((book).2 t.succ).loss) ∧
        ∀ y : ℝ, (y = coarse ∨ y = fine) →
        let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ∀ o z, z ∈ site.obs o →
          (L).observedVelocityWindow U o (order 2) v ((book).2 0) τ 0 z ∧
          (L).observedVelocityWindow A.output o (order 2) v (more.2 1) τ 1 z ∧
          (L).observedVelocityWindow B.output o (order 2) v (finalBook.2 2) τ 2 z := by
  intro fee extra updated bought more fee₃ increment finalCost finalPrices finalBook exit
  obtain ⟨earlyMove,earlyLast,short,discount,allowed⟩ :=
    (exists_registered_split_amplitude (κ:=κ) (q:=q) j β basis r m rawRates rawCost
      site.atlas windows₀ fixed fraction).choose_spec.2 site.amplitude site.positive small
  obtain ⟨A,same,hmean,two,carried,eq,first,_,_,readV⟩ :=
    RegisteredGridSpectrum.purchased_quadratic_windows (q:=q) j β basis site phase wave r m
      rawRates rawCost G mean move last harm p single one fixed width cover rooms overlap charged loss
      origin mesh idx unique body mask W domain samples covers geometry home inverse kernel
      calibrated carry collar spacing source size fits primary earlyMove earlyLast short
  refine ⟨A,same,hmean,carried,two,?_⟩
  intro H rooms₃ harm₃ p₃ single₃ one₃ home₃ source₃
  have selected (a : Fin A.output.weight.count) :
      ∃ (o : «ι») (palette : Finset κ) (O : Set X),
        A.output.label a ∈ selectedReturnWordSet palette 2 O ((L).forcing U U U 0 o) := by
    let c := mixedGridCell A.spectrum.labels a
    exact ⟨A.spectrum.origin c,A.spectrum.palette c,A.spectrum.body c,
      (mixedGridIndex A.spectrum.labels a).2.property⟩
  let mean₃ := selectedQuadratic_cubicMeanData (q:=q) j β basis site phase wave r m rawRates
    updated U A.output U cover zero selected
  have primaryAt (k : Fin 3) (y : ℝ) (hy : y = coarse ∨ y = fine) (o : «ι») (z : X)
      (hz : z ∈ site.obs o) :
      let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      (L).observedVelocityWindow U o (order k) v ((book).2 0) τ 0 z := by
    intro v
    have bound : order k ≤ order 0 :=
      (quarticFeedbackSourceOrder_le m d k).trans_eq (quarticFeedbackSourceOrder_values m d).1.symm
    obtain ⟨O,f,op,hit,inside,table,cost⟩ := primary y hy o z hz
    refine ⟨O,f,op,hit,inside,?_,cost⟩
    intro a
    obtain ⟨left,right⟩ := table a
    exact ⟨⟨left.smooth,left.smooth.of_le (by simp),left.budget.2.1,
        fun t ht x hx => left.budget.2.2 t (ht.trans bound) x hx⟩,
      ⟨right.smooth,right.smooth.of_le (by simp),right.budget.2.1,
        fun t ht x hx => right.budget.2.2 t (ht.trans bound) x hx⟩⟩
  have retained : more.2 0 = (book).2 0 := first 0 (by decide)
  have primary₃ (y : ℝ) (hy : y = coarse ∨ y = fine) (o : «ι») (z : X) (hz : z ∈ site.obs o) :
      let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      (L).observedVelocityWindow U o (order 1) v (more.2 0) τ 0 z := by
    rw [retained]
    exact primaryAt 1 y hy o z hz
  have sameParams :
      nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis r m R
        (updated.physicalAtlasPrices site.atlas site.window site.closed site.inside r m)
        (nativeGridCountRate «ι» n) = P := eq
  obtain ⟨B,same₃,hmean₃,three,carried₃,eq₃,prior,_,_,readZ⟩ :=
    RegisteredGridSpectrum.purchased_cubic_windows (q:=q) j β basis site phase wave r m rawRates
      updated H mean₃ move₃ last₃ harm₃ p₃ single₃ one₃ fixed (by rw [sameParams]; exact width)
      cover rooms₃ overlap charged (by rw [sameParams]; exact loss) origin mesh idx unique body mask
      W domain samples covers geometry (by rw [sameParams]; exact home₃) inverse kernel calibrated₃
      carry collar (by rw [sameParams]; exact spacing) (by rw [sameParams]; exact source₃)
      size (by rw [sameParams]; exact fits) (by rw [sameParams]; exact primary₃)
      (by rw [sameParams]; exact fun y hy o z hz => readV 1 (by decide) y hy o z hz)
      le_rfl discount le_rfl fraction allowed
  have noCubic : B.output.weight.mean = 0 := by
    have empty : B.mean.count = 0 := by rw [hmean₃] <;> rfl
    change (∑ t, (B.mean.summands t).field) = 0
    exact Finset.sum_eq_zero fun i _ => (Nat.not_lt_zero i.val (i.isLt.trans_eq empty)).elim
  obtain ⟨fee₂,feeLast,losses⟩ := registered_split_exit_prices (q:=q) j β basis site
    r m rawRates rawCost fixed
  refine ⟨B,same₃,noCubic,three,carried₃,
    RegisteredSplitStage.restore_cubic (q:=q) j β basis site phase wave r m rawRates rawCost extra B,
    eq₃.trans eq,(prior 0 (by decide)).trans retained,prior 1 (by decide),
    fee₂,feeLast,losses,?_⟩
  intro y hy v o z hz
  refine ⟨primaryAt 2 y hy o z hz,readV 2 (by decide) y hy o z hz,?_⟩
  have third := readZ 2 (by decide)
  rw [sameParams] at third
  exact third y hy o z hz

#print axioms RegisteredGridSpectrum.purchased_sequential_windows

end CriticalEmbedding.Convergence
end
