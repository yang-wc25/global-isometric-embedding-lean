import CriticalEmbedding.Feedback.MixedHarmonicBook
import CriticalEmbedding.Feedback.PrimaryMomentSchedule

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
local notation "coarseFees" => registeredCoarseSplitPrice (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
  j β basis r m rawRates rawCost Q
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
section MixedGridChargedReturn
local notation:max "baseAt" sh:arg => ((mixedGridWord L (G).labels (G).origin sh) : Index → Word)
local notation "maskAt" => (fun a : Index => fun y : X =>
  (G).partition (cell a) ((site.chart ((G).origin (cell a))).symm y))
local notation:max "entryAt" sh:arg => (fun a : Index =>
  (baseAt sh a).prepaidMaterialCell j L U V Z i.castSucc (maskAt a) (order i.castSucc)
    ((Q).mask i.castSucc) ((book).2 0) ((book).2 1) ((book).2 2) τ)
local notation "entryOrder" => (grade i.castSucc+3+indexDepth)

set_option maxHeartbeats 18000000 in
/-- Compute the cubic incoming loss by retaining both ordered terms
of the folded Gram rate and the full returned quadratic rate. -/
theorem registered_cubic_incoming_loss
    (zero : (rawCost.mean 0).loss = 0) :
    let C := (Q).primaryCount.loss
    let p := (Q).primary.loss
    ((book).1 1).positiveRate.loss =
      p+(2*C+((p+p)+((grade 0+2:ℕ):ℝ≥0))) := by
  intro C p
  let w := (prepaidGridReturn (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis (R 0) (grade 0) d ((Q).det 0)).2
  have cost : w.loss = ((grade 0+2:ℕ):ℝ≥0) :=
    (prepaidGridReturn_spec (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis (R 0) (grade 0) d ((Q).det 0)).2
  have quadratic : ((book).2 1).loss = 2*C+((p+p)+((grade 0+2:ℕ):ℝ≥0)) := by
    change max (rawCost.mean 0).loss
      ((0+((2:ℕ):ℝ≥0)*C) + (0 + ((0+0+max (0+p+p) (0+p+p))+w.loss))) = _
    have nn (x : ℝ≥0) : max 0 x = x := max_eq_right bot_le
    simp only [zero,cost,max_self,zero_add,nn,show ((2:ℕ):ℝ≥0) = (2:ℝ≥0) by norm_num]
  rw [← quadratic]
  let t := ((book).2 1).loss
  change 0+0+max (max (0+p+t) (0+t+p)) (max (0+p+t) (0+t+p)) = p+t
  simp only [zero_add,add_comm t p,max_self]

open Coefficients.FlagStarRows.SmallPaths in
set_option maxHeartbeats 18000000 in
theorem registered_double_window_growth
    (zero : (rawCost.mean 0).loss = 0)
    (primary : rawCost.primary.loss = rawCost.primaryCount.loss +
      ((quarticFeedbackOrder m d:ℕ):ℝ≥0))
    (reserve : ((8*(grade 0+3):ℕ):ℝ≥0) ≤ (rawCost.mean 1).loss)
    (t : Fin 2) {s : ℕ} (steps : s ≤ 2*d+2) :
    let g := grade t.castSucc
    let growth := registeredHomeGrowth t d g (Q).primaryCount.loss
      ((book).1 t.castSucc).positiveRate.loss (rawCost.mean t).loss
    ((s+1:ℕ):ℝ) ≤ (growth:ℝ)+((g+2:ℕ):ℝ) := by
  refine registered_home_double_grade m d t (Q).primaryCount.loss
    ((book).1 t.castSucc).positiveRate.loss (rawCost.mean t).loss ?_ ?_ steps
  · intro h
    subst t
    have read := registered_cubic_incoming_loss (q:=q) j β basis site r m rawRates rawCost zero
    change (Q).primary.loss = (Q).primaryCount.loss + ((m+5+3*d:ℕ):ℝ≥0) at primary
    rw [← primary]
    exact read
  · intro h
    subst t
    exact reserve

open Coefficients.FlagStarRows.SmallPaths in
set_option maxHeartbeats 18000000 in
/-- This alternative growth uses only the maximum already in the
cubic velocity loss. The coefficient remains unchanged. -/
theorem registered_home_double_fee (factor fixed : ℝ≥0) :
    let growth := registeredHomeGrowth i d (grade i.castSucc) (Q).primaryCount.loss
      (sourceFee).loss (rawCost.mean i).loss
    let count := (ForcingSeedRate.fixed factor).times (Q).primaryCount
    let rate := ((sourceFee).times ⟨1,growth⟩).times (registeredGaussianSlot (grade i.castSucc) fixed)
    let combined := (count.times rate).plus mixedFee
    let fee := (rawCost.mean i).plus ((ForcingSeedRate.fixed ((Q).chart i)).times combined)
    fee.loss ≤ ((book).2 i.succ).loss := by
  intro growth count rate combined fee
  let full := (prepaidGridReturn (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis (R i.castSucc) (grade i.castSucc) d ((Q).det i.castSucc)).2
  let chart := ForcingSeedRate.fixed ((Q).chart i)
  let before := mixedActiveSeedRate (i.val+2) (Q).primaryCount cuts (chart.times ((sourceFee).times full))
  have old : (book).2 i.succ = (rawCost.mean i).plus before := by fin_cases i <;> rfl
  have priced := (prepaidGridReturn_spec (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis (R i.castSucc) (grade i.castSucc) indexDepth ((Q).det i.castSucc)).2
  have eq : (slot).loss = full.loss := priced.trans
    (prepaidGridReturn_spec (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis (R i.castSucc) (grade i.castSucc) d ((Q).det i.castSucc)).2.symm
  let head := (cuts).loss+((i.val+2:ℕ):ℝ≥0)*(Q).primaryCount.loss
  have prior : (mixedFee).loss = before.loss := by
    change head + ((sourceFee).loss + (slot).loss) =
      head + (0 + ((sourceFee).loss + full.loss))
    simp only [eq,zero_add]
  rw [old]
  change max (rawCost.mean i).loss (0+max (count.times rate).loss (mixedFee).loss) ≤
    max (rawCost.mean i).loss before.loss
  rw [zero_add,← prior]
  refine max_le (le_max_left _ _) (max_le ?_ (le_max_right _ _))
  by_cases h : (Q).primaryCount.loss +
      ((sourceFee).loss + (d:ℝ≥0) + ((grade i.castSucc+2:ℕ):ℝ≥0)) ≤ (rawCost.mean i).loss
  · apply le_trans _ (le_max_left _ _)
    change 0+(Q).primaryCount.loss +
      ((sourceFee).loss+growth+((grade i.castSucc+2:ℕ):ℝ≥0)) ≤ (rawCost.mean i).loss
    unfold growth registeredHomeGrowth
    rw [zero_add,if_pos h]
    exact h
  · apply le_trans _ (le_max_right _ _)
    apply (registered_gaussian_loss_iff (q:=q) (j:=j) (β:=β) (basis:=basis)
      (site:=site) (r:=r) (m:=m) (rawRates:=rawRates) (rawCost:=rawCost) (i:=i) factor rate).2
    change (sourceFee).loss+growth+((grade i.castSucc+2:ℕ):ℝ≥0) ≤ _
    unfold growth registeredHomeGrowth
    rw [if_neg h,add_right_comm]

#print axioms registered_cubic_incoming_loss
#print axioms registered_double_window_growth
#print axioms registered_home_double_fee

open Coefficients.FlagStarRows.SmallPaths in
set_option maxHeartbeats 25000000 in
/-- The two actual schedules, before and after the first coefficient
increase. The reserve is fixed before either price table is read. -/
theorem registered_actual_double_window_growth
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (N : ℕ)
    (det : Fin 3 → Pos) (dim : ℕ) (power : Pos)
    (count slots : ℕ) (pre : ℝ) (mass intensity shape frequency bump : ℝ≥0) :
    let geo : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let reserve := registeredPrimaryReserve ids N (grade 0+3) (2*d+1+1)
    let base := registeredReservedSeed det reserve
    let raw := registeredPhysicalAtomsFrom geo r m count slots base dim power pre
      mass intensity shape frequency
    let actual := registeredFirstMovement raw
    ∀ late : Bool,
      let K := if late then actual.registeredSplitReserve 0 bump else actual
      let prices := K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
      let prior := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m d R prices
        (nativeGridCountRate «ι» n)
      ∀ t : Fin 2, ∀ s ≤ 2*d+2,
        let g := grade t.castSucc
        let growth := registeredHomeGrowth t d g prices.primaryCount.loss
          (prior.1 t.castSucc).positiveRate.loss (K.mean t).loss
        ((s+1:ℕ):ℝ) ≤ (growth:ℝ)+((g+2:ℕ):ℝ) := by
  intro geo reserve base raw actual late K prices prior t s hs
  have cap : ((8*(grade 0+3):ℕ):ℝ≥0) ≤ (base.mean 1).loss := by
    unfold base
    rw [registered_reserved_seed_loss]
    exact Nat.cast_le.mpr (registered_home_double_reserve n r m N ids)
  refine registered_double_window_growth (q:=q) j β basis site r m rawRates K ?_ ?_ ?_ t hs
  · cases late <;> rfl
  · cases late <;> rfl
  · cases late <;> exact cap

#print axioms registered_actual_double_window_growth

open Coefficients.FlagStarRows.SmallPaths in
set_option maxHeartbeats 72000000 in
/-- Use the unused spectral component of the band price at the two
actual home widths. All coefficients, losses, earlier velocities and
the final observation are those of the original split purchase. -/
theorem RegisteredSplitStage.mixed_harmonic_book_double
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
      let growth := registeredHomeGrowth i d (grade i.castSucc) (Q).primaryCount.loss (sourceFee).loss (rawCost.mean i).loss
      let seed := (sourceFee).value site.amplitude site.δ τ i.val
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ W c ∧
      RegisteredHarmonicPairJet L (grade i.castSucc) coarse fine
        (seed*site.amplitude^(-(growth:ℝ)*τ)*
          site.amplitude^(-((grade i.castSucc+2:ℕ):ℝ)*(P).η)*(fixed i:ℝ))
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
  let growth := registeredHomeGrowth i d (grade i.castSucc) (Q).primaryCount.loss (sourceFee).loss (rawCost.mean i).loss
  let factor : ℝ≥0 := ⟨8*((Fintype.card «ι»:ℝ)*(2*(Real.sqrt (n:ℝ)+1)+5)^n),by positivity⟩
  let count := (ForcingSeedRate.fixed factor).times (Q).primaryCount
  let rate := ((sourceFee).times ⟨1,growth⟩).times (registeredGaussianSlot (grade i.castSucc) (fixed i))
  let combined := (count.times rate).plus mixedFee
  let joint := (rawCost.mean i).plus ((ForcingSeedRate.fixed ((Q).chart i)).times combined)
  have purchased := registered_split_observer_reserve (q:=q) j β basis site phase wave r m
    rawRates rawCost i joint
  refine ⟨purchased.1,purchased.2.1,purchased.2.2.1,purchased.2.2.2.1,?_⟩
  intro k laterK N y kind v b z hz
  let seed := (sourceFee).value site.amplitude site.δ τ i.val
  let source := fun a : Index => (G).origin (cell a)
  let body := fun a : Index => samples (cell a)
  have leFee : joint.loss ≤ ((book).2 i.succ).loss :=
    registered_home_double_fee (q:=q) (i:=i) j β basis site r m rawRates rawCost factor (fixed i)
  apply purchased.2.2.2.2 leFee Out b N v (i.val+1) z
  let p := (site.chart b).symm z
  let cells := Finset.univ.filter (fun c : Cut => (tsupport ((G).partition c)).Nonempty ∧
    site.chart ((G).origin c) p ∈ Metric.closedBall
      (nativeGridCenter (origin ((G).origin c)) mesh (idx c)) (materialGridRadius n mesh))
  have placed (a : Index) (_ : single a)
      (hit : p ∈ (site.chart (source a)).symm '' body a) : cell a ∈ cells :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,active a,by
      obtain ⟨_,sub,target,_,_,ball⟩ := geometry _ (active a)
      obtain ⟨t,ht,eq⟩ := hit
      have he : site.chart ((G).origin (cell a)) p = t :=
        (congrArg (fun u => site.chart ((G).origin (cell a)) u) eq.symm).trans
          ((site.chart ((G).origin (cell a))).right_inv (target (sub ht)))
      rw [he]
      exact ball ht⟩
  have cellPrice := RegisteredSplitStage.harmonic_return_cells j β basis site phase wave r m rawRates rawCost
    A cover rooms charged loss origin mesh idx unique p cells (fun _ hc => (Finset.mem_filter.mp hc).2)
  have below : N ≤ grade i.castSucc+2 := quarticFeedback_earlier_order m d i.castSucc k laterK
  refine RegisteredSplitStage.observed_from_mixed_slots j β basis site phase wave r m rawRates rawCost
    A shape blank outer inside bands rows cover rooms overlap charged loss k laterK y kind b z hz
      (fun a => (G).origin (cell a)) (fun a => domain (cell a))
      (fun a => samples (cell a)) (fun a => samples (cell a))
      (fun a _ => by
        obtain ⟨op,sub,target,contained,_,_⟩ := geometry _ (active a)
        exact ⟨op,Subset.rfl,sub,target,contained⟩)
      (fun a ha => (home a ha).1.trans (geometry _ (active a)).2.2.2.2.1)
      count rate cells placed cellPrice ?_
  · intro a ha
    obtain ⟨x,u,f,band,span,first,second,bound⟩ := (home a ha).2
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
    exact ⟨_,⟨first.change_width (v:=v) below Subset.rfl Subset.rfl,
      second.change_width (v:=v) below Subset.rfl Subset.rfl⟩,
      registered_gaussian_across_bands_spectral (e:=coarse) (x:=x) (y:=y) (β:=(P).β) (η:=(P).η)
        site.positive site.small dp (P).beta_pos.le (P).eta_pos.le band kind
        inside u.property span _ (fixed i) below (paid.registered_growth site.positive dp growth)
        first.budget.2.1 bound⟩

#print axioms RegisteredSplitStage.mixed_harmonic_book_double

end MixedGridChargedReturn
end CriticalEmbedding.Convergence
end
