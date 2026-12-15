import CriticalEmbedding.Convergence.NativeRegisteredPaidReturns

/-!
# Observation windows of registered successors

The mixed slots use their paid geometry, folded covectors and actual
sine and cosine fields. A change of slow radius uses only the beta
loss, leaving the preselected eta margin for the single-letter slots.
-/

noncomputable section

open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace RegisteredGridSpectrum

private theorem registered_width_fee {h δ x y base β η seed f : ℝ} {N : ℕ}
    (hh : 0 < h) (small : h ≤ 1) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (half : h^η ≤ 1/2) (old : x = base ∨ x = base+2*β) (next : y = base ∨ y = base+2*β)
    (slot : ForcingSeedRate) (grade : (N:ℝ) ≤ slot.loss) (one : 1 ≤ (slot.loss:ℝ))
    (hf : 0 ≤ f) (bound : f ≤ seed*slot.value h δ 0 1) :
    (max 1 (Real.sqrt (h^y)/Real.sqrt (h^x)))^N*f ≤ seed*slot.value h δ (β+η) 1/2 := by
  have first := forcingSeed_width_ratio hh small hβ (le_refl (0:ℝ)) old next N
  rw [add_zero] at first
  have loss : -(slot.loss:ℝ)*(β+η)+η ≤ -(N:ℝ)*β := by
    linarith only [mul_le_mul_of_nonneg_right grade hβ, mul_le_mul_of_nonneg_right one hη]
  have ratio : (max 1 (Real.sqrt (h^y)/Real.sqrt (h^x)))^N ≤
      h^(-(slot.loss:ℝ)*(β+η))*(1/2) := by
    apply (first.trans (Real.rpow_le_rpow_of_exponent_ge hh small loss)).trans
    rw [Real.rpow_add hh]
    exact mul_le_mul_of_nonneg_left half (Real.rpow_nonneg hh.le _)
  apply (mul_le_mul ratio bound hf (mul_nonneg (Real.rpow_nonneg hh.le _) (by norm_num))).trans_eq
  simp only [ForcingSeedRate.value,mul_zero,Real.rpow_zero,mul_one]
  ring

private theorem registered_seed_price {h δ τ countLoss x : ℝ} {d k : ℕ} {smallCount cuts : ℝ≥0}
    (primary incoming : ForcingSeedRate)
    (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ)
    (many : smallCount ≤ primary.coefficient) (loss : countLoss ≤ (primary.loss:ℝ)*τ)
    (zero : 0 ≤ x)
    (paid : x ≤ ((cuts:ℝ)*(1+2*(smallCount:ℝ))^d*incoming.coefficient)*
      h^(-((0:ℝ)+(d:ℝ)*countLoss+(incoming.loss:ℝ)*τ))*δ^(-3*(k:ℝ)/2)) :
    (mixedActiveSeedRate d primary (ForcingSeedRate.fixed cuts) incoming).Pays h δ τ k x := by
  have le : (smallCount:ℝ) ≤ primary.coefficient := by exact_mod_cast many
  have poly : 1+2*(smallCount:ℝ) ≤ 1+2*(primary.coefficient:ℝ) := by linarith only [le]
  have exponent : -((0:ℝ)+(d:ℝ)*(primary.loss:ℝ)+(incoming.loss:ℝ))*τ ≤
      -((0:ℝ)+(d:ℝ)*countLoss+(incoming.loss:ℝ)*τ) := by
    linarith only [mul_le_mul_of_nonneg_left loss (Nat.cast_nonneg (α:=ℝ) d)]
  refine ⟨zero,paid.trans ?_⟩
  simp only [mixedActiveSeedRate,ForcingSeedRate.value,ForcingSeedRate.fixed,NNReal.coe_mul,NNReal.coe_pow,
    NNReal.coe_add,NNReal.coe_one,NNReal.coe_zero,NNReal.coe_natCast,NNReal.coe_ofNat]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) poly d) cuts.2) incoming.coefficient.2)
    (Real.rpow_le_rpow_of_exponent_ge hh small exponent) (Real.rpow_nonneg hh.le _) (by positivity))
    (Real.rpow_nonneg hδ.le _)

private theorem registered_sum_price {A : Type*} (active : Finset A) (seed : A → ℝ)
    (h δ τ : ℝ) (hh : 0 < h) (hδ : 0 < δ) (primary incoming slot : ForcingSeedRate)
    (d k : ℕ) (cuts chart : ℝ≥0)
    (paid : (mixedActiveSeedRate d primary (ForcingSeedRate.fixed cuts) incoming).Pays
      h δ τ k (∑ a ∈ active,seed a)) :
    (∑ a ∈ active, (chart:ℝ)*(seed a*slot.value h δ τ 1/2)) ≤
      (mixedActiveSeedRate d primary (ForcingSeedRate.fixed cuts)
        ((ForcingSeedRate.fixed chart).times (incoming.times slot))).value h δ τ (k+1)/2 := by
  have unit : slot.Pays h δ τ 1 (slot.value h δ τ 1) :=
    ⟨slot.value_nonneg hh.le hδ.le τ 1,le_rfl⟩
  have both := paid.mul hh hδ unit
  have total := ForcingSeedRate.Pays.chart hh hδ both chart (mul_nonneg chart.property both.nonneg) le_rfl
  have eq : (ForcingSeedRate.fixed chart).times
      ((mixedActiveSeedRate d primary (ForcingSeedRate.fixed cuts) incoming).times slot) =
      mixedActiveSeedRate d primary (ForcingSeedRate.fixed cuts)
        ((ForcingSeedRate.fixed chart).times (incoming.times slot)) := by
    unfold ForcingSeedRate.fixed ForcingSeedRate.times mixedActiveSeedRate
    congr 1 <;> ring
  rw [eq] at total
  rw [← Finset.mul_sum,← Finset.sum_div,← Finset.sum_mul,← mul_div_assoc]
  exact div_le_div_of_nonneg_right total.bound (by norm_num)

variable {κ «ι» J S F Cut M : Type*} {n q : ℕ} [DecidableEq κ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype «ι»] [T2Space M] [Fintype Cut] [DecidableEq «ι»] [CompactSpace M] [DecidableEq Cut]

variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)
  {U V Z : MixedPhysicalWeight κ n M} (i : Fin 2) (site : MixedPhysicalSite κ «ι» n M)
  (phase : κ → M → ℝ) (wave : κ → ℝ)

local notation "live" => site.withMaterialPhases phase wave
local notation "stageᵢ" => i.castSucc
local notation "X" => E n
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Weight" => MixedPhysicalWeight κ n M

private theorem registered_later_observer (out : Weight)
    (a : Fin out.weight.count) (m d : ℕ) (k : Fin 3) (v : Pos) (hv : (v:ℝ) ≤ 1)
    (s b : «ι») (z : X) (hz : z ∈ site.obs b)
    (Ω Z K : Set X) (opened : IsOpen Ω) (sample : Z ⊆ Ω) (inside : Ω ⊆ (site.chart s).target)
    (subset : K ⊆ Z) (carry : (site.chart s).symm '' K ⊆ site.window s)
    (hit : (site.chart b).symm z ∈ (site.chart s).symm '' K) (fee total : ℝ) :
    let N := quarticFeedbackSourceOrder m d k
    let T (u : «ι») := WeightCarrierTable.integer out.weight out.label ((live).phase u) ((live).wavelength u)
    let read (u : «ι») := fun y ↦ fullIntegerVelocityOperators (T u) (site.chart u) y (some a)
    let chart := returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m d
    fee ≤ total →
    (ForcingJet N v Ω Z (fun y ↦ (read s y).1) fee ∧ ForcingJet N v Ω Z (fun y ↦ (read s y).2) fee) →
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
      ForcingJet N v O {z} (fun y ↦ (read b y).1) ((chart:ℝ)*total) ∧
      ForcingJet N v O {z} (fun y ↦ (read b y).2) ((chart:ℝ)*total) := by
  intro N T read chart bound jets
  have target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz
  obtain ⟨x,placed,same⟩ := hit
  have xs := subset placed
  have xd := sample xs
  have xt := inside xd
  have avail : (site.chart b).symm z ∈ (site.chart s).source :=
    same ▸ (site.chart s).map_target xt
  have atX : site.chart s ((site.chart b).symm z) = x := by rw [← same]; exact (site.chart s).right_inv xt
  have trans := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N
  let A := site.atlas.returnedVelocityTransition site.window site.closed site.inside N
  obtain ⟨O,op,present,left,right⟩ :=
    returnedVelocity_at_observer out site phase wave s b (some a) N v hv Ω Z opened z target avail A
      (by exact_mod_cast trans.1)
      (by change site.chart s ((site.chart b).symm z) ∈ Ω; rw [atX]; exact xd)
      (by change site.chart s ((site.chart b).symm z) ∈ Z; rw [atX]; exact xs)
      (fun t ht hN ↦ trans.2 site.center site.scale site.smallScale _ _ z hz (carry ⟨x,placed,same⟩) t ht (by omega))
      fee jets
  have upper : (returnedVelocityChartPrice A N:ℝ)*fee ≤ (chart:ℝ)*total :=
    mul_le_mul (by exact_mod_cast returnedVelocityAtlasBudget_covers site m d k) bound
      jets.1.budget.2.1 chart.2
  exact ⟨O,op,present,left.increase upper,right.increase upper⟩

variable (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i.castSucc Cut)
  (r m : ℕ) (cost : NativeGridSeedCosts) (inverse : Fin 3 → MixedInverseRates)
  (geo : Cut → (κ →₀ ℤ) → MixedIntegerWord κ «ι» S F n q)
local notation "cell" => mixedGridCell G.labels
local notation "key" => mixedGridLabel G.labels
local notation "maskAt" => (fun (a : Fin G.count) (y : X) ↦ G.partition (cell a) (((live).chart (G.origin (cell a))).symm y))
local notation "depthₛ" => (nativeGridFeedbackDepth n r)
local notation "orderₛ" => (quarticFeedbackSourceOrder m depthₛ stageᵢ)
local notation "grade" => quarticFeedbackBase m depthₛ stageᵢ
local notation "windowsₛ" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "pricesₛ" => (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m)
local notation "countₛ" => (nativeGridCountRate «ι» n)
local notation "chosenRaw" => (fun t : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse t))
local notation "buf₀" => (fun t : Fin 3 ↦ (chosenRaw t).buffered)
local notation "par₀" => (pricedGridParameters (κ:=κ) (q:=q) j β basis site.atlas windowsₛ r m chosenRaw cost)
local notation "tau₀" => ((par₀).β+(par₀).η)
local notation "pbook₀" => (prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m depthₛ buf₀ pricesₛ countₛ)
local notation "prate₀" => (prepaidGridRates (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis r m depthₛ buf₀ pricesₛ countₛ par₀)
local notation "slot₀" => (prepaidGridReturn (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis (buf₀ stageᵢ) grade depthₛ ((pricesₛ).det stageᵢ)).2
local notation "incoming₀" => ((pbook₀).1 stageᵢ).positiveRate
local notation "chart₀" => ((pricesₛ).chart i)
local notation "modes₀" => (mixedActiveSeedRate (i.val+2) (pricesₛ).primaryCount (ForcingSeedRate.fixed countₛ)
  ((ForcingSeedRate.fixed chart₀).times ((incoming₀).times slot₀)))
local notation "words₀" => (fun a : Fin G.count ↦
  (mixedGridWord (live) G.labels G.origin geo a).prepaidMaterialCell j (live) U V Z stageᵢ (maskAt a) orderₛ
    ((pricesₛ).mask stageᵢ) ((pbook₀).2 0) ((pbook₀).2 1) ((pbook₀).2 2) tau₀)
local notation "many₀" => (fun a : Fin G.count ↦ 2 ≤ (key a).support.card)
local notation "cells₀" => (registeredPaidCells (q:=q) j β basis site phase wave G r m cost geo inverse)
local notation "seed₀" => (mixedActiveSeedRate (i.val+2) (pricesₛ).primaryCount (ForcingSeedRate.fixed countₛ) incoming₀)

variable (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
local notation "based" => (((1 ≤ i.val → (live).uses V ((live).forcing U U U 0)) ∧
  (2 ≤ i.val → (live).uses Z ((live).forcing U V U 1))) ∨ roomPaletteBound site phase wave G cover)
local notation "held" => (∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)

open scoped Classical in
/-- Charge only the true mixed source bodies occupied at the observer.
The harmonic support multiplicity never enters this mask count. -/
theorem registered_occupied_seeds (paid : cells₀) (ancestry : based) (overlap : held)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*tau₀)
    (b : «ι») (z : X) (hz : z ∈ site.obs b) :
    let W := words₀
    let active := (Finset.univ.filter many₀).filter
      fun a ↦ (site.chart b).symm z ∈ (site.chart (W a).source).symm '' (W a).body
    (seed₀).Pays site.amplitude site.δ tau₀ i.val (∑ a ∈ active,(W a).seed) := by
  intro W active
  let charge := (foldedPhysicalSeedRate j orderₛ 1 ((pricesₛ).mask stageᵢ)
    ((pbook₀).2 0) ((pbook₀).2 1) ((pbook₀).2 2) stageᵢ).positiveRate.value site.amplitude site.δ tau₀ i.val
  let priced := fun t l ↦ {geo t l with seed := charge}
  let tariff := prate₀ stageᵢ
  have cuts (x) : ((G.partition.fintsupport x).card:ℝ) ≤ (tariff.cut:ℝ)*site.amplitude^(-tariff.cutLoss) := by
    change _ ≤ (countₛ:ℝ)*site.amplitude^(-(0:ℝ))
    rw [neg_zero,Real.rpow_zero,mul_one]
    have h : ((G.partition.fintsupport x).card:ℝ) ≤ (Fintype.card «ι»:ℝ)*2^n := by exact_mod_cast (overlap x)
    simpa only [nativeGridCountRate,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_pow,NNReal.coe_ofNat] using h
  have chargePrice : charge ≤ (tariff.seed:ℝ)*site.amplitude^(-tariff.seedLoss)*site.δ^(-3*(i.val:ℝ)/2) := by
    change charge ≤ ((incoming₀).coefficient:ℝ)*site.amplitude^(-(((incoming₀).loss:ℝ)*tau₀))*site.δ^(-3*(i.val:ℝ)/2)
    rw [← neg_mul,prepaidGridBook_stage (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m depthₛ buf₀ pricesₛ countₛ stageᵢ]
    <;> exact le_rfl
  have bound := registered_folded_budget (q:=q) j β basis site phase wave G priced (buf₀ stageᵢ)
    tariff grade depthₛ cover ancestry cuts (fun a ha ↦ (paid a ha).1) (fun _ _ ↦ chargePrice) b z hz
  exact registered_seed_price (cuts:=countₛ) (smallCount:=cover.countRate)
    (pricesₛ).primaryCount incoming₀ site.positive site.small (Real.rpow_pos_of_pos site.positive _)
    many loss (Finset.sum_nonneg fun a ha ↦
      (paid a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2).1.seed_pos.le) bound

variable (normal : MaterialGridMeanData (q:=q) j β basis site phase wave r m
    (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost U V Z i.castSucc)
  (data : QuarticComponentData n «ι» G.count) (modes : Fin G.count → QuarticModeField n M)

local notation "actual" => (⟨QuarticWeight.fromComponents data.wavelength
   (finiteNormalMean Finset.univ normal.summands) modes, mixedGridLabel G.labels⟩ : Weight)
local notation "rows₀" => (registeredReturnedRows (q:=q) j β basis site phase wave G r m chosenRaw cost normal geo data modes)
local notation "band₀" => (fun y : ℝ ↦ y = blockExponent r ∨ y = blockExponent r+2*(par₀).β)

private theorem native_band_le_one {h y a spread : ℝ}
    (hh : 0 < h) (unit : h ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ spread)
    (band : y = a ∨ y = a+2*spread) : Real.sqrt (h^y) ≤ 1 := by
  have pos : 0 ≤ y := by rcases band with rfl | rfl <;> linarith
  exact (Real.sqrt_le_sqrt (Real.rpow_le_one hh.le unit pos)).trans_eq Real.sqrt_one

open scoped Classical in
/-- Transport both demodulated velocities to the actual observing chart.
Pay the mixed part by at most half the installed mode price, at every
later reading order and at either of the installed radii. -/
theorem registered_mixed_observations (paid : cells₀) (rows : rows₀)
    (ancestry : based) (overlap : held)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*tau₀)
    (half : site.amplitude^(par₀).η ≤ 1/2)
    (k : Fin 3) (earlier : i.castSucc < k) (y : ℝ) (kind : band₀ y)
    (b : «ι») (z : X) (hz : z ∈ site.obs b) :
    let N := quarticFeedbackSourceOrder m depthₛ k
    let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let out := actual
    let T := WeightCarrierTable.integer out.weight out.label ((live).phase b) ((live).wavelength b)
    let W := words₀
    let active := (Finset.univ.filter many₀).filter
      fun a ↦ (site.chart b).symm z ∈ (site.chart (W a).source).symm '' (W a).body
    let fee := fun a ↦ (chart₀:ℝ)*((W a).seed*(slot₀).value site.amplitude site.δ tau₀ 1/2)
    (∑ a ∈ active,fee a) ≤ (modes₀).value site.amplitude site.δ tau₀ (i.val+1)/2 ∧
    (∀ a, many₀ a → (site.chart b).symm z ∈ tsupport (modes a).realField ∪ tsupport (modes a).imagField →
      a ∈ active) ∧
    ∀ a ∈ active, ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
      ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators T (site.chart b) x (some a)).1) (fee a) ∧
      ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators T (site.chart b) x (some a)).2) (fee a) := by
  intro N v out T W active fee
  have paidSum := registered_occupied_seeds (q:=q) j β basis i site phase wave G r m cost inverse geo
    cover paid ancestry overlap many loss b z hz
  have hd : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  refine ⟨registered_sum_price active (fun a ↦ (W a).seed) site.amplitude site.δ tau₀
    site.positive hd (pricesₛ).primaryCount incoming₀ slot₀ (i.val+2) i.val countₛ chart₀ paidSum,?_,?_⟩
  · intro a ha hit
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,(rows a ha).1 hit⟩
  intro a activeAt
  obtain ⟨mem,hit⟩ := Finset.mem_filter.mp activeAt
  have ha := (Finset.mem_filter.mp mem).2
  obtain ⟨shape,_,inRoom,old,_⟩ := paid a ha
  obtain ⟨f,zero,limit,jets⟩ := (rows a ha).2
  have order : N ≤ grade+2 := quarticFeedback_earlier_order m depthₛ stageᵢ k earlier
  have width : (v:ℝ) ≤ 1 := native_band_le_one site.positive site.small (blockExponent_pos r).le
    (par₀).beta_pos.le kind
  have slope := (prepaidGridReturn_spec (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis
    (buf₀ stageᵢ) grade depthₛ ((pricesₛ).det stageᵢ)).2
  have lower : (N:ℝ) ≤ (slot₀).loss := by rw [slope]; exact_mod_cast order
  have one : 1 ≤ ((slot₀).loss:ℝ) := by
    rw [slope]
    exact_mod_cast (show 1 ≤ grade+2 by omega)
  have observed := registered_width_fee site.positive site.small (par₀).beta_pos.le (par₀).eta_pos.le
    half old kind slot₀ lower one zero limit
  have outer : (W a).body ⊆ (W a).outerBody :=
    mixedWordBody_subset (W a).forcing shape.compact.isClosed shape.input.2.2.1
  exact registered_later_observer site phase wave out a m depthₛ k v width (W a).source b z hz
    (W a).domain (W a).samples (W a).body shape.openDomain shape.sample shape.inChart
    (outer.trans shape.sampledBody) ((Set.image_mono outer).trans inRoom) hit _ _ observed (jets N order v)

private theorem registered_velocity_slots
    (out : Weight) (b : «ι») (z : X) (hz : z ∈ site.obs b) (N : ℕ) (v : Pos)
    (meanRate modeRate : ForcingSeedRate) (τ : ℝ) (degree : ℕ)
    (meanFee : ℝ) (meanPaid : meanRate.Pays site.amplitude site.δ τ degree meanFee)
    (meanJet : ∀ t ≤ N, (v:ℝ)^t*‖iteratedFDeriv ℝ (t+1)
      (out.weight.mean ∘ ((site.chart b).symm : X → M)) z‖ ≤ meanFee)
    (left right : Finset (Fin out.weight.count)) (disjoint : Disjoint left right)
    (f g : Fin out.weight.count → ℝ)
    (one : (∑ a ∈ left, f a) ≤ (meanRate.plus modeRate).value site.amplitude site.δ τ degree -
      meanFee - modeRate.value site.amplitude site.δ τ degree/2)
    (two : (∑ a ∈ right,g a) ≤ modeRate.value site.amplitude site.δ τ degree/2)
    (off : ∀ a, a ∉ left ∪ right →
      (site.chart b).symm z ∉ tsupport (out.weight.realField a) ∪ tsupport (out.weight.imagField a)) :
    let T := WeightCarrierTable.integer out.weight out.label ((live).phase b) ((live).wavelength b)
    let readsAt (a : Fin out.weight.count) (amount : ℝ) :=
      ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
        ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators T (site.chart b) x (some a)).1) amount ∧
        ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators T (site.chart b) x (some a)).2) amount
    (∀ a ∈ left, readsAt a (f a)) → (∀ a ∈ right, readsAt a (g a)) →
    (live).observedVelocityWindow out b N v (meanRate.plus modeRate) τ degree z := by
  classical
  intro T readsAt first second
  let active := left ∪ right
  let fee := fun a ↦ if a ∈ left then f a else g a
  have row (a) (ha : a ∈ active) : readsAt a (fee a) := by
    by_cases keep : a ∈ left
    · rw [show fee a = f a from if_pos keep]; exact first a keep
    · rw [show fee a = g a from if_neg keep]
      exact second a ((Finset.mem_union.mp ha).resolve_left keep)
  have cost : (meanRate.plus modeRate).Pays site.amplitude site.δ τ degree
      (meanFee + ∑ a ∈ active,fee a) := by
    constructor
    · refine add_nonneg meanPaid.nonneg (Finset.sum_nonneg ?_)
      intro a ha
      obtain ⟨_,_,_,reading,_⟩ := row a ha
      exact reading.budget.2.1
    · rw [show active = left ∪ right from rfl,Finset.sum_union disjoint]
      have lhs : (∑ a ∈ left,fee a) = ∑ a ∈ left,f a :=
        Finset.sum_congr rfl (fun _ ha ↦ if_pos ha)
      have rhs : (∑ a ∈ right,fee a) = ∑ a ∈ right,g a :=
        Finset.sum_congr rfl (fun _ ha ↦ if_neg fun h ↦ Finset.disjoint_left.mp disjoint h ha)
      rw [lhs,rhs]
      linarith only [one,two]
  have target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz
  have meanRow := fullIntegerVelocityOperators_mean T (site.chart b)
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) _ _) N v (site.chart b).target {z}
    (site.chart b).open_target (Set.singleton_subset_iff.2 target) Subset.rfl meanFee meanPaid.nonneg
    (fun t ht w hw ↦ by rcases Set.mem_singleton_iff.mp hw with rfl; exact meanJet t ht)
  obtain ⟨O,opened,hit,inside,readings⟩ := exists_singleton_fullVelocityJetTable T
    (site.chart b) z target N v (site.chart b).target (site.chart b).open_target target
    active fee meanFee off meanRow row
  refine ⟨O,_,opened,hit,inside,readings,?_⟩
  have sum : (∑ a, if a ∈ active then fee a else 0) = ∑ a ∈ active,fee a := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  have paid : (meanRate.plus modeRate).Pays (live).amplitude (live).δ τ degree
      (meanFee + ∑ a ∈ active,fee a) := cost
  simpa only [Fintype.sum_option,Option.elim',sum,add_comm] using paid

private theorem registered_same_slot {N : ℕ} (freq alt : Fin N → ℝ)
    (Q : QuarticMeanField n M) (p w : Fin N → QuarticModeField n M)
    (keyAt : Fin N → κ →₀ ℤ) (φ : κ → X → ℝ) (speed : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (a : Fin N) (same : w a = p a) :
    let old := WeightCarrierTable.integer (QuarticWeight.fromComponents freq Q p) keyAt φ speed
    let new := WeightCarrierTable.integer (QuarticWeight.fromComponents alt Q w) keyAt φ speed
    ∀ x, fullIntegerVelocityOperators new e x (some a) =
      fullIntegerVelocityOperators old e x (some a) := by
  intro old new x
  simp only [fullIntegerVelocityOperators,weightPhaseSlot,weightRealSlot,weightImagSlot,
    new,old,WeightCarrierTable.integer,QuarticWeight.fromComponents,same]

variable (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)

local notation "selected₀" => (registeredSplitOutputAt (q:=q) j β basis site phase wave G r m chosenRaw cost normal harm p data modes)

private theorem registered_harmonic_margin {h δ β η : ℝ} {count k : ℕ}
    (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (half : h^η ≤ 1/2) (A B : ForcingSeedRate) (high : 1 ≤ (B.loss:ℝ))
    (free : count = 0 ∨ A.loss = 0) :
    let τ := β+η
    let full := (A.plus B).value h δ τ k
    full/2 ≤ full - (if count = 0 then 0 else A.value h δ τ k) - B.value h δ τ k/2 := by
  intro τ full
  let L := ((A.plus B).loss:ℝ)
  let factor := h^(-L*τ)*δ^(-3*(k:ℝ)/2)
  have amount : full = ((A.coefficient:ℝ)+(B.coefficient:ℝ))*factor := by
    simp only [full,ForcingSeedRate.value,ForcingSeedRate.plus,NNReal.coe_add,L,factor,mul_assoc]
  have room : (B.loss:ℝ) ≤ L := by
    exact_mod_cast (show B.loss ≤ (A.plus B).loss from le_max_right _ _)
  have hτ : 0 ≤ τ := add_nonneg hβ hη
  have power : h^(-(B.loss:ℝ)*τ) ≤ h^(-L*τ) :=
    Real.rpow_le_rpow_of_exponent_ge hh small (mul_le_mul_of_nonneg_right (neg_le_neg room) hτ)
  have right : B.value h δ τ k ≤ (B.coefficient:ℝ)*factor := by
    dsimp only [ForcingSeedRate.value,factor]
    rw [← mul_assoc (B.coefficient:ℝ) (h^(-L*τ))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left power B.coefficient.2)
      (Real.rpow_nonneg hδ.le _)
  have left : (if count = 0 then 0 else A.value h δ τ k) ≤ (A.coefficient:ℝ)*factor/2 := by
    by_cases empty : count = 0
    · rw [if_pos empty]
      dsimp only [factor]
      positivity
    have loss := free.resolve_left empty
    have enough : η ≤ L*τ :=
      (le_add_of_nonneg_left hβ).trans (le_mul_of_one_le_left hτ (high.trans room))
    have gain := (Real.rpow_le_rpow_of_exponent_ge hh small enough).trans half
    have unit : 1 ≤ h^(-L*τ)*(1/2) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left gain (Real.rpow_nonneg hh.le (-L*τ)))
      rw [← Real.rpow_add hh,neg_mul,neg_add_cancel,Real.rpow_zero]
    have bound := mul_le_mul_of_nonneg_left unit
      (mul_nonneg A.coefficient.2 (Real.rpow_nonneg hδ.le (-3*(k:ℝ)/2)))
    rw [if_neg empty]
    simp only [ForcingSeedRate.value,loss,NNReal.coe_zero,neg_zero,zero_mul,Real.rpow_zero,mul_one]
    dsimp only [factor]
    rw [mul_one] at bound
    have reorder (a b c : ℝ) : a*b*(c*(1/2)) = a*(c*b)/2 := by
      rw [← mul_assoc (a*b) c (1/2:ℝ), mul_one_div, mul_assoc a b c, mul_comm b c]
    exact bound.trans_eq (reorder _ _ _)
  have total : full = (A.coefficient:ℝ)*factor + (B.coefficient:ℝ)*factor :=
    amount.trans (add_mul _ _ _)
  linarith only [left,right,total]

local notation "total₀" => (((pricesₛ).mean i).plus modes₀)

/-- Balance after reserving the actual mean and the discounted mixed
slots. A nonexistent mean needs no fee. -/
def registeredHarmonicBalance : ℝ :=
  (total₀).value site.amplitude site.δ tau₀ (i.val+1) -
    (if normal.count = 0 then 0 else ((pricesₛ).mean i).value site.amplitude site.δ tau₀ (i.val+1)) -
    (modes₀).value site.amplitude site.δ tau₀ (i.val+1)/2

local notation "balance₀" => (registeredHarmonicBalance (q:=q) j β basis i site phase wave r m cost inverse normal)

/-- The lower bound uses the genuine mean coefficient. The mixed
slot's coefficient need not be positive. Its paid loss still
participates in the maximum used by the returned book. -/
theorem registered_harmonic_reserve
    (half : site.amplitude^(par₀).η ≤ 1/2)
    (free : normal.count = 0 ∨ (cost.mean i).loss = 0) :
    let rate := (pbook₀).2 i.succ
    (cost.mean i).coefficient ≤ rate.coefficient ∧ ((grade+2:ℕ):ℝ≥0) ≤ rate.loss ∧
    rate.value site.amplitude site.δ tau₀ (i.val+1)/2 ≤ balance₀ := by
  intro rate
  have paid := prepaidGridBook_returned (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m depthₛ buf₀ pricesₛ countₛ i
  have slope : ((grade+2:ℕ):ℝ≥0) = (slot₀).loss :=
    (prepaidGridReturn_spec (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis
      (buf₀ stageᵢ) grade depthₛ ((pricesₛ).det stageᵢ)).2.symm
  have high : (slot₀).loss ≤ (modes₀).loss := by
    refine le_trans ?_ (le_add_of_nonneg_left (by exact bot_le))
    refine le_trans ?_ (le_add_of_nonneg_left (by exact bot_le))
    exact le_add_of_nonneg_left (by exact bot_le)
  have one : (1:ℝ) ≤ (modes₀).loss := by
    have one' : (1:ℝ≥0) ≤ ((grade+2:ℕ):ℝ≥0) := by exact_mod_cast (show 1 ≤ grade+2 by omega)
    exact_mod_cast (one'.trans_eq slope).trans high
  change (cost.mean i).coefficient ≤ ((pbook₀).2 i.succ).coefficient ∧
    ((grade+2:ℕ):ℝ≥0) ≤ ((pbook₀).2 i.succ).loss ∧
    ((pbook₀).2 i.succ).value site.amplitude site.δ tau₀ (i.val+1)/2 ≤ balance₀
  rw [paid]
  refine ⟨le_add_of_nonneg_right (show 0 ≤ (modes₀).coefficient from bot_le),
    (slope.le.trans high).trans (le_max_right _ _),?_⟩
  exact registered_harmonic_margin (k:=i.val+1) (count:=normal.count) site.positive site.small
    (Real.rpow_pos_of_pos site.positive _) (par₀).beta_pos.le (par₀).eta_pos.le
    half ((pricesₛ).mean i) modes₀ one free

/-- The remaining input for the pure indices is local at the observer.
The fee sum uses the actual active harmonic list. Nothing bounds its
multiplicity by the number of masks through this point. -/
def registeredHarmonicObservation (k : Fin 3) (y : ℝ) (b : «ι») (z : X) : Prop :=
  let N := quarticFeedbackSourceOrder m depthₛ k
  let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
  let Q := finiteNormalMean Finset.univ normal.summands
  let T := WeightCarrierTable.integer (QuarticWeight.fromComponents harm.wavelength Q p)
    (mixedGridLabel G.labels) ((live).phase b) ((live).wavelength b)
  ∃ left : Finset (Fin G.count), ∃ f : Fin G.count → ℝ,
    (∀ a ∈ left, (key a).support.card ≤ 1) ∧
    (∀ a, (key a).support.card ≤ 1 →
      (site.chart b).symm z ∈ tsupport (p a).realField ∪ tsupport (p a).imagField → a ∈ left) ∧
    (∑ a ∈ left,f a) ≤ balance₀ ∧
    ∀ a ∈ left, ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
      ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators T (site.chart b) x (some a)).1) (f a) ∧
      ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators T (site.chart b) x (some a)).2) (f a)

/-- Read the actual registered output at any subsequent grade. The
mixed indices and the real mean are paid here. Only the original
harmonic positions are read from their separate estimates. -/
theorem registered_return_window (selected : selected₀)
    (stored : (∀ a, (key a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (κ →₀ ℤ) → MixedIntegerWord κ «ι» S F n q,
        registeredReturnedRows (q:=q) j β basis site phase wave G r m chosenRaw cost normal geometry data modes ∧
        registeredPaidCells (q:=q) j β basis site phase wave G r m cost geometry inverse)
    (ancestry : based) (overlap : held)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*tau₀)
    (half : site.amplitude^(par₀).η ≤ 1/2)
    (k : Fin 3) (earlier : stageᵢ < k) (y : ℝ) (kind : band₀ y)
    (b : «ι») (z : X) (hz : z ∈ site.obs b)
    (harmonic : registeredHarmonicObservation (q:=q) j β basis i site phase wave G
      r m cost inverse normal harm p k y b z) :
    let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    (live).observedVelocityWindow actual b (quarticFeedbackSourceOrder m depthₛ k) v
      ((pbook₀).2 i.succ) tau₀ (i.val+1) z := by
  classical
  intro v
  let N := quarticFeedbackSourceOrder m depthₛ k
  let out := actual
  let T := WeightCarrierTable.integer out.weight out.label ((live).phase b) ((live).wavelength b)
  let readsAt (a : Fin G.count) (f : ℝ) :=
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
      ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators T (site.chart b) x (some a)).1) f ∧
      ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators T (site.chart b) x (some a)).2) f
  have old (a : Fin G.count) (ha : (key a).support.card ≤ 1) : modes a = p a :=
    (selected.2.2.2.2.1 a ha).1
  have other : ∃ right : Finset (Fin G.count), ∃ g : Fin G.count → ℝ,
      (∀ a ∈ right, many₀ a) ∧
      (∀ a, many₀ a → (site.chart b).symm z ∈ tsupport (modes a).realField ∪ tsupport (modes a).imagField →
        a ∈ right) ∧
      (∑ a ∈ right,g a) ≤ (modes₀).value site.amplitude site.δ tau₀ (i.val+1)/2 ∧
      ∀ a ∈ right, readsAt a (g a) := by
    rcases stored with pure | ⟨geometry,rows,paid⟩
    · refine ⟨∅,fun _ ↦ 0,fun _ empty ↦ (Finset.notMem_empty _ empty).elim,?_,?_,
        fun _ empty ↦ (Finset.notMem_empty _ empty).elim⟩
      · intro a ha
        exact (Nat.not_le.mpr (Nat.lt_succ_of_le (pure a)) ha).elim
      · rw [Finset.sum_empty]
        exact div_nonneg ((modes₀).value_nonneg site.positive.le (Real.rpow_nonneg site.positive.le _) _ _) (by norm_num)
    · obtain ⟨total,occupies,all⟩ :=
        registered_mixed_observations (q:=q) j β basis i site phase wave G r m cost inverse geometry
          cover normal data modes paid rows ancestry overlap many loss half k earlier y kind b z hz
      refine ⟨_,_,?_,occupies,total,all⟩
      exact fun _ ha ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  obtain ⟨right,g,isMixed,usesMixed,second,readMixed⟩ := other
  obtain ⟨left,f,isPure,usesPure,first,readPure⟩ := harmonic
  have disjoint : Disjoint left right := by
    refine Finset.disjoint_left.mpr ?_
    intro a hl hr
    exact Nat.not_le.mpr (Nat.lt_succ_of_le (isPure a hl)) (isMixed a hr)
  have firstAt (a) (ha : a ∈ left) : readsAt a (f a) := by
    obtain ⟨O,opened,hit,firstJet,secondJet⟩ := readPure a ha
    let prior := WeightCarrierTable.integer
      (QuarticWeight.fromComponents harm.wavelength (finiteNormalMean Finset.univ normal.summands) p)
      (mixedGridLabel G.labels) ((live).phase b) ((live).wavelength b)
    have same (x : X) : fullIntegerVelocityOperators T (site.chart b) x (some a) =
        fullIntegerVelocityOperators prior (site.chart b) x (some a) :=
      registered_same_slot harm.wavelength data.wavelength
        (finiteNormalMean Finset.univ normal.summands) p modes (mixedGridLabel G.labels)
        ((live).phase b) ((live).wavelength b) (site.chart b) a (old a (isPure a ha)) x
    refine ⟨O,opened,hit,?_⟩
    simp only [same]
    exact ⟨firstJet,secondJet⟩
  obtain ⟨fee,bill,jet⟩ := normal.jets i rfl b z hz
  have smaller : (v:ℝ) ≤ Real.sqrt (site.amplitude^blockExponent r) := by
    apply Real.sqrt_le_sqrt
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    rcases kind with eq | eq
    · exact eq.ge
    · rw [eq]; linarith only [(par₀).beta_pos]
  have meanRow (t : ℕ) (ht : t ≤ N) :
      (v:ℝ)^t*‖iteratedFDeriv ℝ (t+1) (out.weight.mean ∘ ((site.chart b).symm : X → M)) z‖ ≤ ∑ u,fee u :=
    finiteNormalMean_observed_jet (live) normal.summands b z hz t _ _ (Real.sqrt_nonneg _) smaller fee
      (fun u ↦ jet u t (ht.trans (quarticFeedback_earlier_order m depthₛ stageᵢ k earlier)))
  have used : (∑ u,fee u) ≤
      (if normal.count = 0 then 0 else ((pricesₛ).mean i).value site.amplitude site.δ tau₀ (i.val+1)) := by
    split
    · rename_i empty
      have none : (Finset.univ : Finset (Fin normal.count)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u _
        have bound := u.isLt
        omega
      rw [none, Finset.sum_empty]
    · exact bill.bound
  have available : (∑ a ∈ left,f a) ≤
      (total₀).value site.amplitude site.δ tau₀ (i.val+1) - (∑ u,fee u) -
        (modes₀).value site.amplitude site.δ tau₀ (i.val+1)/2 :=
    first.trans (sub_le_sub (sub_le_sub le_rfl used) le_rfl)
  rw [prepaidGridBook_returned (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m depthₛ buf₀ pricesₛ countₛ i]
  refine registered_velocity_slots site phase wave out b z hz N v ((pricesₛ).mean i)
    modes₀ tau₀ (i.val+1)
    (∑ u,fee u) bill meanRow left right disjoint f g available second ?_ firstAt readMixed
  intro a outside hit
  apply outside
  change (site.chart b).symm z ∈ tsupport (modes a).realField ∪ tsupport (modes a).imagField at hit
  by_cases ha : (key a).support.card ≤ 1
  · rw [old a ha] at hit
    exact Finset.mem_union_left _ (usesPure a ha hit)
  exact Finset.mem_union_right _ (usesMixed a (show 2 ≤ (key a).support.card by omega) hit)

#print axioms registered_occupied_seeds
#print axioms registered_mixed_observations
#print axioms registeredHarmonicBalance
#print axioms registered_harmonic_reserve
#print axioms registeredHarmonicObservation
#print axioms registered_return_window

end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
