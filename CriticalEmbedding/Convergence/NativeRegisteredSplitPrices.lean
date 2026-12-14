import CriticalEmbedding.Convergence.PhysicalSpatialReturnPurchase

/-!
# Separate prices for the mean and the two mode sums

On the registered spectrum, the pure and mixed supports partition the
actual indices. Each pays one copy of the reference bound. The full
price of the chosen mean is retained for every order and observation.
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

private theorem registered_two_bills {T : Type*} [Fintype T] (f : T → ℝ) (p : T → Prop)
    [DecidablePred p] {a t r K : ℝ} (mean : t*a ≤ K*r)
    (single : t*(∑ j with p j, f j) ≤ r) (mixed : t*(∑ j with ¬ p j, f j) ≤ r) :
    t*(a+∑ j, f j) ≤ (K+2)*r := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p f,mul_add,mul_add]
  linarith only [mean,single,mixed]

variable {κ «ι» J S F Cut M : Type*} {n q : ℕ} [DecidableEq κ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype «ι»] [T2Space M] [Fintype Cut]

variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)
  {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3} (site : MixedPhysicalSite κ «ι» n M)
  (phase : κ → M → ℝ) (wave : κ → ℝ)

local notation "live" => site.withMaterialPhases phase wave
variable (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
local notation "X" => E n
local notation "cell" => mixedGridCell G.labels
local notation "key" => mixedGridLabel G.labels

section Solve
variable [DecidableEq «ι»] [CompactSpace M] (r m : ℕ)
  (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
  (mean : MaterialGridMeanData (q:=q) j β basis site phase wave r m raw cost U V Z i)

local notation "grade" => quarticFeedbackBase m (nativeGridFeedbackDepth n r) i

/-- The mean is the original finite sum from the grid. Its two prices may be
arbitrarily large. Only the disjoint mode sums use unit prices. -/
theorem solve_at_registered_prices
    (data : QuarticComponentData n «ι» G.count) (modes : Fin G.count → QuarticModeField n M)
    (read : ∀ a, G.reads data a) (value : data.meanValue = mean.value)
    (error : data.meanError = mean.error)
    (ready : ∀ a, data.ModeReady site.chart site.obs site.reference site.σ site.δ grade a (modes a))
    (one : quarticModeBill live i.succ grade data (fun a ↦ (key a).support.card ≤ 1))
    (many : quarticModeBill live i.succ grade data (fun a ↦ 2 ≤ (key a).support.card)) :
    let P := finiteNormalMean Finset.univ mean.summands
    QuarticComponentSolve (live).chart (live).obs i.succ
      (mixedLowerForcing (live).demand U.weight V.weight Z.weight i)
      (live).reference m (Real.sqrt (live).amplitude) (live).σ (live).amplitude (live).δ
      ((cost.meanMovement i:ℝ)+2) ((cost.meanError i:ℝ)+2)
      {QuarticWeight.fromComponents data.wavelength P modes} := by
  intro P
  have full := physical_mean (q:=q) site phase wave G j β basis r m raw cost mean data read value error
  have width : 0 ≤ (live).δ := Real.rpow_nonneg site.positive.le _
  have eq : (Finset.univ.filter fun a ↦ ¬ (key a).support.card ≤ 1) =
      (Finset.univ.filter fun a ↦ 2 ≤ (key a).support.card) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  refine quarticComponentSolve_retain_field (N:=grade) (K:=(cost.meanMovement i:ℝ)+2)
    (fee:=(cost.meanError i:ℝ)+2) (W:=QuarticWeight.fromComponents data.wavelength P modes) ?_
    (quarticFeedbackBase_ge m (nativeGridFeedbackDepth n r) i)
    site.positive.le width le_rfl le_rfl rfl
  refine ⟨G.count,data,{P},fun _ a ↦ {modes a},?_,?_,?_,⟨P,rfl,full⟩,?_⟩
  · rintro W ⟨P',hp,V',hv,hW⟩
    have ep : P' = P := hp
    have ev : V' = modes := funext fun a ↦ hv a
    subst P' V'
    exact hW
  · intro b z hz
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine registered_two_bills (data.packetValue b z) (fun a ↦ (key a).support.card ≤ 1)
      ?_ (one b z hz).1 ?_
    · rw [value]
      exact mean.paidPosition b z hz
    · rw [eq]
      exact (many b z hz).1
  · intro b z hz k hk
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine registered_two_bills (data.packetError b z k) (fun a ↦ (key a).support.card ≤ 1)
      ?_ ((one b z hz).2 k hk) ?_
    · rw [error]
      exact mean.paidError b z hz k hk
    · rw [eq]
      exact (many b z hz).2 k hk
  · intro _ _ _ a
    exact ⟨modes a,rfl,ready a⟩

end Solve

private theorem registered_filtered_bill {N : ℕ} {L : MixedPhysicalSite κ «ι» n M}
    {k : Fin 4} {g : ℕ} {A B : QuarticComponentData n «ι» N}
    {p : Fin N → Prop} [DecidablePred p] (bill : quarticModeBill L k g A p)
    (values : ∀ b z a, p a → B.packetValue b z a = A.packetValue b z a)
    (errors : ∀ b z d a, p a → B.packetError b z d a = A.packetError b z d a) :
    quarticModeBill L k g B p := by
  intro b z hz
  constructor
  · refine le_trans (le_of_eq (congrArg (fun s : ℝ ↦ (Real.sqrt L.amplitude)^(k.val+1)*s) ?_)) (bill b z hz).1
    exact Finset.sum_congr rfl fun a ha ↦ values b z a (Finset.mem_filter.mp ha).2
  · intro d hd
    refine le_trans (le_of_eq (congrArg (fun s : ℝ ↦ (Real.sqrt L.amplitude)^(k.val+1)*s) ?_)) ((bill b z hz).2 d hd)
    exact Finset.sum_congr rfl fun a ha ↦ errors b z d a (Finset.mem_filter.mp ha).2

variable [DecidableEq «ι»] [CompactSpace M] (r m : ℕ) (raw : Fin 3 → MixedInverseRates)
  (cost : NativeGridSeedCosts)
  (mean : MaterialGridMeanData (q:=q) j β basis site phase wave r m raw cost U V Z i)
  (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)

local notation "grade" => quarticFeedbackBase m (nativeGridFeedbackDepth n r) i
local notation "smallAt" => (fun a : Fin G.count ↦ (key a).support.card ≤ 1)
local notation "largeAt" => (fun a : Fin G.count ↦ 2 ≤ (key a).support.card)

variable (single : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 → G.reads harm a ∧
    harm.ModeReady site.chart site.obs site.reference site.σ site.δ
      (quarticFeedbackBase m (nativeGridFeedbackDepth n r) i) a (p a))
  (one : quarticModeBill (site.withMaterialPhases phase wave) i.succ
    (quarticFeedbackBase m (nativeGridFeedbackDepth n r) i) harm
    (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))

/-- Output at its actual order with the original labels and both
quadratures. The filtering is applied only to the price sums. -/
def registeredSplitOutput : Prop :=
  ∃ (data : QuarticComponentData n «ι» G.count) (modes : Fin G.count → QuarticModeField n M),
    let P := finiteNormalMean Finset.univ mean.summands
    let out : MixedPhysicalWeight κ n M :=
      ⟨QuarticWeight.fromComponents data.wavelength P modes,mixedGridLabel G.labels⟩
    data.meanValue = mean.value ∧ data.meanError = mean.error ∧
    (∀ a, G.reads data a) ∧
    (∀ a, data.ModeReady site.chart site.obs site.reference site.σ site.δ grade a (modes a)) ∧
    (∀ a, (key a).support.card ≤ 1 → modes a = p a ∧ data.wavelength a = harm.wavelength a) ∧
    out.hasLetterOrder (i.val+2) ∧
    (∀ windows : Cut → Set M, (∀ t, tsupport (G.partition t) ⊆ windows t) →
      (∀ a, (key a).support.card ≤ 1 →
        tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ windows (cell a)) →
      out.carriedByRooms windows G.palette) ∧
    ((∀ a, (key a).support.card ≤ 1 →
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ closure (localSourceSet site phase wave G a)) →
      (live).uses out ((live).forcing U V Z i)) ∧
    ((∀ a, (key a).support.card ≤ 1 → ∀ b z, z ∈ site.obs b →
      NativePacketBound (site.chart b) z (grade+2) site.δ (p a).imagField (harm.packetValue b z a)) →
      Nonempty (out.Native site.chart site.obs (grade+2) site.δ)) ∧
    QuarticComponentSolve (live).chart (live).obs i.succ
      (mixedLowerForcing (live).demand U.weight V.weight Z.weight i)
      site.reference m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ
      ((cost.meanMovement i:ℝ)+2) ((cost.meanError i:ℝ)+2) {out.weight}

local notation "resultAt" => registeredSplitOutput (q:=q) j β basis site phase wave G r m raw cost mean harm p

include single one in
private theorem registered_merge_modes (mixed : QuarticComponentData n «ι» G.count)
    (entries : ∀ a, 2 ≤ (key a).support.card → G.reads mixed a ∧ ∃ P : QuarticModeField n M,
      mixed.ModeReady site.chart site.obs site.reference site.σ site.δ grade a P ∧
      (∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (grade+2) site.δ P.imagField (mixed.packetValue b z a)) ∧
      tsupport P.realField ⊆ tsupport (G.partition (cell a)) ∧
      tsupport P.imagField ⊆ tsupport (G.partition (cell a)) ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆ closure (localSourceSet site phase wave G a))
    (bill : quarticModeBill live i.succ grade mixed largeAt) :
    resultAt := by
  classical
  let keep := largeAt
  let data : QuarticComponentData n «ι» G.count := {
    wavelength := fun a ↦ if keep a then mixed.wavelength a else harm.wavelength a
    carrier := fun b a ↦ if keep a then mixed.carrier b a else harm.carrier b a
    principal := fun b a ↦ if keep a then mixed.principal b a else harm.principal b a
    meanValue := mean.value
    meanError := mean.error
    packetValue := fun b z a ↦ if keep a then mixed.packetValue b z a else harm.packetValue b z a
    packetError := fun b z k a ↦ if keep a then mixed.packetError b z k a else harm.packetError b z k a }
  let modes := fun a : Fin G.count ↦ if h : keep a then (entries a h).2.choose else p a
  have small {a : Fin G.count} (h : ¬keep a) : (key a).support.card ≤ 1 := by
    change ¬ 2 ≤ (key a).support.card at h
    omega
  have large {a : Fin G.count} (h : (key a).support.card ≤ 1) : ¬keep a :=
    Nat.not_le.mpr (Nat.lt_succ_of_le h)
  have read (a : Fin G.count) : G.reads data a := by
    by_cases h : keep a
    · simpa only [reads,data,if_pos h] using (show G.reads mixed a from (entries a h).1)
    · simpa only [reads,data,if_neg h] using (single a (small h)).1
  have ready (a : Fin G.count) :
      data.ModeReady site.chart site.obs site.reference site.σ site.δ grade a (modes a) := by
    by_cases h : keep a
    · have bought : mixed.ModeReady site.chart site.obs site.reference site.σ site.δ grade a
          (entries a h).2.choose := (entries a h).2.choose_spec.1
      simpa only [QuarticComponentData.ModeReady,data,modes,if_pos h,dif_pos h] using bought
    · simpa only [QuarticComponentData.ModeReady,data,modes,if_neg h,dif_neg h] using (single a (small h)).2
  have p₁ : quarticModeBill (live) i.succ grade data smallAt :=
    registered_filtered_bill one (fun _ _ _ h ↦ if_neg (large h)) (fun _ _ _ _ h ↦ if_neg (large h))
  have p₂ : quarticModeBill (live) i.succ grade data largeAt :=
    registered_filtered_bill bill (fun _ _ _ h ↦ if_pos h) (fun _ _ _ _ h ↦ if_pos h)
  let P := finiteNormalMean Finset.univ mean.summands
  refine ⟨data,modes,rfl,rfl,read,ready,?_,G.hasLetterOrder data.wavelength P modes,?_,?_,?_,?_⟩
  · intro a ha
    exact ⟨dif_neg (large ha),if_neg (large ha)⟩
  · intro windows sub hp
    refine G.output_carried data.wavelength P modes windows G.palette (fun _ _ hit ↦ hit) ?_
    intro a
    by_cases h : keep a
    · rw [show modes a = (entries a h).2.choose from dif_pos h]
      obtain ⟨_,_,re,im,_⟩ := (entries a h).2.choose_spec
      exact (union_subset re im).trans (sub _)
    · rw [show modes a = p a from dif_neg h]
      exact hp a (small h)
  · intro hp
    refine uses_of_local_source site phase wave G data.wavelength P modes ?_
    intro a
    by_cases h : keep a
    · rw [show modes a = (entries a h).2.choose from dif_pos h]
      exact (entries a h).2.choose_spec.2.2.2.2
    · rw [show modes a = p a from dif_neg h]
      exact hp a (small h)
  · intro hp
    have full := physical_mean (q:=q) site phase wave G j β basis r m raw cost mean data read rfl rfl
    refine ⟨MixedPhysicalWeight.nativeOfComponents data P modes (mixedGridLabel G.labels)
      (fun b z hz ↦ (full b z hz).1) ?_⟩
    intro b z hz a
    refine ⟨(ready a b z hz).1,?_⟩
    by_cases h : keep a
    · rw [show modes a = (entries a h).2.choose from dif_pos h]
      simp only [data,if_pos h]
      exact (entries a h).2.choose_spec.2.1 b z hz
    · rw [show modes a = p a from dif_neg h]
      simp only [data,if_neg h]
      exact hp a (small h) b z hz
  · exact solve_at_registered_prices (q:=q) j β basis site phase wave G r m raw cost
      mean data modes read rfl rfl ready p₁ p₂

include single one in
/-- An entirely single-letter spectrum, including the empty spectrum,
needs no mixed inverse or material geometry. -/
theorem registered_pure_output (pure : ∀ a, (key a).support.card ≤ 1) : resultAt := by
  refine registered_merge_modes (q:=q) j β basis site phase wave G r m raw cost mean harm p
    single one harm ?_ ?_
  · intro a h
    exact (Nat.not_le.mpr (Nat.lt_succ_of_le (pure a)) h).elim
  · have empty : Finset.univ.filter (fun a : Fin G.count ↦ 2 ≤ (key a).support.card) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact Nat.not_le.mpr (Nat.lt_succ_of_le (pure a)) (Finset.mem_filter.mp ha).2
    intro b z hz
    simp only [empty, Finset.sum_empty, mul_zero]
    exact ⟨mul_nonneg (Real.rpow_nonneg site.positive.le _)
      (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _),
      fun _ _ ↦ Real.rpow_nonneg site.positive.le _⟩

/- Only the mode purchase uses this auxiliary pair. The banked inequalities
are monotone in both summands and the mode inverse reads neither of them.
The fields passed as value and error remain the measured means. -/
private def modeOnly (c : MixedStageRates) : MixedStageRates :=
  { c with meanMovement := min c.meanMovement 3, meanError := min c.meanError 3 }

private theorem modeOnly_fits (R : MixedInverseRates) (c : MixedStageRates)
    (g depth : ℕ) (L : MixedPhysicalSite κ «ι» n M) (k : Fin 3) (rate loss : ℝ)
    (paid : mixedModeFitsFour (q:=q) j β basis L R c g depth k rate loss) :
    mixedReturnFitsFour (q:=q) j β basis L R (modeOnly c) g depth k rate loss := by
  have mv : ((modeOnly c).meanMovement:ℝ) ≤ (c.meanMovement:ℝ) :=
    (show (modeOnly c).meanMovement ≤ c.meanMovement from min_le_left _ _)
  have er : ((modeOnly c).meanError:ℝ) ≤ (c.meanError:ℝ) :=
    (show (modeOnly c).meanError ≤ c.meanError from min_le_left _ _)
  have mv3 : ((modeOnly c).meanMovement:ℝ) ≤ 3 := by
    exact_mod_cast (show (modeOnly c).meanMovement ≤ (3:ℝ≥0) from min_le_right _ _)
  have er3 : ((modeOnly c).meanError:ℝ) ≤ 3 := by
    exact_mod_cast (show (modeOnly c).meanError ≤ (3:ℝ≥0) from min_le_right _ _)
  let bill := fun d ↦ mixedChainPrices (q:=q) j β basis L R d g depth (k.val+2) rate
  have left : (bill (modeOnly c)).1 ≤ (bill c).1 := by
    dsimp only [bill,mixedChainPrices]
    exact add_le_add mv le_rfl
  have right : (bill (modeOnly c)).2 ≤ (bill c).2 := by
    dsimp only [bill,mixedChainPrices]
    exact add_le_add er le_rfl
  have nn := Real.rpow_nonneg L.positive.le (3/160:ℝ)
  exact ⟨paid.1,mv3,er3,(mul_le_mul_of_nonneg_right left nn).trans paid.2.1,
    (mul_le_mul_of_nonneg_right right nn).trans paid.2.2⟩

variable [DecidableEq Cut]
  (geometry : Cut → (κ →₀ ℤ) → MixedIntegerWord κ «ι» S F n q)
  (R : MixedInverseRates) (c : MixedStageRates) (depth : ℕ)

local notation "baseWord" => mixedGridWord live G.labels G.origin geometry
local notation "maskAt" => (fun (a : Fin G.count) (y : X) ↦ G.partition (cell a) (((live).chart (G.origin (cell a))).symm y))
local notation "fees" => mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R grade depth

include single one in
/-- Buy the mixed entries at the installed mode rate. Carry over the
original single-letter fields, and use this full spectrum to compute
the mean estimate and the solve at the two announced prices. -/
theorem registered_mixed_output
    (cover : MixedPrimaryCover (live) U)
    (priorB : 1 ≤ i.val → (live).uses V ((live).forcing U U U 0))
    (priorC : 2 ≤ i.val → (live).uses Z ((live).forcing U V U 1))
    (price : mixedModeFitsFour (q:=q) j β basis (live) R c grade depth i cover.countRate cover.loss)
    (depthGain : 3 ≤ c.gap*((depth+1:ℕ):ℝ))
    (smallGain : (fees).1*((c.determinant:ℝ)*site.amplitude^c.gap) ≤ 1)
    (cuts : ∀ x, ((G.partition.fintsupport x).card:ℝ) ≤ (c.cut:ℝ)*site.amplitude^(-c.cutLoss)) :
    let keep := fun a : Fin G.count ↦ 2 ≤ (mixedGridLabel G.labels a).support.card
    (∀ a, keep a → R.words j β basis (baseWord a).blank ((live).chart (baseWord a).source)
      (live).G (live).slope site.amplitude (grade+3+depth)) →
    (∀ a, keep a → MixedWordNativeSource j (baseWord a) (live) U V Z i (grade+3+depth) (maskAt a)) →
    (∀ a, keep a → G.body (cell a) ⊆ (baseWord a).domain) →
    (∀ a, keep a → ((live).chart (baseWord a).source).symm '' (baseWord a).outerBody ⊆
      (live).window (baseWord a).source) →
    (∀ a, keep a → let w := site.amplitude^(baseWord a).exponent
      site.δ ≤ w ∧ w ≤ 1 ∧ 0 < (baseWord a).determinant ∧
      site.δ^(1/2:ℝ) ≤ c.determinant*(baseWord a).determinant ∧
      w/(Real.sqrt w*(baseWord a).determinant) ≤ c.determinant*site.amplitude^c.gap) →
    (∀ a, keep a → (baseWord a).seed ≤ (c.seed:ℝ)*site.amplitude^(-c.seedLoss)*site.δ^(-3*(i.val:ℝ)/2)) →
    resultAt := by
  intro keep shape slow inside inWindow band seed
  have full := modeOnly_fits (q:=q) j β basis R c grade depth (live) i
    cover.countRate cover.loss price
  obtain ⟨entries,bill⟩ :=
    purchase_mixed_entries (q:=q) j β basis site phase wave G geometry R (modeOnly c)
      grade depth cover priorB priorC mean.value mean.error full depthGain smallGain cuts
      shape slow inside inWindow band seed
  let W := fun a ↦ (baseWord a).withFoldedSource j (live) U V Z i (maskAt a)
  let mixed := mixedComponentData W j (live).chart depth grade site.slope site.amplitude
    (fees).1 (fees).2 (site.transition grade) site.δ mean.value mean.error
  exact registered_merge_modes (q:=q) j β basis site phase wave G r m raw cost mean harm p
    single one mixed entries bill

#print axioms solve_at_registered_prices
#print axioms registeredSplitOutput
#print axioms registered_pure_output
#print axioms registered_mixed_output

end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
