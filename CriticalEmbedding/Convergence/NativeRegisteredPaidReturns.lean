import CriticalEmbedding.Convergence.NativeRegisteredSplitPrices
import CriticalEmbedding.Convergence.NativeRegisteredFoldedRows

/-!
# The registered successor at its purchased prices

Construct the folded source on each selected mixed cell from the
actual point tables. Keep its two velocity estimates on the returned
weight itself. The same weight carries the original finite normal
mean, the harmonic corrections and both unit bills.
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

private theorem transport_registered_sum {N : ℕ} {L : MixedPhysicalSite κ «ι» n M}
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
def registeredSplitOutputAt
    (data : QuarticComponentData n «ι» G.count) (modes : Fin G.count → QuarticModeField n M) : Prop :=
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

local notation "fixedAt" => registeredSplitOutputAt (q:=q) j β basis site phase wave G r m raw cost mean harm p

include single one in
/-- Carry a further property of the selected mode through the merge.
It is verified for the actual fields in the successor, on the
original index. No choice is made after the sum is estimated. -/
theorem registered_merge_with_rows (row : Fin G.count → QuarticModeField n M → Prop)
    (mixed : QuarticComponentData n «ι» G.count)
    (entries : ∀ a, 2 ≤ (key a).support.card → G.reads mixed a ∧ ∃ P : QuarticModeField n M,
      mixed.ModeReady site.chart site.obs site.reference site.σ site.δ grade a P ∧
      (∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (grade+2) site.δ P.imagField (mixed.packetValue b z a)) ∧
      tsupport P.realField ⊆ tsupport (G.partition (cell a)) ∧
      tsupport P.imagField ⊆ tsupport (G.partition (cell a)) ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆ closure (localSourceSet site phase wave G a) ∧ row a P)
    (bill : quarticModeBill live i.succ grade mixed largeAt) :
    ∃ data modes, fixedAt data modes ∧ ∀ a, 2 ≤ (key a).support.card → row a (modes a) := by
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
    transport_registered_sum one (fun _ _ _ h ↦ if_neg (large h)) (fun _ _ _ _ h ↦ if_neg (large h))
  have p₂ : quarticModeBill (live) i.succ grade data largeAt :=
    transport_registered_sum bill (fun _ _ _ h ↦ if_pos h) (fun _ _ _ _ h ↦ if_pos h)
  let P := finiteNormalMean Finset.univ mean.summands
  have preserve (a : Fin G.count) (ha : keep a) : row a (modes a) := by
    rw [show modes a = (entries a ha).2.choose from dif_pos ha]
    exact (entries a ha).2.choose_spec.2.2.2.2.2
  refine ⟨data,modes,?_,preserve⟩
  refine ⟨rfl,rfl,read,ready,?_,G.hasLetterOrder data.wavelength P modes,?_,?_,?_,?_⟩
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
      exact (entries a h).2.choose_spec.2.2.2.2.1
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


variable [DecidableEq Cut] (geometry : Cut → (κ →₀ ℤ) → MixedIntegerWord κ «ι» S F n q)

local notation "baseWord" => mixedGridWord live G.labels G.origin geometry
local notation "maskAt" => (fun (a : Fin G.count) (y : X) ↦ G.partition (cell a) (((live).chart (G.origin (cell a))).symm y))
local notation "depthₛ" => (nativeGridFeedbackDepth n r)
local notation "orderₛ" => (quarticFeedbackSourceOrder m depthₛ i)
local notation "ratesₛ" => (fun t : Fin 3 ↦ (raw t).buffered)
local notation "windowsₛ" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "pricesₛ" => (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m)
local notation "countₛ" => (nativeGridCountRate «ι» n)
local notation "parsₛ" => (pricedGridParameters (κ:=κ) (q:=q) j β basis site.atlas windowsₛ r m raw cost)
local notation "tauₛ" => ((parsₛ).β+(parsₛ).η)
local notation "bookₛ" => (prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m depthₛ ratesₛ pricesₛ countₛ)
local notation "ratesAtₛ" => (prepaidGridRates (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis r m depthₛ ratesₛ pricesₛ countₛ parsₛ)
local notation "offerₛ" => (prepaidGridReturn (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis (ratesₛ i) grade depthₛ ((pricesₛ).det i))
local notation "fastₛ" => (mixedUnitFees (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis (ratesₛ i) grade depthₛ)

/-- Each actual support lies inside its original returned body. Both
velocity jets are evaluated at the index in the assembled weight. -/
def registeredReturnedRows (data : QuarticComponentData n «ι» G.count)
    (modes : Fin G.count → QuarticModeField n M) : Prop :=
  let P := finiteNormalMean Finset.univ mean.summands
  let out : MixedPhysicalWeight κ n M :=
    ⟨QuarticWeight.fromComponents data.wavelength P modes,mixedGridLabel G.labels⟩
  ∀ a : Fin G.count, 2 ≤ (mixedGridLabel G.labels a).support.card →
        let base := mixedGridWord (live) G.labels G.origin geometry a
        let mask := fun y : X ↦ G.partition (mixedGridCell G.labels a)
          ((site.chart base.source).symm y)
        let D₀ := base.prepaidMaterialCell j (live) U V Z i mask orderₛ
          ((pricesₛ).mask i) ((bookₛ).2 0) ((bookₛ).2 1) ((bookₛ).2 2) tauₛ
        let T := WeightCarrierTable.integer out.weight out.label ((live).phase D₀.source) ((live).wavelength D₀.source)
        tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body ∧
        ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed*(offerₛ).2.value site.amplitude site.δ 0 1 ∧
          ∀ N ≤ grade+2, ∀ v : {t : ℝ // 0 < t},
            let fee := (max 1 ((v:ℝ)/Real.sqrt (site.amplitude^D₀.exponent)))^N*f
            let e := site.chart D₀.source
            ForcingJet N v D₀.domain D₀.samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).1) fee ∧
            ForcingJet N v D₀.domain D₀.samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) fee

local notation "rowsAt" => registeredReturnedRows (q:=q) j β basis site phase wave G r m raw cost mean geometry

include single one in
/-- The only source rows read here are those on the support of each
mask at each actual sample. Use the quoted two gains with the original
mixed tariff and retain the full principal sum in the mean estimate. -/
theorem registered_prepaid_return
    (cover : MixedPrimaryCover (live) U)
    (ancestry : ((1 ≤ i.val → (live).uses V ((live).forcing U U U 0)) ∧
      (2 ≤ i.val → (live).uses Z ((live).forcing U V U 1))) ∨ roomPaletteBound site phase wave G cover)
    (price : mixedModeFitsFour (q:=q) j β basis (live) (ratesₛ i) (ratesAtₛ i) grade depthₛ
      i cover.countRate cover.loss)
    (fast : (fastₛ).1*(((pricesₛ).det i:ℝ)*site.amplitude^(physicalFeedbackGain r)) ≤ 1)
    (slow : (offerₛ).1*(((pricesₛ).det i:ℝ)*site.amplitude^(physicalFeedbackGain r)) ≤ 1)
    (width : site.exponent = blockExponent r+2*(parsₛ).β)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n) :
    let keep := fun a : Fin G.count ↦ 2 ≤ (mixedGridLabel G.labels a).support.card
    (∀ a, keep a → (ratesₛ i).words j β basis ({(baseWord a).blank with seed := 1} : MixedIntegerWord κ «ι» S F n q)
      (site.chart (baseWord a).source) site.G site.slope site.amplitude orderₛ) →
    (∀ a, keep a → (baseWord a).domain ∩ tsupport (maskAt a) ⊆ (baseWord a).outerBody) →
    (∀ a, keep a → ∀ z ∈ (baseWord a).samples ∩ tsupport (maskAt a),
      Nonempty (MixedCellPointTables (baseWord a) (live) U V Z i orderₛ (maskAt a) ((pricesₛ).mask i)
        ((bookₛ).2 0) ((bookₛ).2 1) ((bookₛ).2 2) tauₛ z)) →
    (∀ a, keep a → G.body (cell a) ⊆ (baseWord a).domain) →
    (∀ a, keep a → (site.chart (baseWord a).source).symm '' (baseWord a).outerBody ⊆ site.window (baseWord a).source) →
    (∀ a, keep a → (baseWord a).exponent = blockExponent r ∨ (baseWord a).exponent = blockExponent r+2*(parsₛ).β) →
    (∀ a, keep a → site.amplitude^(parsₛ).detLoss ≤ ((pricesₛ).det i:ℝ)*(baseWord a).determinant) →
    ∃ data modes, fixedAt data modes ∧ rowsAt data modes := by
  classical
  intro keep shape support points inside inWindow kind floor
  let L := live
  let charge := (foldedPhysicalSeedRate j orderₛ 1 ((pricesₛ).mask i) ((bookₛ).2 0) ((bookₛ).2 1)
    ((bookₛ).2 2) i).positiveRate.value site.amplitude site.δ tauₛ i.val
  let priced := fun (t : Cut) (l : κ →₀ ℤ) ↦ {geometry t l with seed := charge}
  let base := mixedGridWord L G.labels G.origin priced
  let tariff := ratesAtₛ i
  have delta : site.δ = site.amplitude^(blockExponent r+2*(parsₛ).β) :=
    congrArg (fun x : ℝ ↦ site.amplitude^x) width
  have band (a : Fin G.count) (ha : keep a) :=
    prepaid_nativeGrid_band parsₛ site.positive site.small ((pricesₛ).determinant i).property (floor a ha) (kind a ha)
  have geom (a : Fin G.count) (ha : keep a) :
      (ratesₛ i).words j β basis ((base a).withFoldedSource j L U V Z i (maskAt a))
        (site.chart (base a).source) site.G site.slope site.amplitude orderₛ := by
    have off (y : X) (hy : y ∈ (baseWord a).domain) (miss : y ∉ (baseWord a).outerBody) : maskAt a y = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ miss (support a ha ⟨hy,h⟩))).eq_of_nhds
    exact (baseWord a).prepaid_geometry_of_mask_samples j β basis L (ratesₛ i) U V Z i orderₛ (maskAt a)
      ((pricesₛ).mask i) ((bookₛ).2 0) ((bookₛ).2 1) ((bookₛ).2 2) tauₛ (add_nonneg (parsₛ).beta_pos.le (parsₛ).eta_pos.le)
      (shape a ha) off (band a ha).2.1 (fun z hz ↦ (points a ha z hz).some)
  have seed (a : Fin G.count) (_ : keep a) :
      (base a).seed ≤ (tariff.seed:ℝ)*site.amplitude^(-tariff.seedLoss)*site.δ^(-3*(i.val:ℝ)/2) := by
    have receipt := ((baseWord a).prepaidMaterialCell_seed_value j L U V Z i orderₛ (maskAt a)
      ((pricesₛ).mask i) ((bookₛ).2 0) ((bookₛ).2 1) ((bookₛ).2 2) tauₛ (prepaidGridBase r pricesₛ countₛ i)).le
    change charge ≤ ((((bookₛ).1 i).stageRates (prepaidGridBase r pricesₛ countₛ i) tauₛ).seed:ℝ)*
      site.amplitude^(-(((bookₛ).1 i).stageRates (prepaidGridBase r pricesₛ countₛ i) tauₛ).seedLoss)*site.δ^(-3*(i.val:ℝ)/2)
    rw [prepaidGridBook_stage (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m depthₛ ratesₛ pricesₛ countₛ i]
    exact receipt
  have cuts (x) : ((G.partition.fintsupport x).card:ℝ) ≤ (tariff.cut:ℝ)*site.amplitude^(-tariff.cutLoss) := by
    change _ ≤ (countₛ:ℝ)*site.amplitude^(-(0:ℝ))
    rw [neg_zero,Real.rpow_zero,mul_one]
    have h : ((G.partition.fintsupport x).card:ℝ) ≤ (Fintype.card «ι»:ℝ)*2^n := by exact_mod_cast (overlap x)
    simpa only [nativeGridCountRate,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_pow,NNReal.coe_ofNat] using h
  obtain ⟨entries,bill⟩ := registered_folded_entries (q:=q) j β basis site phase wave G
    priced (ratesₛ i) tariff grade depthₛ cover ancestry mean.value mean.error price
    (nativeGridFeedbackDepth_spec n r).2 fast cuts geom inside inWindow
    (fun a ha ↦ ⟨delta.trans_le (band a ha).1,(band a ha).2.1,(band a ha).2.2.1,
      by change site.δ^(1/2:ℝ) ≤ _; rw [delta]; exact (band a ha).2.2.2.1,
      (band a ha).2.2.2.2⟩) seed
  let W := fun a ↦ (base a).withFoldedSource j L U V Z i (maskAt a)
  let mixed := mixedComponentData W j site.chart depthₛ grade site.slope site.amplitude
    (fastₛ).1 (fastₛ).2 (site.transition grade) site.δ mean.value mean.error
  let row := fun (a : Fin G.count) (P : QuarticModeField n M) ↦
    tsupport P.realField ∪ tsupport P.imagField ⊆ (site.chart (W a).source).symm '' (W a).body ∧
    nativeMixedRows (q:=q) j β basis site (ratesₛ i) tariff grade depthₛ (W a) P
  obtain ⟨data,modes,fields,rows⟩ := registered_merge_with_rows (q:=q) j β basis site phase wave G
    r m raw cost mean harm p single one row mixed entries bill
  refine ⟨data,modes,fields,?_⟩
  unfold registeredReturnedRows
  intro P out a ha original mask D₀ T
  exact ⟨(rows a ha).1,(rows a ha).2 slow out.weight T a rfl rfl rfl⟩

variable (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
local notation "chosenRaw" => (fun t : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse t))
local notation "buf₀" => (fun t : Fin 3 ↦ (chosenRaw t).buffered)
local notation "par₀" => (pricedGridParameters (κ:=κ) (q:=q) j β basis site.atlas windowsₛ r m chosenRaw cost)
local notation "tau₀" => ((par₀).β+(par₀).η)
local notation "pbook₀" => (prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m depthₛ buf₀ pricesₛ countₛ)
local notation "prate₀" => (prepaidGridRates (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis r m depthₛ buf₀ pricesₛ countₛ par₀)
local notation "limit₀" => (commonMaterialGridCap (κ:=κ) (q:=q) j β basis inverse kernel cost site.atlas windowsₛ r m)
local notation "frac₀" => (commonMaterialSpectralFraction (fun t ↦ (kernel t).spectralFraction j β basis (inverse t)))
local notation "det₀" => (commonMaterialDeterminantPrice cost.determinant)

/-- Domain and width information for this same selected source. The
charged seed and both folded stress covectors are retained along with
the identity of the chart samples. -/
def registeredPaidCells : Prop :=
  ∀ a : Fin G.count, 2 ≤ (key a).support.card →
    let W := baseWord a
    let D₀ := W.prepaidMaterialCell j (live) U V Z i (maskAt a) orderₛ
      ((pricesₛ).mask i) ((pbook₀).2 0) ((pbook₀).2 1) ((pbook₀).2 2) tau₀
    (buf₀ i).words j β basis D₀ (site.chart D₀.source) site.G site.slope site.amplitude orderₛ ∧
    D₀.samples = G.body (cell a) ∧
    (site.chart D₀.source).symm '' D₀.outerBody ⊆ site.window D₀.source ∧
    (D₀.exponent = blockExponent r ∨ D₀.exponent = blockExponent r+2*(par₀).β) ∧
    site.amplitude^(par₀).detLoss ≤ ((pricesₛ).det i:ℝ)*D₀.determinant

include single one in
/-- Use a carrier only on an actually selected mixed label. The mask
tables come from the three earlier observation windows at the actual
sample, and both gains are paid by the same common grid threshold. -/
theorem registered_selected_return
    (normal : MaterialGridMeanData (q:=q) j β basis site phase wave r m chosenRaw cost U V Z i)
    (cover : MixedPrimaryCover (live) U)
    (ancestry : ((1 ≤ i.val → (live).uses V ((live).forcing U U U 0)) ∧
      (2 ≤ i.val → (live).uses Z ((live).forcing U V U 1))) ∨ roomPaletteBound site phase wave G cover)
    (price : mixedModeFitsFour (q:=q) j β basis (live) (buf₀ i) (prate₀ i) grade depthₛ
      i cover.countRate cover.loss)
    (entered : site.amplitude ≤ limit₀)
    (width : site.exponent = blockExponent r+2*(par₀).β)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (o : «ι» → X) (b : {t : ℝ // 0 < t}) (index : Cut → Fin n → ℤ)
    (body : ∀ t, G.body t = physicalGridSourceBody site.atlas site.center site.scale o b (G.origin t) (index t))
    (maskOn : ∀ t, (G.partition t : M → ℝ) = physicalGridMask site.atlas site.center site.scale o b (G.origin t) (index t))
    (carry : ∀ u, tsupport (site.atlas.part u) ⊆ site.window u)
    (collar : 2*materialGridRadius n b ≤ site.atlas.radius)
    (size : ∀ Δ : ℝ, site.amplitude^(par₀).detLoss ≤ (det₀:ℝ)*Δ →
      materialGridRadius n b ≤ (frac₀:ℝ)*Δ)
    (small : (b:ℝ) ≤ 1)
    (fits : ∀ y : ℝ, y = blockExponent r ∨ y = blockExponent r+2*(par₀).β →
      Real.sqrt (site.amplitude^y) ≤ b)
    (lower : ∀ a (y : ℝ), (y = blockExponent r ∨ y = blockExponent r+2*(par₀).β) →
      ∀ z ∈ site.obs a,
      let ell : {t : ℝ // 0 < t} := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      (live).observedVelocityWindow U a orderₛ ell ((pbook₀).2 0) tau₀ 0 z ∧
      (1 ≤ i.val → (live).observedVelocityWindow V a orderₛ ell ((pbook₀).2 1) tau₀ 1 z) ∧
      (2 ≤ i.val → (live).observedVelocityWindow Z a orderₛ ell ((pbook₀).2 2) tau₀ 2 z)) :
    let owner := fun a ↦ G.origin (cell a)
    let center := fun a ↦ nativeGridCenter (o (owner a)) b (index (cell a))
    (∀ a, 2 ≤ (key a).support.card → Metric.closedBall (center a) (materialGridRadius n b) ⊆ site.obs (owner a) →
      ∃ x Δ : ℝ, (x = blockExponent r ∨ x = blockExponent r + 2*(par₀).β) ∧ Δ ≤ 1 ∧
        site.amplitude^(par₀).detLoss ≤ (cost.det i:ℝ)*Δ ∧
        Nonempty (MaterialGridCarrierSource (q:=q) (live) j β basis (inverse i) (kernel i) orderₛ
          (owner a) (key a) (center a) (materialGridRadius n b) x Δ)) →
    ∃ data modes,
      registeredSplitOutputAt (q:=q) j β basis site phase wave G r m chosenRaw cost normal harm p data modes ∧
      ((∀ a, (key a).support.card ≤ 1) ∨ ∃ geo : Cut → (κ →₀ ℤ) → MixedIntegerWord κ «ι» S F n q,
        registeredReturnedRows (q:=q) j β basis site phase wave G r m chosenRaw cost normal geo data modes ∧
        registeredPaidCells (q:=q) j β basis site phase wave G r m cost geo inverse) := by
  intro owner center source
  rcases G.exists_mixed_unit_blanks (q:=q) j β basis inverse kernel cost par₀ o b index
    body maskOn carry collar size (le_refl orderₛ) source with pure | ⟨geo,blanks⟩
  · obtain ⟨data,modes,fields⟩ := registered_pure_output (q:=q) j β basis site phase wave G
      r m chosenRaw cost normal harm p single one pure
    exact ⟨data,modes,fields,Or.inl pure⟩
  let L := live
  let W := mixedGridWord L G.labels G.origin geo
  have points (a : Fin G.count) (ha : 2 ≤ (key a).support.card)
      (z : X) (hz : z ∈ (W a).samples ∩ tsupport (maskAt a)) :
      Nonempty (MixedCellPointTables (W a) L U V Z i orderₛ (maskAt a) ((pricesₛ).mask i)
        ((pbook₀).2 0) ((pbook₀).2 1) ((pbook₀).2 2) tau₀ z) := by
    obtain ⟨shape,_,_,_,kind,_,samples⟩ := blanks a ha
    have inBody : z ∈ physicalGridSourceBody site.atlas site.center site.scale o b
        (G.origin (cell a)) (index (cell a)) := by
      rw [← body,← samples]
      exact hz.1
    have seen := (physicalGridSourceBody_spec site.atlas site.center site.scale o b (G.origin (cell a))
      (index (cell a)) site.smallScale).2.1 inBody
    have native : maskAt a = physicalGridMask site.atlas site.center site.scale o b
        (G.origin (cell a)) (index (cell a)) ∘ ((site.chart (G.origin (cell a))).symm : X → M) := by
      funext y
      exact congrFun (maskOn (cell a)) ((site.chart (G.origin (cell a))).symm y)
    have old := lower (G.origin (cell a)) (W a).exponent kind z seen
    rw [native]
    exact (W a).observedGridPointTable L o b (index (cell a)) orderₛ small (fits _ kind)
      shape.openDomain shape.inChart z (shape.sample hz.1) inBody U V Z i
      ((pbook₀).2 0) ((pbook₀).2 1) ((pbook₀).2 2) tau₀ old.1 old.2.1 old.2.2
  have cap := entered.trans (commonMaterialGridCap_spec (κ:=κ) (q:=q)
    j β basis inverse kernel cost site.atlas windowsₛ r m).2.2.2
  have gains := (prepaidGridCap_spec (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis
    r m depthₛ buf₀ pricesₛ).2.2 i site.amplitude site.positive cap
  obtain ⟨data,modes,fields,rows⟩ := registered_prepaid_return (q:=q) j β basis site phase wave G
    r m chosenRaw cost normal harm p single one geo cover ancestry price gains.1 gains.2 width overlap
    (fun a ha ↦ (blanks a ha).1) (fun a ha ↦ (blanks a ha).2.1) points
    (fun a ha ↦ (blanks a ha).2.2.1) (fun a ha ↦ (blanks a ha).2.2.2.1)
    (fun a ha ↦ (blanks a ha).2.2.2.2.1) (fun a ha ↦ (blanks a ha).2.2.2.2.2.1)
  refine ⟨data,modes,fields,Or.inr ⟨geo,rows,?_⟩⟩
  unfold registeredPaidCells
  intro a ha w D₀
  obtain ⟨shape,support,_,inWindow,kind,floor,samples⟩ := blanks a ha
  refine ⟨?_,samples,inWindow,kind,floor⟩
  have off (y : X) (hy : y ∈ w.domain) (miss : y ∉ w.outerBody) : maskAt a y = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ miss (support ⟨hy,h⟩))).eq_of_nhds
  have band := prepaid_nativeGrid_band par₀ site.positive site.small
    ((pricesₛ).determinant i).property floor kind
  exact w.prepaid_geometry_of_mask_samples j β basis L (buf₀ i) U V Z i orderₛ (maskAt a)
    ((pricesₛ).mask i) ((pbook₀).2 0) ((pbook₀).2 1) ((pbook₀).2 2) tau₀
    (add_nonneg (par₀).beta_pos.le (par₀).eta_pos.le) shape off band.2.1
    (fun z hz ↦ (points a ha z hz).some)

#print axioms registeredSplitOutputAt
#print axioms registered_merge_with_rows
#print axioms registeredReturnedRows
#print axioms registered_prepaid_return
#print axioms registeredPaidCells
#print axioms registered_selected_return

end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
