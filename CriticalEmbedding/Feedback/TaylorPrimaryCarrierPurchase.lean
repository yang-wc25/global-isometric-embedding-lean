import CriticalEmbedding.Feedback.GridSecondPrimaryLetters
import CriticalEmbedding.Feedback.TaylorCarrierTariff

/-!
# One early purchase for primary observations and material carriers

The primary draw, its velocity windows, and the actual carrier request
are entered in one finite menu. The same elected plan and prefix index
fund all three. The carrier threshold is chosen from that paid plan
before the physical state. No second election or late price is used.
-/

noncomputable section
open Set Function Module Metric Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff NNReal Classical

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1
open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand Endpoint.PhysicalAngles

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

universe uRoom uM uIdx uTest uTag uTheta uV
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-- The original draw supplies the number of layers. The actual joint
coefficient table supplies both frequency bounds at the room scale. -/
structure TaylorPrimaryGeometry where
  comparison : {x : ℝ // 1 ≤ x}
  radius : Pos
  graph : {x : ℝ // 1 ≤ x}
  row : ℝ≥0
  inverse : ℝ≥0
  immersion : Pos
  jets : ℝ

def TaylorPrimaryGeometry.carrierTerms (geometry : TaylorPrimaryGeometry)
    (bill : PrimaryDrawQuote) (spatial : ℝ≥0) : TaylorCarrierTerms where
  levels := bill.size.levels
  positive := bill.positive
  comparison := geometry.comparison
  radius := geometry.radius
  drift := spatial
  frequency := spatial
  graph := geometry.graph
  row := geometry.row
  inverse := geometry.inverse
  immersion := geometry.immersion
  jets := geometry.jets

variable {Test : Type uTest} [Fintype Test] {n q : ℕ}
  {M : Type uM} {idx : Type uIdx} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag)
  (collar : MaterialPhaseCollar ag geometry.window)

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- The two original entry thresholds use the loss schedule, before
any plan or failed state is chosen. -/
def primaryCarrierGate (loss : ℕ → SamplingLosses Test) (r : ℕ)
    (bill : PrimaryDrawQuote) : Pos :=
  let par := earlySampling (q:=q) j dual basis ag geometry r (loss r)
  let first := (primary_draw_cover.{uRoom,uM,uIdx,uTest} (M:=M) (L:=idx) par
    (loss r).dimension (loss r).exponent bill.positive
      bill.size.maxSheet bill.size.maxSlot bill.size.overlap).choose
  let second := (history_observed_primary (M:=M) (L:=idx) par bill.positive (samplingGrade r)
    bill.freq bill.base bill.atom bill.nonnegative).choose
  ⟨min (first:ℝ) (second:ℝ),lt_min first.property second.property⟩

/-- Four distinct layers of tags: unit, count, the actual two gates,
the actual carrier request, then every original request. -/
def primaryCarrierMenu {Tag : Type uTag} (menu : HistoryMenu Tag Test)
    (loss : ℕ → SamplingLosses Test)
    (schedule : (r : ℕ) → (Fin r → StageQuote) → ℕ → PrimaryDrawQuote)
    (request : (r : ℕ) → (Fin r → StageQuote) → ℕ → SamplingPrices Test) :
    HistoryMenu (Option (Option (Option (Option Tag)))) Test :=
  HistoryMenu.withPrimaryUnit (HistoryMenu.withGridCount
    (HistoryMenu.withPrimaryGate (HistoryMenu.withTaylorCarrier menu request)
      (fun r past a ↦ primaryCarrierGate.{uRoom,uM,uIdx,uTest}
        (q:=q) j dual basis ag geometry loss r (schedule r past a)))
    n (Fintype.card idx) (fun r past a ↦ (schedule r past a).size))

/-- The full actual draw, retaining its signed frequencies, both real
weights, support, counting prices and all three observed velocities.
This proposition has no receipt or affordability premise. -/
def PrimaryLettersReady (material : ℕ) (spatial : ℝ) (lossAt : SamplingLosses Test)
    (r : ℕ) (bill : PrimaryDrawQuote) (plan : SpatialGridPriceBook) (entry : ℝ) : Prop :=
    let sz := bill.size
    let levels := sz.levels
    let roomCap := normalRegionCount n (Fintype.card idx) sz.overlap
    let count := samplingGridCountRate n ((levels*roomCap)*sz.maxSheet*sz.maxSlot)
      2 lossAt.dimension lossAt.exponent
    let par := samplingAt (q:=q) j dual basis ag geometry plan r
    let τ := par.β+par.η
    let e := blockExponent r
    let m := samplingGrade r
    let depth := nativeGridFeedbackDepth n r
    let order := quarticFeedbackOrder m depth
    let R := fun i ↦ (MaterialGridKernelCosts.rates basis (plan.inverse r i)).buffered
    let cost := (plan.seed r).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
    let book := prepaidGridBook (κ:=Reg) («ι»:=idx) (q:=q) (M:=M)
      j dual basis m depth R cost (nativeGridCountRate idx n)
    let cap := fundedCap (q:=q) j dual basis ag geometry collar plan r
    PaidModes (q:=q) j dual basis ag geometry r m (plan.inverse r) (plan.seed r) cap ∧
    ∀ (site : MixedPhysicalSite Reg idx n M) (atlas : site.atlas = ag)
      (window : site.window = geometry.window), site.amplitude ≤ entry →
    let own : MaterialPhaseCollar site.atlas site.window := by
      rw [atlas,window]
      exact collar
    let h := site.amplitude
    let s := fun t : Fin levels ↦ (h^(e/4096))^t.val
    let d := fun t : Fin levels ↦ (⟨bandWidth par levels h t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    let step := fun t ↦ (⟨(d t:ℝ)*h^par.β,mul_pos (d t).property
      (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    ∀ {cnt : ℕ} {Room : Type uRoom} [Fintype Room] (index : Fin cnt ≃ Room)
      (owner : Room → idx) (center : Room → X) (u : Pos),
      (u:ℝ) = 33*h^(e/2-e/640)/128 →
      (∀ a, ball (center a) (8*(u:ℝ)) ⊆ (site.chart (owner a)).target) →
      (∀ x, (Finset.univ.filter (fun a ↦ x ∈ tsupport
        (materialPhysicalBump (site.chart (owner a)) (center a) u))).card ≤ sz.overlap) →
    ∀ (K : Room → Set X) (compact : ∀ a, IsCompact (K a)) (sheets slots : Room → ℕ),
      (∀ a, sheets a ≤ sz.maxSheet) → (∀ a, slots a ≤ sz.maxSlot) →
    ∀ family : Fin levels → PhysicalBand n M,
    let label := fun t ↦ HistoryLayerLabels K compact sheets slots (step t)
    let bank := fun t ↦ HistoryLayerLabels (fun a ↦ K (index a)) (fun a ↦ compact (index a))
      (fun a ↦ sheets (index a)) (fun a ↦ slots (index a)) (step t)
    let signed := fun t (y : label t) (ξ : StrongDual ℝ X) (f g : M → Y) ↦
      let ob := site.chart (owner y.1)
      let z := physicalLatticeSite (step t:ℝ) y.2.2.1.val
      0 ≤ bill.base t ∧ ‖ξ‖ ≤ bill.freq ∧
        SlowPair order (registeredPrimaryWidth (d t)) z ξ (ball (center y.1) (8*(u:ℝ)))
          (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (bill.base t*h^(-par.η))
    ∀ (Θ : ∀ t, label t → Type uTheta) [∀ t y, NormedAddCommGroup (Θ t y)]
      [∀ t y, NormedSpace ℝ (Θ t y)]
      (V : Type uV) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (angles : ∀ t y, Set (Θ t y)) (node : ∀ t y, Θ t y)
      (zone : ∀ t, label t → Set X)
      (table : ∀ t y, Θ t y × (ℝ × X) → StrongDual ℝ X × V)
      (draw : ∀ t, label t → X → StrongDual ℝ X),
    (∀ t y, node t y ∈ angles t y ∧
      closedBall (center y.1) (8*(u:ℝ)) ⊆ zone t y ∧
      ContDiff ℝ ∞ (table t y) ∧
      WeightedJetBound material u {p | p.1 ∈ angles t y ∧ p.2.2 ∈ zone t y}
        (table t y) spatial ∧
      ∀ x ∈ closedBall (center y.1) (8*(u:ℝ)),
        (table t y (node t y,((d t:ℝ),x))).1 = draw t y x) →
    ∀ keep : ∀ t, label t → StrongDual ℝ X → ℝ → (M → Y) → (M → Y) → Prop,
    (∀ t, ∃ (locate : Fin (family t).count ↪ label t) (body : Fin (family t).count → Set M),
      ∀ a,
        let y := locate a
        let z := physicalLatticeSite (step t:ℝ) y.2.2.1.val
        (IsClosed (body a) ∧ body a ⊆ site.window (owner y.1) ∧
          tsupport ((family t).primary.realPosition a) ⊆ body a ∧
          tsupport ((family t).primary.imagPosition a) ⊆ body a ∧
          z ∈ closedBall (center y.1) (4*(u:ℝ)) ∧
          ∀ x ∈ body a, ‖site.chart (owner y.1) x-z‖ ≤ (d t:ℝ)*(2/h^par.β)) ∧
        (family t).wavelength a = (d t:ℝ)^2 ∧
        ∃ (w : ℝ) (f g : M → Y), w ∈ Ioc (0:ℝ) (((step t:ℝ)/d t)^n*bill.atom t) ∧
          (family t).primary.realPosition a = Real.sqrt w • f ∧
          (family t).primary.imagPosition a = Real.sqrt w • g ∧
          tsupport f ⊆ body a ∧ tsupport g ⊆ body a ∧
          signed t y (draw t y z) f g ∧ keep t y (draw t y z) w f g) →
    let U := total family s
    ∃ slot : ∀ t, Fin (family t).count ↪ bank t,
      let ix := historyRetainedIndex family slot
      let room := fun a ↦ index (ix a).2.1
      let src := fun a ↦ owner (room a)
      let point := fun a ↦ physicalLatticeSite (step (ix a).1:ℝ) (ix a).2.2.2.1.val
      let readAt := fun a ↦ draw (ix a).1 (⟨room a,(ix a).2.2⟩ : label (ix a).1)
      let ξ := fun a ↦ readAt a (point a)
      (∀ t a, (family t).wavelength a = (d t:ℝ)^2) ∧
      ∃ cover : MixedPrimaryCover site U,
        let offset := fun a ↦ -(ξ a (point a))
        let φ := historyPad (fun a ↦
          (own.affine site.center site.scale (src a) (ξ a) (offset a)).phase) 0
        let tune := historyPad (wave family) 1
        let live := site.withMaterialPhases φ tune
        let placed := historyInstalledCover φ tune cover
        let v : Pos := ⟨Real.sqrt (h^(e+2*par.β)),Real.sqrt_pos.mpr
          (Real.rpow_pos_of_pos site.positive _)⟩
        cover.source = src ∧ (∀ a, cover.primary a = Sum.inl a.val) ∧
        cover.countRate = count.coefficient ∧ (cover.loss:ℝ) = (count.loss:ℝ)*τ ∧
        placed.countRate ≤ (plan.seed r).primaryCount.coefficient ∧
        (placed.loss:ℝ) ≤ ((plan.seed r).primaryCount.loss:ℝ)*τ ∧
        (∀ a, point a ∈ (live.chart (src a)).target ∧
          point a ∈ closedBall (center (room a)) (4*(u:ℝ)) ∧
          (∀ x ∈ (live.chart (placed.source a)).symm '' placed.body a,
            x ∈ live.window (src a) ∧
            ‖live.chart (src a) x-point a‖ ≤ (d (ix a).1:ℝ)*(2/h^par.β)) ∧
          ∀ x ∈ closedBall (center (room a)) (8*(u:ℝ)), ‖readAt a x‖ ≤ spatial ∧
            ‖ξ a-readAt a x‖ ≤ (spatial/(u:ℝ))*dist (point a) x) ∧
        (∀ a,
          let t := (ix a).1
          let y := (⟨room a,(ix a).2.2⟩ : label t)
          let body := (site.chart (src a)).symm '' cover.body a
          point a ∈ closedBall (center (room a)) (4*(u:ℝ)) ∧
          (∀ x ∈ body, x ∈ site.window (src a) ∧ ‖site.chart (src a) x-point a‖ ≤
            (d t:ℝ)*(2/h^par.β)) ∧
          U.weight.wavelength a = (d t:ℝ)^2 ∧ U.label a = sampledPrimaryLabel a ∧
          ∃ (w : ℝ) (f g : M → Y), w ∈ Ioc (0:ℝ) (((step t:ℝ)/d t)^n*bill.atom t) ∧
            U.weight.realField a = Real.sqrt (s t) • Real.sqrt w • f ∧
            U.weight.imagField a = Real.sqrt (s t) • Real.sqrt w • g ∧
            tsupport f ⊆ body ∧ tsupport g ⊆ body ∧
            signed t y (ξ a) f g ∧ keep t y (ξ a) w f g) ∧
        ∀ (i : Fin 3) b z, z ∈ site.obs b →
          live.observedVelocityWindow U b (quarticFeedbackSourceOrder m depth i) v (book.2 0) τ 0 z

/-- Shrinking the entry threshold does not change any of the purchased
objects or fees. In particular the signed frequency is never re-elected. -/
theorem PrimaryLettersReady.mono {material : ℕ} {spatial : ℝ}
    {lossAt : SamplingLosses Test} {r : ℕ} {bill : PrimaryDrawQuote}
    {plan : SpatialGridPriceBook} {entry smaller : ℝ}
    (ready : PrimaryLettersReady.{uRoom,uM,uIdx,uTest,uTheta,uV} (q:=q) j dual basis ag geometry collar
      material spatial lossAt r bill plan entry) (fit : smaller ≤ entry) :
    PrimaryLettersReady.{uRoom,uM,uIdx,uTest,uTheta,uV} (q:=q) j dual basis ag geometry collar
      material spatial lossAt r bill plan smaller := by
  exact ⟨ready.1,fun site atlas window small ↦
    ready.2 site atlas window (small.trans fit)⟩

/-- The one menu receipt gives the complete actual primary producer.
It contains the real fields and the same signed observations, rather
than a premise asking for their existence. -/
theorem MenuReceipt.primary_carrier_ready
    {Tag : Type uTag} [Fintype Tag]
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test}
    {minimum : ℕ → ℝ} {raw : ℕ → Pos} {metric : Pos} {required : HistoryFloor}
    {r a : ℕ} {plan : SpatialGridPriceBook}
    (material : ℕ) (first : 1 ≤ material) (spatial : ℝ)
    (menu : HistoryMenu Tag Test)
    (schedule : (i : ℕ) → (Fin i → StageQuote) → ℕ → PrimaryDrawQuote)
    (request : (i : ℕ) → (Fin i → StageQuote) → ℕ → SamplingPrices Test)
    (receipt : MenuReceipt (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      (primaryCarrierMenu.{uRoom,uM,uIdx,uTest,uTag} (q:=q) j dual basis ag geometry menu loss schedule request)
      required r a plan) :
    (∀ t, ChargedSamplingPrice (q:=q) j dual basis ag geometry collar
      (orders r) (loss r) r plan
      ((HistoryMenu.withTaylorCarrier menu request) r (plan.quoteHistory r) a t)) ∧
    PrimaryLettersReady.{uRoom,uM,uIdx,uTest,uTheta,uV} (q:=q) j dual basis ag geometry collar material spatial (loss r) r
      (schedule r (plan.quoteHistory r) a) plan
      (fundedCap (q:=q) j dual basis ag geometry collar plan r) := by
  exact MenuReceipt.primary_letters (q:=q) j dual basis ag geometry collar material first spatial
    (HistoryMenu.withTaylorCarrier menu request) schedule receipt

/-- Buy one plan for all original tags, the true primary draw and the
true carrier. The same selected prefix index works on every agreeing
continuation. Both actual producers have the same entry threshold,
chosen before the state, its finite room list and its fields. -/
theorem exists_taylor_primary_plan
    (carried : ∀ i, tsupport (ag.part i) ⊆ geometry.window i)
    (loss : ℕ → SamplingLosses Test) (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos)
    (material : ℕ) (first : 1 ≤ material) (spatial : ℝ≥0) :
    ∃ orders : ℕ → SamplingOrders,
    ∀ {Tag : Type uTag} [Fintype Tag] (menu : HistoryMenu Tag Test)
      (schedule : (i : ℕ) → (Fin i → StageQuote) → ℕ → PrimaryDrawQuote)
      (terms : (i : ℕ) → (Fin i → StageQuote) → ℕ → TaylorPrimaryGeometry)
      (required : HistoryFloor),
    ∃ request : (i : ℕ) → (Fin i → StageQuote) → ℕ → SamplingPrices Test,
    let full := primaryCarrierMenu.{uRoom,uM,uIdx,uTest,uTag} (q:=q) j dual basis ag geometry menu loss schedule request
    let allowed := QuotedModeEntry (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
    let paid := HistoryModeEntry (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      (HistoryMenu.tariff full) required
    let receipt := MenuReceipt (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      full required
    ∃ plan : SpatialGridPriceBook, plan.InitialMeanPaid ∧ (∀ i, allowed i plan) ∧
      (∀ i, paid i plan) ∧ ∃ index : ℕ → ℕ, (∀ i, receipt i (index i) plan) ∧
      ∀ i (other : SpatialGridPriceBook), (∀ t ≤ i, other.AgreesAt plan t) →
        let past := other.quoteHistory i
        let bill := schedule i past (index i)
        let carrier := (terms i past (index i)).carrierTerms bill spatial
        receipt i (index i) other ∧
          (∀ t, ChargedSamplingPrice (q:=q) j dual basis ag geometry collar
            (orders i) (loss i) i other (menu i past (index i) t)) ∧
          ∃ limit : Pos,
            TaylorCarrierSupply.{0,uM,uIdx} (k:=q)
              j dual basis ag geometry collar i carrier other limit ∧
            PrimaryLettersReady.{uRoom,uM,uIdx,uTest,uTheta,uV} (q:=q) j dual basis ag geometry collar material spatial
              (loss i) i bill other limit := by
  obtain ⟨orders,buy⟩ := exists_menu_history_plan (q:=q) j dual basis ag geometry collar
    loss minimum raw metric
  refine ⟨orders,?_⟩
  intro Tag finite menu schedule terms required
  let price := fun (i : ℕ) (past : Fin i → StageQuote) (a : ℕ) ↦
    history_carrier_tariff.{0,uM,uIdx,uTest} (k:=q) j dual basis ag geometry collar carried loss i
      ((terms i past a).carrierTerms (schedule i past a) spatial)
  let request := fun (i : ℕ) (past : Fin i → StageQuote) (a : ℕ) ↦ (price i past a).choose
  refine ⟨request,?_⟩
  intro full allowed paid receipt
  obtain ⟨plan,initial,all,funded,index,current,through⟩ := buy full required
  refine ⟨plan,initial,all,funded,index,current,?_⟩
  intro i other agree past bill carrier
  have accepted := through i other agree
  have drawn := MenuReceipt.primary_carrier_ready (q:=q) j dual basis ag geometry collar
    material first (spatial:ℝ) menu schedule request accepted
  obtain ⟨limit,supply⟩ :=
    (price i past (index i)).choose_spec other accepted.2.2.1 (drawn.1 none)
  have ready : PrimaryLettersReady.{uRoom,uM,uIdx,uTest,uTheta,uV} (q:=q) j dual basis ag geometry collar material spatial
      (loss i) i bill other (fundedCap (q:=q) j dual basis ag geometry collar other i) := drawn.2
  exact ⟨accepted,fun t ↦ drawn.1 (some t),limit,supply,
    PrimaryLettersReady.mono j dual basis ag geometry collar ready supply.1⟩

#print axioms primaryCarrierGate
#print axioms PrimaryLettersReady.mono
#print axioms MenuReceipt.primary_carrier_ready
#print axioms exists_taylor_primary_plan

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
