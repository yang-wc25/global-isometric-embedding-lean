import CriticalEmbedding.Feedback.GridSecondPrimaryCover
import CriticalEmbedding.Feedback.PhysicalPrimaryDraw

/-!
# The original draw at the installed amplitude cap

The size, profile bounds and mass schedule are numerical data of the
strict prefix. Request both entry bounds before the book is purchased.
The draw and velocity theorems then use the elected parameters of that
same row. Keep the signed frequency and every extra record at each
retained address, through both real weights and the installed clock.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal Classical

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1
open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand Endpoint.PhysicalAngles

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

structure PrimaryDrawQuote where
  size : PrimaryGridSize
  positive : 0 < size.levels
  freq : ℝ
  base : Fin size.levels → ℝ
  atom : Fin size.levels → ℝ
  nonnegative : ∀ t, 0 ≤ atom t

/-- The allowance tag contributes neither a count nor any profile mass.
All three requests enter one common tariff. -/
def HistoryMenu.withPrimaryGate {Tag Test : Type*} (menu : HistoryMenu Tag Test)
    (gate : (r : ℕ) → (Fin r → StageQuote) → ℕ → Pos) : HistoryMenu (Option Tag) Test :=
  fun r past k tag ↦ match tag with
    | none =>
      let unit := HistoryMenu.withPrimaryUnit menu r past k none
      {unit with mass := 0, intensity := 0, shape := 0, allowance := gate r past k}
    | some t => menu r past k t

universe uRoom uM uIdx uTest
variable {Tag : Type*} {Test : Type uTest} [Fintype Tag] [Fintype Test] {n q : ℕ}
  {M : Type uM} {idx : Type uIdx} {S F J : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
  {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {minimum : ℕ → ℝ}
  {raw : ℕ → Pos} {metric : Pos} {required : HistoryFloor}
  {r k : ℕ} {plan : SpatialGridPriceBook}

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- A receipt at the designated index pays the actual preassigned
allowance. The reserve index inside the mode purchase may be different.
The parameter comparison uses only the losses of this stage. -/
theorem MenuReceipt.primary_gate {menu : HistoryMenu Tag Test}
    {gate : (i : ℕ) → (Fin i → StageQuote) → ℕ → Pos}
    {sizes : (i : ℕ) → (Fin i → StageQuote) → ℕ → PrimaryGridSize}
    (receipt : MenuReceipt (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      (HistoryMenu.withPrimaryUnit (HistoryMenu.withGridCount
        (HistoryMenu.withPrimaryGate menu gate) n (Fintype.card idx) sizes)) required r k plan) :
    let past := plan.quoteHistory r
    let cap := fundedCap (q:=q) j dual basis ag geometry collar plan r
    samplingAt (q:=q) j dual basis ag geometry plan r =
        earlySampling (q:=q) j dual basis ag geometry r (loss r) ∧
      cap ≤ (gate r past k:ℝ) ∧
      ∀ t, ChargedSamplingPrice (q:=q) j dual basis ag geometry collar
        (orders r) (loss r) r plan (menu r past k t) := by
  intro past cap
  have fixed := ModeEntry.elected_prices (q:=q) j dual basis ag geometry collar receipt.2.2.1
  have charged := (MenuReceipt.primary_count (q:=q) j dual basis ag geometry collar
    (menu:=HistoryMenu.withPrimaryGate menu gate) (sizes:=sizes) receipt).2.2
  obtain ⟨_,positive,_,_,_,_,_,_,_,_,limits⟩ := charged none
  exact ⟨fixed.2.2.2,(limits cap positive le_rfl).1.1,fun t ↦ charged (some t)⟩

/-- Apply the history plan with the two extra inner tags already present.
One size and profile schedule suffices for every actual room partition
and for every later predicate on the retained signed slots. -/
theorem MenuReceipt.primary_draw
    (menu : HistoryMenu Tag Test)
    (schedule : (i : ℕ) → (Fin i → StageQuote) → ℕ → PrimaryDrawQuote) :
    let before := fun (i : ℕ) (past : Fin i → StageQuote) (a : ℕ) ↦
      let bill := schedule i past a
      let sz := bill.size
      let P := earlySampling (q:=q) j dual basis ag geometry i (loss i)
      let first := (primary_draw_cover.{uRoom,uM,uIdx,uTest} (M:=M) (L:=idx) P
        (loss i).dimension (loss i).exponent bill.positive sz.maxSheet sz.maxSlot sz.overlap).choose
      let second := (history_observed_primary (M:=M) (L:=idx) P bill.positive (samplingGrade i)
        bill.freq bill.base bill.atom bill.nonnegative).choose
      (⟨min (first:ℝ) (second:ℝ),lt_min first.property second.property⟩ : Pos)
    let sizes := fun i past a ↦ (schedule i past a).size
    let extra := HistoryMenu.withPrimaryGate menu before
    let inner := HistoryMenu.withGridCount extra n (Fintype.card idx) sizes
    MenuReceipt (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      (HistoryMenu.withPrimaryUnit inner) required r k plan →
    let past := plan.quoteHistory r
    let bill := schedule r past k
    let sz := bill.size
    let levels := sz.levels
    let roomCap := normalRegionCount n (Fintype.card idx) sz.overlap
    let count := samplingGridCountRate n ((levels*roomCap)*sz.maxSheet*sz.maxSlot)
      2 (loss r).dimension (loss r).exponent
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
    (∀ t, ChargedSamplingPrice (q:=q) j dual basis ag geometry collar
      (orders r) (loss r) r plan (menu r past k t)) ∧
    PaidModes (q:=q) j dual basis ag geometry r m (plan.inverse r) (plan.seed r) cap ∧
    ∀ (site : MixedPhysicalSite Reg idx n M) (atlas : site.atlas = ag)
      (window : site.window = geometry.window), site.amplitude ≤ cap →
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
          ∃ ξ, signed t y ξ f g ∧ keep t y ξ w f g) →
    let U := total family s
    ∃ slot : ∀ t, Fin (family t).count ↪ bank t,
      let ix := historyRetainedIndex family slot
      let room := fun a ↦ index (ix a).2.1
      let src := fun a ↦ owner (room a)
      let point := fun a ↦ physicalLatticeSite (step (ix a).1:ℝ) (ix a).2.2.2.1.val
      (∀ t a, (family t).wavelength a = (d t:ℝ)^2) ∧
      ∃ (cover : MixedPrimaryCover site U) (ξ : Fin (Fintype.card (Label family)) → StrongDual ℝ X),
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
          live.observedVelocityWindow U b (quarticFeedbackSourceOrder m depth i) v (book.2 0) τ 0 z := by
  intro before sizes extra inner receipt past bill sz levels roomCap count par τ e m depth order
    R cost book cap
  obtain ⟨same,paid,charged⟩ := MenuReceipt.primary_gate (q:=q) j dual basis ag geometry collar
    (menu:=menu) (gate:=before) (sizes:=sizes) receipt
  let common := HistoryMenu.tariff (HistoryMenu.withPrimaryUnit inner) r past k
  obtain ⟨mass,intensity,shape,_,rate,modes,_⟩ := MenuReceipt.primary_grid (q:=q)
    j dual basis ag geometry collar (menu:=inner) receipt
  obtain ⟨enough,lossEq,_⟩ := MenuReceipt.primary_count (q:=q) j dual basis ag geometry collar
    (menu:=extra) (sizes:=sizes) receipt
  let draw := fun P : PhysicalFeedbackParameters n r ↦ primary_draw_cover.{uRoom,uM,uIdx,uTest}
    (M:=M) (L:=idx) P (loss r).dimension (loss r).exponent bill.positive
      sz.maxSheet sz.maxSlot sz.overlap
  let velocities := fun P : PhysicalFeedbackParameters n r ↦ history_observed_primary
    (M:=M) (L:=idx) P bill.positive m bill.freq bill.base bill.atom bill.nonnegative
  have fixed : par = earlySampling (q:=q) j dual basis ag geometry r (loss r) := same
  have both : cap ≤ min ((draw par).choose:ℝ) ((velocities par).choose:ℝ) := by
    rw [fixed]
    exact paid
  refine ⟨charged,modes,?_⟩
  intro site atlas window eligible own h s d step cnt Room finite index owner center u radius
    inside many K compact sheets slots hs ha family label bank signed keep samples U
  have innerBall (a) : closedBall (center a) (4*(u:ℝ)) ⊆ (site.chart (owner a)).target :=
    (closedBall_subset_ball (by linarith only [u.property] : 4*(u:ℝ) < 8*(u:ℝ))).trans (inside a)
  have sn (t) : 0 ≤ s t := pow_nonneg (Real.rpow_nonneg site.positive.le _) _
  let retain := fun t (y : label t) (w : ℝ) (f g : M → Y) ↦
    ∃ ξ, signed t y ξ f g ∧ keep t y ξ w f g
  obtain ⟨slot,selected⟩ := (draw par).choose_spec site
    (eligible.trans (le_min_iff.mp both).1) index owner center u radius innerBall many
    K compact sheets slots hs ha family s bill.atom sn retain samples
  refine ⟨slot,?_⟩
  intro ix room src point
  obtain ⟨scheduled,cover,source,primary,amount,actual,record⟩ := selected
  choose weight f g fields using fun a ↦ (record a).2.2.2.2
  choose ξ profile using fun a ↦ (fields a).2.2.2.2.2
  refine ⟨scheduled,cover,ξ,?_⟩
  intro offset φ tune live placed v
  have countPaid : cover.countRate ≤ (plan.seed r).primaryCount.coefficient :=
    amount.le.trans enough
  have lossPaid : (cover.loss:ℝ) ≤ ((plan.seed r).primaryCount.loss:ℝ)*τ := by
    rw [← lossEq]
    exact actual.le
  refine ⟨source,primary,amount,actual,countPaid,lossPaid,?_,?_⟩
  · intro a t y body
    have nearby := (record a).2.1
    obtain ⟨budget,re,im,sf,sg,_⟩ := fields a
    rw [source] at nearby sf sg
    exact ⟨(record a).1,nearby,(record a).2.2.1,(record a).2.2.2.1,
      weight a,f a,g a,budget,re,im,sf,sg,profile a⟩
  have chart : returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depth =
      returnedVelocityAtlasBudget ag geometry.window geometry.closed geometry.inside m depth := by
    simp only [atlas,window]
  have written : book.2 0 = sampledPrimarySeedRate (plan.seed r).primaryCount
      (common.mass*common.intensity) common.shape common.frequency
      (returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depth) order := by
    rw [chart]
    exact rate
  have seen := (velocities par).choose_spec site (eligible.trans (le_min_iff.mp both).2)
    own family scheduled cover (fun a ↦ center (room a)) point ξ (plan.seed r).primaryCount
    common.mass common.intensity common.shape common.frequency mass intensity shape countPaid lossPaid
  rw [source,← radius] at seen
  rw [written]
  apply seen
  intro a t width ob O
  have nearby := (record a).2.1
  rw [source] at nearby
  obtain ⟨budget,re,im,_⟩ := fields a
  obtain ⟨start,frequency,slow⟩ := (profile a).1
  exact ⟨(record a).1,nearby,inside (room a),start,frequency,
    weight a,f a,g a,budget.2,re,im,slow⟩

#print axioms HistoryMenu.withPrimaryGate
#print axioms MenuReceipt.primary_gate
#print axioms MenuReceipt.primary_draw

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
