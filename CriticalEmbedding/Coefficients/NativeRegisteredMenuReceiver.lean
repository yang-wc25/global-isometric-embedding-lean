import CriticalEmbedding.Feedback.MenuHistoryPlan
import CriticalEmbedding.Convergence.NativeRegisteredOrderedReturns

/-!
# Prices and witnesses for a designated primary on its own grid

The book is fixed before the site. A tag can use a smaller primary
count and a smaller velocity coefficient. Both losses stay unchanged.
The primary and all three returns are assembled at the exact four
movement and comparison prices, with two unit charges at each return.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical ContDiff NNReal BigOperators
open _root_.CriticalEmbedding.Endpoint Installation Convergence Convergence.Smoothing
  Correction.Phase1 Correction.IntegerCarriers Convergence.RegisteredGridSpectrum
  SpatialGridPriceBook

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n q : ℕ} {L S J V M : Type*}
  [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- The first coefficient buys the unit primary even for a zero tariff. -/
def registeredMenuMove (book:SpatialGridPriceBook) (r:ℕ) : Fin 4 → ℝ≥0 :=
  Fin.cases (max 1 (book.primaryK r)) (fun k ↦ (book.seed r).meanMovement k + 2)

def registeredMenuError (book:SpatialGridPriceBook) (r:ℕ) : Fin 4 → ℝ≥0 :=
  Fin.cases (max 1 (book.primaryFee r)) (fun k ↦ (book.seed r).meanError k + 2)

/-- The support partition and both subsequent observation widths belong
to this choice of stencil. The same primary is used in all the grids. -/
def registeredTaggedReceiver {Test:Type*} [Fintype Test]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (book : SpatialGridPriceBook) (r : ℕ) (base : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (packet : Fin 3 → ℝ≥0) (owner : Fin 2 → ℝ≥0) (gap : Fin 3 → Pos)
    (loss : SamplingLosses Test) (price : SamplingPrices Test) : Prop :=
    let site := base.withMaterialPhases phase wave
    let geo : MixedPriceGeometry base.atlas := ⟨base.window,base.closed,base.inside⟩
    let anchor := sampledSeed base.atlas geo r loss price
    let par := earlySampling (q:=q) j dual basis base.atlas geo r loss
    let mesh : Pos := ⟨Real.sqrt (base.amplitude^blockExponent r),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos base.positive _)⟩
    ∀ (origins : L → X) (box : Finset (Fin n → ℤ))
      (stencil : ∀ a z, z ∈ tsupport (base.atlas.part a) →
        gridCardinalStencil (nativeChart (base.chart a) (origins a) mesh z) ⊆ box),
    let cuts := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
    let part := physicalGridPartition base.atlas base.center base.scale origins mesh box stencil
    ∀ (sub : ∀ t, tsupport (part t) ⊆ (base.chart t.val.1).source)
      (P : PrimaryFeedbackComponents site (samplingGrade r) 1 1)
      (cover : MixedPrimaryCover site P.selected),
      P.selected.weight.mean = 0 →
      cover.countRate ≤ anchor.primaryCount.coefficient →
      (cover.loss:ℝ) ≤ (anchor.primaryCount.loss:ℝ)*(par.β+par.η) →
      (∀ k : Fin 3, ∀ y : ℝ, y = blockExponent r ∨ y = blockExponent r+2*par.β →
        let width : Pos := ⟨Real.sqrt (base.amplitude^y),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos base.positive _)⟩
        ∀ a, ∀ z ∈ base.obs a, site.observedVelocityWindow P.selected a
          (quarticFeedbackSourceOrder (samplingGrade r) (nativeGridFeedbackDepth n r) k)
          width anchor.primary (par.β+par.η) 0 z) →
      registeredRoomPalettes base phase wave cover (fun t : ↥cuts ↦ t.val.1) part sub
        (fun t ↦ registeredWideWindow base origins mesh t.val.1 t.val.2) →
      registeredMissingReadingsOn (q:=q) j dual basis base phase wave r (samplingGrade r)
        (book.seed r) (book.inverse r) (book.kernel r) origins mesh (fun t : ↥cuts ↦ t.val.2)
        cover (fun t ↦ t.val.1) part sub true packet owner gap

local notation:max "returned" site:arg book:arg r:arg k:arg U:arg W:arg Z:arg out:arg =>
  (QuarticComponentSolve (site).chart (site).obs (k:Fin 3).succ
    (mixedLowerForcing (site).demand (U).weight (W).weight (Z).weight k)
    (site).reference (samplingGrade r) (Real.sqrt (site).amplitude) (site).σ (site).amplitude (site).δ
    ((((book).seed r).meanMovement k:ℝ)+2)
    ((((book).seed r).meanError k:ℝ)+2) {(out).weight})

/-- Singleton witnesses recombine without changing any previous field. -/
theorem registered_feedback_on_book
    (book:SpatialGridPriceBook) (r:ℕ) (base:MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (phase:(ℕ ⊕ ℕ) → M → ℝ) (wave:(ℕ ⊕ ℕ) → ℝ)
    (P:PrimaryFeedbackComponents (base.withMaterialPhases phase wave) (samplingGrade r) 1 1)
    (W₂ W₃ W₄:Weight)
    (two:returned base book r 0 P.selected P.selected P.selected W₂)
    (three:returned base book r 1 P.selected W₂ P.selected W₃)
    (four:returned base book r 2 P.selected W₂ W₃ W₄) :
    ∃ parts : FeedbackComponentWeights base (samplingGrade r)
        (registeredMenuMove book r) (registeredMenuError book r),
      parts.weights = ![P.selected.weight,W₂.weight,W₃.weight,W₄.weight] := by
  have width : 0 ≤ base.δ := Real.rpow_nonneg base.positive.le _
  have firstK : (1:ℝ) ≤ registeredMenuMove book r 0 := by
    change (1:ℝ) ≤ ((max 1 (book.primaryK r) : ℝ≥0):ℝ)
    exact_mod_cast (le_max_left (1:ℝ≥0) (book.primaryK r))
  have firstE : (1:ℝ) ≤ registeredMenuError book r 0 := by
    change (1:ℝ) ≤ ((max 1 (book.primaryFee r) : ℝ≥0):ℝ)
    exact_mod_cast (le_max_left (1:ℝ≥0) (book.primaryFee r))
  have km (k:Fin 3) : ((book.seed r).meanMovement k:ℝ)+2 ≤ registeredMenuMove book r k.succ := by
    change _ ≤ (((book.seed r).meanMovement k+2 : ℝ≥0):ℝ)
    simp
  have ke (k:Fin 3) : ((book.seed r).meanError k:ℝ)+2 ≤ registeredMenuError book r k.succ := by
    change _ ≤ (((book.seed r).meanError k+2 : ℝ≥0):ℝ)
    simp
  apply feedbackComponents_of_fixed_weights
  intro k
  fin_cases k
  · exact quarticComponentSolve_retain_field P.componentSolve le_rfl base.positive.le width firstK firstE rfl
  · exact quarticComponentSolve_retain_field two le_rfl base.positive.le width (km 0) (ke 0) rfl
  · exact quarticComponentSolve_retain_field three le_rfl base.positive.le width (km 1) (ke 1) rfl
  · exact quarticComponentSolve_retain_field four le_rfl base.positive.le width (km 2) (ke 2) rfl

variable {Test : Type*} [Fintype Test]

/-- Enlarging the menu increases the count and velocity coefficients.
Neither exponent depends on the tag or the cofinal reserve. -/
theorem registered_tag_coefficients
    (ag:BufferedScalarAtlas L n M) (geo:MixedPriceGeometry ag) (r:ℕ)
    (loss:SamplingLosses Test) {tag price:SamplingPrices Test} (pays:tag.CoveredBy price) :
    let a := sampledSeed ag geo r loss tag
    let b := sampledSeed ag geo r loss price
    a.primaryCount.coefficient ≤ b.primaryCount.coefficient ∧
    a.primaryCount.loss = b.primaryCount.loss ∧
    a.primary.coefficient ≤ b.primary.coefficient ∧ a.primary.loss = b.primary.loss := by
  intro a b
  let g := quarticFeedbackOrder (samplingGrade r) (nativeGridFeedbackDepth n r)
  let chart := returnedVelocityAtlasBudget ag geo.window geo.closed geo.inside
    (samplingGrade r) (nativeGridFeedbackDepth n r)
  have tags := Nat.mul_le_mul pays.multiplicity pays.nodes
  have count : a.primaryCount.coefficient ≤ b.primaryCount.coefficient := by
    change ((tag.multiplicity*tag.nodes:ℕ):ℝ≥0)*(2*2+5)^n ≤
      ((price.multiplicity*price.nodes:ℕ):ℝ≥0)*(2*2+5)^n
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr tags) bot_le
  refine ⟨count,rfl,?_,rfl⟩
  let atom := fun p:SamplingPrices Test ↦
    p.mass*p.intensity*p.shape*(1+(2:ℝ≥0)^g*p.frequency)
  have mass := mul_le_mul pays.mass pays.intensity bot_le bot_le
  have profile := mul_le_mul mass pays.shape bot_le bot_le
  have phase : 1+(2:ℝ≥0)^g*tag.frequency ≤ 1+(2:ℝ≥0)^g*price.frequency :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left pays.frequency bot_le)
  have coefficient : atom tag ≤ atom price := mul_le_mul profile phase bot_le bot_le
  change a.primaryCount.coefficient*(chart*atom tag) ≤ b.primaryCount.coefficient*(chart*atom price)
  exact mul_le_mul count (mul_le_mul_of_nonneg_left coefficient bot_le) bot_le bot_le

/-- Keep the original carrier table and fees, changing only their upper bound. -/
theorem registered_window_on_book
    (site:MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (W:Weight) (i:L) (N:ℕ) (width:Pos)
    {a b:ForcingSeedRate} (coeff:a.coefficient ≤ b.coefficient) (same:a.loss=b.loss)
    (τ:ℝ) (z:X) (seen:site.observedVelocityWindow W i N width a τ 0 z) :
    site.observedVelocityWindow W i N width b τ 0 z := by
  obtain ⟨O,fees,openO,hit,target,table,paid⟩ := seen
  refine ⟨O,fees,openO,hit,target,table,paid.nonneg,paid.bound.trans ?_⟩
  unfold ForcingSeedRate.value
  rw [same]
  have amount : (a.coefficient:ℝ) ≤ b.coefficient := coeff
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right amount (Real.rpow_nonneg site.positive.le _))
    (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _)

variable (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ V)

section Prepaid

variable (ag:BufferedScalarAtlas L n M) (geo:MixedPriceGeometry ag)
  (collar:MaterialPhaseCollar ag geo.window) (book:SpatialGridPriceBook) (r:ℕ)
  (packet:Fin 3 → ℝ≥0) (owner:Fin 2 → ℝ≥0) (gap:Fin 3 → {t:ℝ // 0<t})

local notation "samplingₘ" => samplingAt (q:=q) j dual basis ag geo book r
local notation "fundedₘ" => fundedCap (q:=q) j dual basis ag geo collar book r
local notation "commonₘ" => commonMaterialGridCap (κ:=ℕ ⊕ ℕ) (q:=q) j dual basis
  (book.inverse r) (book.kernel r) (book.seed r) ag geo r (samplingGrade r)
local notation "chartₘ" => returnedVelocityAtlasBudget ag geo.window geo.closed geo.inside
  (samplingGrade r) (nativeGridFeedbackDepth n r)
local notation:max "packetₘ" i:arg => registeredPacketCap L n (book.seed r).primaryCount (packet i) (gap i)
local notation:max "ownerₘ" i:arg => registeredHarmonicCap L n (book.seed r).primaryCount
  ((chartₘ)*owner i) (samplingₘ).η

/-- The common cap, physical reserve, half allowance, three velocity
limits and two owner gates are intersected before any reached state. -/
def registeredReceiverCap : ℝ :=
  min (fundedₘ) (min (commonₘ) (min (fixedSourceThreshold 1 (samplingₘ).η (1/2))
    (min (min (packetₘ 0) (min (packetₘ 1) (packetₘ 2))) (min (ownerₘ 0) (ownerₘ 1)))))

theorem registered_receiver_cap_spec :
    let cap := registeredReceiverCap (q:=q) j dual basis ag geo collar book r packet owner gap
    0 < cap ∧ ∀ h:ℝ, 0<h → h≤cap →
      h ≤ fundedₘ ∧ h ≤ commonₘ ∧ h^(samplingₘ).η ≤ 1/2 ∧
      (∀ k:Fin 3,h ≤ packetₘ k) ∧ ∀ i:Fin 2,h ≤ ownerₘ i := by
  intro cap
  have fixed := fixedSourceThreshold_spec (zero_le_one : (0:ℝ) ≤ 1)
    (samplingₘ).eta_pos (show (0:ℝ)<1/2 by norm_num)
  have packetPos (k:Fin 3) : 0<packetₘ k := registered_packet_cap_pos L n _ _ _
  have ownerPos (k:Fin 2) : 0<ownerₘ k := registered_harmonic_cap_pos L n _ _ (samplingₘ).eta_pos
  constructor
  · exact lt_min (fundedCap_pos (q:=q) j dual basis ag geo collar book r)
      (lt_min (commonMaterialGridCap_spec (κ:=ℕ ⊕ ℕ) (q:=q) j dual basis
        (book.inverse r) (book.kernel r) (book.seed r) ag geo r (samplingGrade r)).1
        (lt_min fixed.1 (lt_min (lt_min (packetPos 0) (lt_min (packetPos 1) (packetPos 2)))
          (lt_min (ownerPos 0) (ownerPos 1)))))
  intro h positive bound
  dsimp only [cap,registeredReceiverCap] at bound
  obtain ⟨funded,common,small,pack,own⟩ :
      h ≤ fundedₘ ∧ h ≤ commonₘ ∧ h ≤ fixedSourceThreshold 1 (samplingₘ).η (1/2) ∧
      h ≤ min (packetₘ 0) (min (packetₘ 1) (packetₘ 2)) ∧ h ≤ min (ownerₘ 0) (ownerₘ 1) :=
    ⟨(le_min_iff.mp bound).1,(le_min_iff.mp (le_min_iff.mp bound).2).1,
      (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp bound).2).2).1,
      le_min_iff.mp (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp bound).2).2).2⟩
  refine ⟨funded,common,?_,?_,?_⟩
  · simpa only [one_mul,pow_one,mul_one] using
      fixed.2.2 h 1 positive small zero_lt_one le_rfl 1 le_rfl 1 zero_le_one le_rfl
  · intro k
    fin_cases k
    · exact (le_min_iff.mp pack).1
    · exact (le_min_iff.mp (le_min_iff.mp pack).2).1
    · exact (le_min_iff.mp (le_min_iff.mp pack).2).2
  · intro k
    fin_cases k
    · exact (le_min_iff.mp own).1
    · exact (le_min_iff.mp own).2

end Prepaid

variable {Tag:Type*} [Fintype Tag]

/-- The index supplied by the history theorem is used for the actual
tariff. The sampling entry alone may have an unnamed reserve index,
which suffices only for the loss-only parameter identity. -/
theorem registered_menu_tag_price
    (ag:BufferedScalarAtlas L n M) (geo:MixedPriceGeometry ag)
    (collar:MaterialPhaseCollar ag geo.window)
    {orders:ℕ→SamplingOrders} {loss:ℕ→SamplingLosses Test}
    {minimum:ℕ→ℝ} {raw:ℕ→Pos} {metric:Pos}
    {menu:HistoryMenu Tag Test} {required:HistoryFloor}
    {r k:ℕ} {book:SpatialGridPriceBook}
    (receipt:MenuReceipt (q:=q) j dual basis ag geo collar orders loss minimum raw metric
      menu required r k book) (positive:1≤minimum r) (tag:Tag) :
    let price := menu r (book.quoteHistory r) k tag
    let anchor := sampledSeed ag geo r (loss r) price
    let actual := book.seed r
    samplingAt (q:=q) j dual basis ag geo book r =
        earlySampling (q:=q) j dual basis ag geo r (loss r) ∧
      anchor.primaryCount.coefficient ≤ actual.primaryCount.coefficient ∧
      anchor.primaryCount.loss = actual.primaryCount.loss ∧
      anchor.primary.coefficient ≤ actual.primary.coefficient ∧
      anchor.primary.loss = actual.primary.loss ∧
      (actual.mean 0).loss = 0 ∧
      (∀ l:Fin 2,1 ≤ (actual.mean l).coefficient) ∧
      PaidModes (q:=q) j dual basis ag geo r (samplingGrade r) (book.inverse r) actual
        (fundedCap (q:=q) j dual basis ag geo collar book r) ∧
      ChargedSamplingPrice (q:=q) j dual basis ag geo collar (orders r) (loss r) r book price := by
  intro price anchor actual
  obtain ⟨large,_,mode,installed,reserve,paid⟩ := receipt
  have pars : samplingAt (q:=q) j dual basis ag geo book r =
      earlySampling (q:=q) j dual basis ag geo r (loss r) := by
    obtain ⟨k',_,_,_,_,seed,inv,_⟩ := mode.1
    unfold samplingAt
    rw [seed,inv]
    exact earlySampling_eq (q:=q) j dual basis ag geo r (loss r) _
  have covered := (HistoryMenu.pays menu r (book.quoteHistory r) k tag).reserve
    n r k (raw r) metric
  have card := registered_tag_coefficients ag geo r (loss r) covered
  rw [← installed] at card
  have free : ((book.seed r).mean 0).loss = 0 := by rw [installed]; rfl
  have reserveOne : (1:ℝ≥0) ≤ k := by exact_mod_cast (positive.trans large)
  exact ⟨pars,card.1,card.2.1,card.2.2.1,card.2.2.2,free,
    fun i ↦ reserveOne.trans (reserve.2.2.2.1 i),mode.2,paid tag⟩

/-- Every numerical payment is made on the same base. In particular
the failure of a four-component solve rules out all three successful
returns at the selected primary and exactly this price. -/
theorem registered_tagged_receiver_of_failure
    (book:SpatialGridPriceBook) (r:ℕ) (base:MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (phase:(ℕ ⊕ ℕ) → M → ℝ) (wave:(ℕ ⊕ ℕ) → ℝ)
    (packet:Fin 3 → ℝ≥0) (owner:Fin 2 → ℝ≥0) (gap:Fin 3 → Pos)
    (collar:MaterialPhaseCollar base.atlas base.window)
    {orders:ℕ→SamplingOrders} {loss:ℕ→SamplingLosses Test}
    {minimum:ℕ→ℝ} {raw:ℕ→Pos} {metric:Pos}
    {menu:HistoryMenu Tag Test} {required:HistoryFloor} {k:ℕ}
    {blocks:ℕ→TransferBlock}
    {g:ContMDiffRiemannianMetric 𝓘(ℝ,X) ∞ X (TangentSpace 𝓘(ℝ,X) : M→Type _)}
    {Fstar:M→CriticalEmbedding.E (criticalDim n)} {σ:ℝ} {state:PhysicalIterationState (n:=n) (M:=M)}
    (std:PhysicalIterationStandard base.atlas base.center base.scale base.smallScale blocks g Fstar σ r state)
    (same:base.amplitude=state.amplitude) (exp:(blocks r).ε=blockExponent r/2048)
    (carry:∀ i,tsupport (base.atlas.part i) ⊆ base.window i)
    (positive:1≤minimum r) :
    let geo : MixedPriceGeometry base.atlas := ⟨base.window,base.closed,base.inside⟩
    let pars := samplingAt (q:=q) j dual basis base.atlas geo book r
    MenuReceipt (q:=q) j dual basis base.atlas geo collar orders loss minimum raw metric
      menu required r k book →
    base.exponent = blockExponent r + 2*pars.β →
    base.amplitude ≤ registeredReceiverCap (q:=q) j dual basis base.atlas geo collar book r packet owner gap →
    ¬ Nonempty (FeedbackComponentWeights base (samplingGrade r)
        (registeredMenuMove book r) (registeredMenuError book r)) →
    ∀ tag:Tag,registeredTaggedReceiver (q:=q) j dual basis book r base phase wave
      packet owner gap (loss r) (menu r (book.quoteHistory r) k tag) := by
  intro geo pars receipt width entered failed tag
  obtain ⟨atEarly,countPaid,countLoss,velPaid,velLoss,meanFree,floorPaid,modes,_⟩ :=
    registered_menu_tag_price (q:=q) j dual basis base.atlas geo collar receipt positive tag
  obtain ⟨funded,common,half,tiny,short⟩ :=
    (registered_receiver_cap_spec (q:=q) j dual basis base.atlas geo collar book r
      packet owner gap).2 base.amplitude base.positive entered
  unfold registeredTaggedReceiver
  intro site geometry anchor early mesh origins box stencil cuts part sub P cover _ count lossPaid velocity palettes
  have parsEq : pars = early := atEarly
  have many : cover.countRate ≤ (book.seed r).primaryCount.coefficient := count.trans countPaid
  have low : (cover.loss:ℝ) ≤ ((book.seed r).primaryCount.loss:ℝ)*(pars.β+pars.η) := by
    rw [parsEq,← countLoss]
    exact lossPaid
  have modePaid (i:Fin 3) := (modes site rfl rfl funded i cover.countRate cover.loss many low).1
  have primary (i:Fin 3) :
      registeredLowerWindow (q:=q) j dual basis base phase wave r (samplingGrade r)
        (book.seed r) (book.inverse r) P.selected 0 i := by
    intro a y band z hz
    change y=blockExponent r ∨ y=blockExponent r+2*pars.β at band
    rw [parsEq] at band
    let meshY : Pos := ⟨Real.sqrt (base.amplitude^y),Real.sqrt_pos.mpr
      (Real.rpow_pos_of_pos base.positive _)⟩
    change site.observedVelocityWindow P.selected a
      (quarticFeedbackSourceOrder (samplingGrade r) (nativeGridFeedbackDepth n r) i)
      meshY (book.seed r).primary (pars.β+pars.η) 0 z
    rw [parsEq]
    exact registered_window_on_book site P.selected a _ meshY velPaid velLoss _ z
      (velocity i y band a z hz)
  have noChain : ¬∃ W₂ W₃ W₄:Weight,
      returned base book r 0 P.selected P.selected P.selected W₂ ∧
      returned base book r 1 P.selected W₂ P.selected W₃ ∧
      returned base book r 2 P.selected W₂ W₃ W₄ := by
    rintro ⟨W₂,W₃,W₄,two,three,four⟩
    obtain ⟨parts,_⟩ := registered_feedback_on_book book r base phase wave P W₂ W₃ W₄ two three four
    exact failed ⟨parts⟩
  have received := registered_receiver_failures (q:=q) j dual basis base phase wave r
    (samplingGrade r) (book.seed r) (book.inverse r) (book.kernel r) cover true std same exp carry
    many low modePaid common width half primary packet owner gap tiny meanFree
    (fun i ↦ ⟨floorPaid i,short i⟩) noChain
  exact received.1 origins box stencil sub palettes

#print axioms registeredMenuMove
#print axioms registeredMenuError
#print axioms registeredTaggedReceiver
#print axioms registered_feedback_on_book
#print axioms registered_tag_coefficients
#print axioms registered_window_on_book
#print axioms registeredReceiverCap
#print axioms registered_receiver_cap_spec
#print axioms registered_menu_tag_price
#print axioms registered_tagged_receiver_of_failure

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
