import CriticalEmbedding.Feedback.TaylorVisibleCarrier
import CriticalEmbedding.Feedback.MenuHistoryPlan

/-! # Buying the actual second-stage carrier on one history plan

The sampling losses determine the exponents before the finite requests
are combined. The carrier contributes its own inverse, kernel and twice
the determinant charge to that menu. Once the common book is chosen,
its actual costs fix the entry threshold. Each continued book that
preserves the prefix pays the same request.
-/

noncomputable section
open Set Function Module Metric Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff NNReal Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Installation Endpoint
open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

universe uBank uM uL uTag
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ⊕ℕ)

/-- Only numerical input, specified from the stage and its earlier quotes. -/
structure TaylorCarrierTerms where
  levels : ℕ
  positive : 0 < levels
  comparison : {x : ℝ // 1 ≤ x}
  radius : Pos
  drift : ℝ≥0
  frequency : ℝ≥0
  graph : {x : ℝ // 1 ≤ x}
  row : ℝ≥0
  inverse : ℝ≥0
  immersion : Pos
  jets : ℝ

/-- The carrier charges index zero. The other tags pay the counts,
profiles, movements and errors. -/
def taylorCarrierPrices (Test : Type*) (request : MixedInverseRates)
    (quote : MaterialGridKernelCosts) (det : ℝ) (one : 1 ≤ det) : SamplingPrices Test where
  inverse := fun i => if i = 0 then request else ⟨0,0,0,0,0,0,0,⟨1,zero_lt_one⟩,0⟩
  kernel := fun i => if i = 0 then quote else ⟨0,0,0⟩
  determinant := fun i => if i = 0 then ⟨2*det,mul_pos (by norm_num)
    (zero_lt_one.trans_le one)⟩ else ⟨1,zero_lt_one⟩
  source := 0
  position := 0
  velocity := 0
  second := 0
  movement := fun _ => 0
  comparison := fun _ => 0
  multiplicity := 0
  nodes := 0
  mass := 0
  intensity := 0
  shape := 0
  frequency := 0
  projection := 0
  ordinary := fun _ => 0
  angular := fun _ => 0
  dependence := fun _ => 0
  target := ⟨1,zero_lt_one⟩
  allowance := ⟨1,zero_lt_one⟩

def HistoryMenu.withTaylorCarrier {Tag Test : Type*} (menu : HistoryMenu Tag Test)
    (request : (i : ℕ) → (Fin i → StageQuote) → ℕ → SamplingPrices Test) :
    HistoryMenu (Option Tag) Test :=
  fun i past k tag => match tag with
    | none => request i past k
    | some t => menu i past k t

variable {n k : ℕ} {M : Type uM} {L : Type uL} [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
  (collar : MaterialPhaseCollar atlas win.window)
local notation "X" => CriticalEmbedding.E n
local notation "Cov" => StrongDual ℝ X

/-- At the actual zero-indexed split stage, the source is on the
installed primary register and the exact box and mesh of its spectrum. -/
def TaylorCarrierSupply (stage : ℕ) (terms : TaylorCarrierTerms)
    (plan : SpatialGridPriceBook) (limit : Pos) : Prop :=
  (limit:ℝ) ≤ fundedCap (q:=k) tensor dual basis atlas win collar plan stage ∧
    let par := samplingAt (q:=k) tensor dual basis atlas win plan stage
    let J := quarticFeedbackSourceOrder (samplingGrade stage) (nativeGridFeedbackDepth n stage) 0
    let rates := plan.inverse stage
    let kernel := plan.kernel stage
    let cost := plan.seed stage
    let levels := terms.levels
    let A := (terms.comparison:ℝ)
    let ε := (terms.radius:ℝ)
    let fee := (terms.drift:ℝ)
    let value := (terms.frequency:ℝ)
    let graph := (terms.graph:ℝ)
    let row := (terms.row:ℝ)
    let inverse := (terms.inverse:ℝ)
    let α := (terms.immersion:ℝ)
    let feeG := terms.jets
    ∀ base : MixedPhysicalSite Reg L n M, base.atlas = atlas → base.window = win.window →
    base.amplitude ≤ (limit:ℝ) →
    (∀ (i j : L) (p y : M),
      p ∈ base.window j → p ∈ base.window i → y ∈ (base.chart i).source →
      (base.scale:ℝ)*dist (base.chart i y) (base.chart i p) ≤ ε →
      y ∈ (base.chart j).source ∧
        dist (base.chart j y) (base.chart j p) ≤ A*dist (base.chart i y) (base.chart i p)) →
    let h := base.amplitude
    let e := blockExponent stage
    let halo := ((A+1)*2)*h^(e/2-par.β)
    let ref := h^(e+2*par.β)
    ∀ u : Pos, (u:ℝ) = 33*h^(e/2-e/640)/128 →
    ∀ (family : Fin levels → PhysicalBand n M)
      (s : Fin levels → ℝ) {Bank : Fin levels → Type uBank} [∀ t, Fintype (Bank t)]
      (slot : ∀ t, Fin (family t).count ↪ Bank t),
    let Key := Σ t, Bank t
    let idx := historyRetainedIndex family slot
    let width := fun a : Key => bandWidth par levels h (a.1.val+1)
    let U := total family s
    ∀ (owner : Key → L) (center point : Key → X) (active : Key → Set X)
      (pencil : Key → Cov → Matrix (Fin n) (Fin n) ℝ) (draw : Key → X → Cov),
    let zone := historyVisibleZone base.chart owner point active halo
    let chart := fun a => base.chart (owner a)
    let frozen := fun a b =>
      let cross := ((chart b) : M → X) ∘ ((chart a).symm : X → M)
      (draw b (cross (point a))).comp (fderiv ℝ cross (point a))
    (∀ a, closedBall (center a) (8*(u:ℝ)) ⊆ active a) →
    (∀ a, closedBall (center a) (8*(u:ℝ)) ⊆
      (chart a).target ∩ (chart a).symm ⁻¹' base.window (owner a)) →
    (∀ t j, (family t).wavelength j = (bandWidth par levels h (t.val+1))^2) →
    (∀ full : Key →₀ ℤ, 2 ≤ full.support.card → (∑ a ∈ full.support, |(full a:ℝ)|) ≤ 4 →
      (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) →
      ∃ a ∈ full.support,
        let coeff := fun b : Key => (full b:ℝ)*(ref/(width b)^2)
        (∀ b ∈ full.support, 0 < ref ∧ ref ≤ (width b)^2 ∧
          h^(2*par.β) ≤ |coeff b| ∧ |coeff b| ≤ 4) ∧
        h^par.detLoss < |(pencil a (∑ b ∈ full.support, coeff b • frozen a b)).det|) →
    let src := fun j => owner (idx j)
    let letter := fun j => draw (idx j) (point (idx j))
    let offset := fun j => -(letter j (point (idx j)))
    let φ := historyPad (fun j =>
      (collar.affine base.center base.scale (src j) (letter j) (offset j)).phase) 0
    let tune := historyPad (wave family) 1
    let site := base.withMaterialPhases φ tune
    ∀ cover : MixedPrimaryCover site U,
    (∀ j, let a := idx j
      point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4*(u:ℝ)) ∧
      (∀ x ∈ (site.chart (cover.source j)).symm '' cover.body j,
        x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ width a*(2/h^par.β)) ∧
      ∀ p ∈ closedBall (center a) (8*(u:ℝ)), ‖draw a p‖ ≤ value ∧
        ‖letter j - draw a p‖ ≤ (fee/(u:ℝ))*dist (point a) p) →
    ∀ {order Q : ℕ}, J ≤ order → J ≤ Q →
    ∀ (N : ∀ a, NormalMeanChart S k base.reference (chart a) base.σ)
      (metric : S ≃L[ℝ] StrongDual ℝ S) (domain : Key → Set X),
    (∀ a, (N a).stress = tensor ∧
      PurchasedNormalRowBounds (N a) metric order (domain a) (128*(u:ℝ)) row inverse ∧
      closedBall (center a) (8*(u:ℝ)) ⊆ domain a ∧ domain a ⊆ (N a).domain) →
    (∀ j, let a := idx j
      ∃ old : ((N a).row (point a)).ker ≃ₗᵢ[ℝ] X, ∀ ξ : Cov,
        |(pencil a ξ).det| ≤ graph*|(materialGridCenterMatrix tensor dual basis
          ((N a).row (point a)) old ξ).det|) →
    (∀ o : L, let G := site.G ∘ ((site.chart o).symm : X → M)
      (∀ z ∈ site.obs o, ∀ w : X, α^2*‖w‖^2 ≤ ‖fderiv ℝ G z w‖^2) ∧
      (∀ j ≤ Q, ∀ z ∈ site.obs o, (Real.sqrt ref)^j*‖iteratedFDeriv ℝ (j+1) G z‖ ≤ feeG)) →
    ∀ (origins : L → X) (mesh : Pos), (mesh:ℝ) = Real.sqrt (h^e) →
    ∀ (box : Finset (Fin n → ℤ))
      (enough : ∀ j x, x ∈ tsupport (site.atlas.part j) →
        gridCardinalStencil (nativeChart (site.chart j) (origins j) mesh x) ⊆ box),
    let G := historyMixedSpectrum site origins mesh box enough U U U 0 cover (by simp) (by simp)
    let cell := mixedGridCell G.labels
    let key := mixedGridLabel G.labels
    let own := fun a => G.origin (cell a)
    let atCell := fun a => nativeGridCenter (origins (own a)) mesh (cell a).val.2
    let fine := e+2*par.β
    (mesh:ℝ) ≤ 1 ∧ Real.sqrt (site.amplitude^fine) ≤ mesh ∧
    2*materialGridRadius n mesh ≤ site.atlas.radius ∧
    (∀ Δ : ℝ, site.amplitude^par.detLoss ≤ (commonMaterialDeterminantPrice cost.determinant:ℝ)*Δ →
      materialGridRadius n mesh ≤ (commonMaterialSpectralFraction
        (fun j => (kernel j).spectralFraction tensor dual basis (rates j)):ℝ)*Δ) ∧
    ∀ a : Fin G.count, 2 ≤ (key a).support.card →
      closedBall (atCell a) (materialGridRadius n mesh) ⊆ site.obs (own a) →
      ∃ Δ : ℝ, Δ ≤ 1 ∧ site.amplitude^par.detLoss ≤ (cost.det 0:ℝ)*Δ ∧
        Nonempty (MaterialGridCarrierSource (q:=k) site tensor dual basis (rates 0) (kernel 0)
          J (own a) (key a) (atCell a) (materialGridRadius n mesh) fine Δ)

variable {Test : Type*} [Fintype Test]

/-- This form also applies when additional tags surround the carrier
request. The mode and the charge use the very same common book. -/
theorem history_carrier_tariff (carried : ∀ i, tsupport (atlas.part i) ⊆ win.window i)
    (loss : ℕ → SamplingLosses Test) (stage : ℕ) (terms : TaylorCarrierTerms) :
    ∃ ρ : SamplingPrices Test,
    ∀ {orders : ℕ → SamplingOrders} {price : ℕ → SamplingPrices Test}
      {minimum : ℕ → ℝ} {raw : ℕ → Pos} {metric : Pos} (plan : SpatialGridPriceBook),
    ModeEntry (q:=k) tensor dual basis atlas win collar orders loss price minimum raw metric stage plan →
    ChargedSamplingPrice (q:=k) tensor dual basis atlas win collar
      (orders stage) (loss stage) stage plan ρ →
    ∃ limit : Pos, TaylorCarrierSupply.{uBank,uM,uL} (k:=k)
      tensor dual basis atlas win collar stage terms plan limit := by
  let par := earlySampling (q:=k) tensor dual basis atlas win stage (loss stage)
  let J := quarticFeedbackSourceOrder (samplingGrade stage) (nativeGridFeedbackDepth n stage) 0
  have jp : 1 ≤ J := by unfold J quarticFeedbackSourceOrder; omega
  obtain ⟨request,quote,_,det,one,source⟩ := history_visible_carrier_paid (k:=k)
    tensor dual basis atlas win carried collar par terms.positive J jp (feeG:=terms.jets)
    terms.comparison.property terms.radius.property terms.drift.property terms.frequency.property
    terms.graph.property terms.row.property terms.inverse.property terms.immersion.property
  refine ⟨taylorCarrierPrices Test request quote det one,?_⟩
  intro orders price minimum raw metric plan accepted charged
  have fixed : samplingAt (q:=k) tensor dual basis atlas win plan stage = par :=
    (ModeEntry.elected_prices (q:=k) tensor dual basis atlas win collar accepted).2.2.2
  obtain ⟨_,cp,_,_,_,_,_,_,fees,pays,_⟩ := charged
  obtain ⟨pay,_,angles,slope,hess⟩ := pays 0
  have amount : 2*det ≤ ((plan.seed stage).det 0:ℝ) := (fees 0).2.2
  obtain ⟨limit,actual⟩ := source (plan.inverse stage) (plan.kernel stage) (plan.seed stage) 0
    pay angles slope hess amount
  refine ⟨⟨_,lt_min cp limit.property⟩,?_⟩
  unfold TaylorCarrierSupply
  refine ⟨min_le_left _ _,?_⟩
  rw [fixed]
  intro par' order rates kernel cost levels A ε fee value graph row inverse α feeG
    base same aligned small compare h e halo ref u scale family s Bank finite slot
    Key idx width U owner center point active pencil draw zone chart frozen room fits scheduled
    tests src letter offset φ tune site cover held high Q first second N metric' domain rows frames mapPrice
  exact actual base same aligned (small.trans (min_le_right _ _)) compare u scale family s slot
    owner center point active pencil draw room fits scheduled tests cover held first second
    N metric' domain rows frames mapPrice U U (by simp) (by simp)

/-- Choose one genuine book for an arbitrary earlier menu and all its
carrier requests. The same elected index works on every continuation
agreeing through this stage. -/
theorem exists_history_carrier_menu
    (carried : ∀ i, tsupport (atlas.part i) ⊆ win.window i)
    (loss : ℕ → SamplingLosses Test) (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos) :
    ∃ orders : ℕ → SamplingOrders,
    ∀ {Tag : Type uTag} [Fintype Tag] (menu : HistoryMenu Tag Test)
      (terms : (i : ℕ) → (Fin i → StageQuote) → ℕ → TaylorCarrierTerms)
      (required : HistoryFloor),
    ∃ request : (i : ℕ) → (Fin i → StageQuote) → ℕ → SamplingPrices Test,
    let full := HistoryMenu.withTaylorCarrier menu request
    let allowed := QuotedModeEntry (q:=k) tensor dual basis atlas win collar orders loss minimum raw metric
    let paid := HistoryModeEntry (q:=k) tensor dual basis atlas win collar orders loss minimum raw metric
      (HistoryMenu.tariff full) required
    let receipt := MenuReceipt (q:=k) tensor dual basis atlas win collar orders loss minimum raw metric
      full required
    ∃ plan : SpatialGridPriceBook, plan.InitialMeanPaid ∧ (∀ i, allowed i plan) ∧
      (∀ i, paid i plan) ∧ ∃ index : ℕ → ℕ, (∀ i, receipt i (index i) plan) ∧
      ∀ i (other : SpatialGridPriceBook), (∀ t ≤ i, other.AgreesAt plan t) →
        let past := other.quoteHistory i
        receipt i (index i) other ∧
          (∀ t, ChargedSamplingPrice (q:=k) tensor dual basis atlas win collar
            (orders i) (loss i) i other (menu i past (index i) t)) ∧
          ∃ limit : Pos, TaylorCarrierSupply.{uBank,uM,uL} (k:=k)
            tensor dual basis atlas win collar i (terms i past (index i)) other limit := by
  obtain ⟨orders,buy⟩ := exists_menu_history_plan (q:=k) tensor dual basis atlas win collar
    loss minimum raw metric
  refine ⟨orders,?_⟩
  intro Tag finite menu terms required
  let price := fun (i : ℕ) (past : Fin i → StageQuote) (a : ℕ) =>
    history_carrier_tariff (k:=k) tensor dual basis atlas win collar carried loss i (terms i past a)
  let request := fun (i : ℕ) (past : Fin i → StageQuote) (a : ℕ) => (price i past a).choose
  refine ⟨request,?_⟩
  intro full allowed paid receipt
  obtain ⟨plan,initial,all,funded,index,current,through⟩ := buy full required
  refine ⟨plan,initial,all,funded,index,current,?_⟩
  intro i other agree past
  have accepted := through i other agree
  have charged := accepted.2.2.2.2.2
  exact ⟨accepted,fun t => charged (some t),
    (price i past (index i)).choose_spec other accepted.2.2.1 (charged none)⟩

#print axioms taylorCarrierPrices
#print axioms HistoryMenu.withTaylorCarrier
#print axioms TaylorCarrierSupply
#print axioms history_carrier_tariff
#print axioms exists_history_carrier_menu

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
