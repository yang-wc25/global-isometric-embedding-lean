import CriticalEmbedding.Feedback.TaylorPaidGridCarrier
import CriticalEmbedding.Feedback.HistoryVisibleCarrier
import CriticalEmbedding.Feedback.HistoryMixedSpectrum
import CriticalEmbedding.Feedback.HistoryMixedMesh

/-! # Actual mixed words at the purchased history prices

Fix the sampling parameters before the joint price book. With that book
installed, choose a single threshold for the observer, the enlarged row
prices and the receiving mesh. The finite index comes from the actual
registered spectrum. Each mixed label is tested at the center of its
own cell and uses the normal row of its retained anchor.
-/

noncomputable section
open Set Function Module Metric Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff NNReal Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Installation Endpoint
open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

variable {n k stage levels : ℕ} {M L : Type*} [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Cov" => StrongDual ℝ X
local notation "Reg" => (ℕ⊕ℕ)

theorem history_visible_carrier_paid
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Basis (Fin n) ℝ Cov) (basis : Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (carried : ∀ i, tsupport (atlas.part i) ⊆ win.window i)
    (collar : MaterialPhaseCollar atlas win.window)
    (par : PhysicalFeedbackParameters n stage) (positive : 0 < levels)
    (J : ℕ) (jp : 1 ≤ J)
    {A ε fee value graph row inverse α feeG : ℝ}
    (big : 1 ≤ A) (ep : 0 < ε) (fnn : 0 ≤ fee) (vn : 0 ≤ value)
    (hg : 1 ≤ graph) (rn : 0 ≤ row) (up : 0 ≤ inverse) (ap : 0 < α) :
    ∃ request : MixedInverseRates, ∃ quote : MaterialGridKernelCosts,
    MaterialGridKernelCosts.rates basis request = request ∧
    ∃ det : ℝ, 1 ≤ det ∧
    ∀ (rates : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
      (cost : NativeGridSeedCosts) (i : Fin 3),
    request.PaidBy (rates i) → quote.angles ≤ (kernel i).angles →
    quote.rowSlope ≤ (kernel i).rowSlope → quote.hessian ≤ (kernel i).hessian →
    2*det ≤ (cost.det i:ℝ) →
    ∃ limit : Pos,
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
    let reach := h^(e/2-par.β)
    ∀ u : Pos, (u:ℝ) = 33*h^(e/2-e/640)/128 →
    ∀ (family : Fin levels → PhysicalBand n M)
      (s : Fin levels → ℝ) {Bank : Fin levels → Type*} [∀ t, Fintype (Bank t)]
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
    ∀ (V Z : MixedPhysicalWeight Reg n M)
      (priorB : 1 ≤ i.val → site.uses V (site.forcing U U U 0))
      (priorC : 2 ≤ i.val → site.uses Z (site.forcing U V U 1)),
    ∀ (origins : L → X) (mesh : Pos), (mesh:ℝ) = Real.sqrt (h^e) →
    ∀ (box : Finset (Fin n → ℤ))
      (enough : ∀ j x, x ∈ tsupport (site.atlas.part j) →
        gridCardinalStencil (nativeChart (site.chart j) (origins j) mesh x) ⊆ box),
    let G := historyMixedSpectrum site origins mesh box enough U V Z i cover priorB priorC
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
      ∃ Δ : ℝ, Δ ≤ 1 ∧ site.amplitude^par.detLoss ≤ (cost.det i:ℝ)*Δ ∧
        Nonempty (MaterialGridCarrierSource (q:=k) site tensor dual basis (rates i) (kernel i)
          J (own a) (key a) (atCell a) (materialGridRadius n mesh) fine Δ) := by
  obtain ⟨B,bp,T,tp,first,observe⟩ := history_selected_source (J:=Fin n)
    atlas win.window win.closed win.inside carried collar par big ep fnn vn
  let drift := historyDriftFee A B T (historyCenterSpan n A) fee value
  have cn := mul_nonneg vn (zero_le_one.trans bp)
  have kn := mul_nonneg cn (zero_le_one.trans tp)
  obtain ⟨request,quote,stable,det,one,price⟩ :=
    history_grid_carrier_paid (k:=k) (stage:=stage) (levels:=levels) tensor dual basis atlas win collar
      J jp graph (value*B) (value*B*T) value row inverse α feeG hg cn kn vn rn up ap
  refine ⟨request,quote,stable,det,one,?_⟩
  intro rates kernel cost i pay angles slope hess charged
  obtain ⟨second,realize⟩ := price (rates i) (kernel i) pay angles slope hess par positive A drift big
  let fraction := commonMaterialSpectralFraction
    (fun j => (kernel j).spectralFraction tensor dual basis (rates j))
  let amount := commonMaterialDeterminantPrice cost.determinant
  obtain ⟨third,measure⟩ := history_mixed_mesh par ⟨atlas.radius,atlas.radius_pos⟩ fraction amount
  refine ⟨⟨_,lt_min (lt_min first.property second.property) third.property⟩,?_⟩
  intro base same aligned entered compare h e halo ref reach u scale family s Bank finite slot
    Key idx width U owner center point active pencil draw zone chart frozen room fits scheduled
    tests src letter offset φ tune site cover held order Q high hj N metric domain rows frames mapPrice
    V Z priorB priorC origins mesh wide box enough G cell key own atCell fine
  obtain ⟨small,radius,both,size⟩ :=
    measure h site.positive (entered.trans (min_le_right _ _)) mesh wide
  have left : 2*materialGridRadius n mesh ≤ site.atlas.radius := by
    rw [show site.atlas = atlas from same]
    exact radius
  refine ⟨small,both fine (Or.inr rfl),left,size,?_⟩
  intro b many seen
  have selected : key b ∈ G.labels (cell b) := (mixedGridIndex G.labels b).2.property
  have reserve := materialCenterReserve_spec site.positive site.small
    (show 0 ≤ par.detLoss from add_nonneg par.eta_pos.le
      (mul_nonneg (by positivity) par.beta_pos.le)) one
  have floor := reserve.2.2.1.le.trans (mul_le_mul_of_nonneg_right charged reserve.1.le)
  refine ⟨_,reserve.2.1,floor,?_⟩
  let o := own b
  let l := key b
  let z := atCell b
  let level := historyPad (fun j => (idx j).1.val+1) 0
  have ready : base.amplitude ≤ min (first:ℝ) (second:ℝ) := entered.trans (min_le_left _ _)
  have obs := observe base same aligned (ready.trans (min_le_left _ _)) compare u scale positive
    family s slot owner center point active pencil draw room fits scheduled tests cover held
    V Z i priorB priorC origins mesh wide o (cell b).val.2 seen l selected many
  obtain ⟨short,diameter,mass,labels,j,_,gap,visits,bounds⟩ := obs
  let a := idx j
  obtain ⟨old,charge⟩ := frames j
  have rad : 0 ≤ materialGridRadius n mesh := by
    unfold materialGridRadius
    have := mesh.property
    positivity
  exact realize base same aligned (ready.trans (min_le_right _ _)) u scale short
    (historyPad src o) (historyPad letter 0) (historyPad offset 0) tune φ
    (history_affine_pad base collar src letter offset o)
    o (owner a) l level z (materialGridRadius n mesh) rad diameter seen mass labels high hj
    (N a) metric (domain a) (center a) (point a) (rows a).1 (rows a).2.1 (rows a).2.2.1
    (rows a).2.2.2 (held j).2.1 (fun x hx => (visits x hx).2)
    (mapPrice o).1 (mapPrice o).2 (historyPad (fun k => frozen a (idx k)) 0)
    bounds old _ gap (charge _)

#print axioms history_visible_carrier_paid

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
