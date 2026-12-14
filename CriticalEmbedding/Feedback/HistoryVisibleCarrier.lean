import CriticalEmbedding.Feedback.HistoryGridCarrier
import CriticalEmbedding.Feedback.HistorySelectedSource

/-! # The measured mixed carrier on the original register

The finite list of retained labels can change with the target tensor.
The numerical purchase and the original angular test precede this
list. Each selected word is read at its own retained anchor, with
the exact same signed covector in the chart estimate and the test.
-/

noncomputable section
open Set Function Module Metric Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff NNReal Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Installation Endpoint
open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand
set_option backward.isDefEq.respectTransparency false

variable {n k stage levels : ℕ} {M L : Type*} [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Cov" => StrongDual ℝ X
local notation "Reg" => (ℕ⊕ℕ)

theorem history_affine_pad {N : ℕ}
    (base : MixedPhysicalSite Reg L n M)
    {atlas : BufferedScalarAtlas L n M} {window : L → Set M}
    (collar : MaterialPhaseCollar atlas window)
    (owner : Fin N → L) (ξ : Fin N → Cov) (offset : Fin N → ℝ) (o : L) :
    let phase := historyPad (fun j =>
      (collar.affine base.center base.scale (owner j) (ξ j) (offset j)).phase) 0
    phase = fun a => (collar.affine base.center base.scale (historyPad owner o a)
        (historyPad ξ 0 a) (historyPad offset 0 a)).phase := by
  intro phase
  have zero (a) : (collar.affine base.center base.scale a 0 0).phase = 0 := by
    funext x
    change (0:ℝ) + 0 = 0
    exact add_zero _
  funext a
  cases a with
  | inl i =>
    by_cases hi : i < N
    · have read (j : Fin N) : phase (Sum.inl j.val) =
          (collar.affine base.center base.scale (historyPad owner o (Sum.inl j.val))
            (historyPad ξ 0 (Sum.inl j.val)) (historyPad offset 0 (Sum.inl j.val))).phase := by
        unfold phase
        rw [history_pad_read,history_pad_read,history_pad_read,history_pad_read]
      exact read ⟨i,hi⟩
    · unfold phase
      rw [history_pad_unused _ _ hi,history_pad_unused owner o hi,history_pad_unused ξ 0 hi,
        history_pad_unused offset 0 hi,zero]
  | inr i => exact (zero o).symm

#print axioms history_affine_pad

theorem history_visible_carrier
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
    ∃ rates : MixedInverseRates, ∃ kernel : MaterialGridKernelCosts,
    MaterialGridKernelCosts.rates basis rates = rates ∧
    ∃ det : ℝ, 1 ≤ det ∧ ∃ limit : Pos,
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
    ∀ (V Z : MixedPhysicalWeight Reg n M) (i : Fin 3),
    (1 ≤ i.val → site.uses V (site.forcing U U U 0)) →
    (2 ≤ i.val → site.uses Z (site.forcing U V U 1)) →
    ∀ (origins : L → X) (mesh : Pos), (mesh:ℝ) = Real.sqrt (h^e) →
    ∀ (o : L) (cell : Fin n → ℤ),
    let ob := site.chart o
    let z := nativeGridCenter (origins o) mesh cell
    let ball₀ := closedBall z (materialGridRadius n mesh)
    let mask := physicalGridSourceBody site.atlas site.center site.scale origins mesh o cell
    let palette := fourierCellPrimaryPalette site U cover o (nativeGridPaletteWindow site origins mesh o cell)
    let level := historyPad (fun j => (idx j).1.val+1) 0
    ball₀ ⊆ site.obs o →
    ∀ l ∈ selectedReturnWordSet palette (i.val+2) mask (site.forcing U V Z i o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q:=k) site tensor dual basis rates kernel J o l z
        (materialGridRadius n mesh) (e+2*par.β) (materialCenterReserve h par.detLoss det)) := by
  obtain ⟨B,bp,T,tp,first,observe⟩ := history_selected_source (J:=Fin n)
    atlas win.window win.closed win.inside carried collar par big ep fnn vn
  let drift := historyDriftFee A B T (historyCenterSpan n A) fee value
  have cn := mul_nonneg vn (zero_le_one.trans bp)
  have kn := mul_nonneg cn (zero_le_one.trans tp)
  obtain ⟨rates,kernel,stable,det,one,price⟩ :=
    history_grid_carrier (k:=k) (stage:=stage) (levels:=levels) tensor dual basis atlas win collar
      J jp graph (value*B) (value*B*T) value row inverse α feeG hg cn kn vn rn up ap
  obtain ⟨second,realize⟩ := price par positive A drift big
  refine ⟨rates,kernel,stable,det,one,⟨_,lt_min first.property second.property⟩,?_⟩
  intro base same aligned entered compare h e halo ref reach u scale family s Bank finite slot
    Key idx width U owner center point active pencil draw zone chart frozen room fits scheduled
    tests src letter offset φ tune site cover held order Q high hj N metric domain rows frames mapPrice
    V Z i priorB priorC origins mesh wide o cell ob z ball₀ mask palette level seen l selected many
  have obs := observe base same aligned (entered.trans (min_le_left _ _)) compare u scale positive
    family s slot owner center point active pencil draw room fits scheduled tests cover held
    V Z i priorB priorC origins mesh wide o cell seen l selected many
  obtain ⟨short,diameter,mass,labels,j,_,gap,visits,bounds⟩ := obs
  let a := idx j
  obtain ⟨old,charge⟩ := frames j
  have rad : 0 ≤ materialGridRadius n mesh := by
    unfold materialGridRadius
    have := mesh.property
    positivity
  exact realize base same aligned (entered.trans (min_le_right _ _)) u scale short
    (historyPad src o) (historyPad letter 0) (historyPad offset 0) tune φ
    (history_affine_pad base collar src letter offset o)
    o (owner a) l level z (materialGridRadius n mesh) rad diameter seen mass labels high hj
    (N a) metric (domain a) (center a) (point a) (rows a).1 (rows a).2.1 (rows a).2.2.1
    (rows a).2.2.2 (held j).2.1 (fun x hx => (visits x hx).2)
    (mapPrice o).1 (mapPrice o).2 (historyPad (fun k => frozen a (idx k)) 0)
    bounds old _ gap (charge _)

#print axioms history_visible_carrier

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
