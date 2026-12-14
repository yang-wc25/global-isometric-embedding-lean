import CriticalEmbedding.Feedback.HistoryReturnBlanks
import CriticalEmbedding.Feedback.HistoryReturnCarrier

/-! # The mixed unit blanks on the installed spectrum

The observing estimates use precisely the retained injection and
the register of the installed history. The registered split solver
can use the same material on each of its lower orders. Its all-pure
branch requests no mixed spectrum and receives no invented field.
-/

noncomputable section
open Set Function Module Metric Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff NNReal Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Installation Endpoint Correction.IntegerCarriers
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

theorem history_return_many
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
    ∃ det : ℝ, 1 ≤ det ∧
    ∀ cost : NativeGridSeedCosts,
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
    ∀ (V Z : MixedPhysicalWeight Reg n M) (i : Fin 3)
      (priorB : 1 ≤ i.val → V.hasLetterOrder 2)
      (priorC : 2 ≤ i.val → Z.hasLetterOrder 3),
    ∀ (origins : L → X) (mesh : Pos), (mesh:ℝ) = Real.sqrt (h^e) →
    ∀ (box : Finset (Fin n → ℤ))
      (enough : ∀ b x, x ∈ tsupport (site.atlas.part b) →
        gridCardinalStencil (nativeChart (site.chart b) (origins b) mesh x) ⊆ box),
    2*det ≤ (cost.det i:ℝ) →
    let G := historyReturnSpectrum site origins mesh box enough U V Z i cover priorB priorC
    (∀ c, ∀ l ∈ G.palette c, ∃ j : Fin U.weight.count,
      (Sum.inl j.val : Reg) = l ∧ ∀ x ∈ tsupport (G.partition c),
      x ∈ site.window (src j) ∧
      ‖chart (idx j) x-point (idx j)‖ ≤ (mesh:ℝ)*(2/h^par.β)) →
    let Cut := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
    let label := mixedGridLabel G.labels
    let cell := mixedGridCell G.labels
    let own := fun a => G.origin (cell a)
    ∀ {N₀ : ℕ}, N₀ ≤ J →
    (mesh:ℝ) ≤ 1 ∧ (∀ x : ℝ, x = e ∨ x = e+2*par.β → Real.sqrt (h^x) ≤ mesh) ∧
    ((∀ a, (label a).support.card ≤ 1) ∨
      ∃ shape : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg L S X n k, ∀ a, 2 ≤ (label a).support.card →
        let W := mixedGridWord site G.labels G.origin shape a
        rates.buffered.words tensor dual basis ({W.blank with seed := 1} : MixedIntegerWord Reg L S X n k)
          (site.chart (own a)) site.G site.slope h N₀ ∧
        W.domain ∩ tsupport (fun y => G.partition (cell a) ((site.chart (own a)).symm y)) ⊆ W.outerBody ∧
        G.body (cell a) ⊆ W.domain ∧ (site.chart (own a)).symm '' W.outerBody ⊆ site.window (own a) ∧
        W.exponent = e+2*par.β ∧
        h^par.detLoss ≤ (cost.buffered.det i:ℝ)*W.determinant ∧ W.samples = G.body (cell a)) := by
  obtain ⟨rates,kernel,stable,det,one,first,source⟩ := history_return_carrier
    (k:=k) (feeG:=feeG) tensor dual basis atlas win carried collar par positive J jp
      big ep fnn vn hg rn up ap
  refine ⟨rates,kernel,stable,det,one,?_⟩
  intro cost
  obtain ⟨second,words⟩ := history_return_blanks (q:=k) tensor dual basis atlas par rates kernel
    stable cost one
  refine ⟨⟨_,lt_min first.property second.property⟩,?_⟩
  intro base same aligned entered compare h e halo ref u scale family s Bank finite slot
    Key idx width U owner center point active pencil draw zone chart frozen room fits scheduled
    tests src letter offset φ tune site cover held order Q high hj N metric domain rows frames mapPrice
    V Z i priorB priorC origins mesh wide box enough charged G address Cut label cell own N₀ lower
  have lives (o : L) : tsupport (base.atlas.part o) ⊆ base.window o := by
    rw [same,aligned]
    exact carried o
  have observed := source base same aligned (entered.trans (min_le_left _ _)) compare
    u scale family s slot owner center point active pencil draw room fits scheduled tests held
    high hj N metric domain rows frames mapPrice V Z i origins mesh wide
  exact words site same (entered.trans (min_le_right _ _)) lives origins mesh wide box enough
    U V Z i cover priorB priorC charged lower (fun c =>
      observed (G.origin c) c.val.2 (G.palette c) (address c))

#print axioms history_return_many

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
