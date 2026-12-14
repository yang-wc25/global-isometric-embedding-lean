import CriticalEmbedding.Feedback.PhysicalJointOriginal
import CriticalEmbedding.Feedback.PhysicalHistoryPurchase
import CriticalEmbedding.Feedback.HistoryContinuumPurchase
import CriticalEmbedding.Feedback.PhysicalMomentCells

/-! Solve the actual positive rule on the angular tuple fixed by the
joint election. Restore the original Haar mass and place its fields
without a second selection of either nodes or history. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev sharedPurchaseMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev sharedPurchaseMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev sharedPurchaseMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] sharedPurchaseMapNorm sharedPurchaseMapSeminorm sharedPurchaseMapSpace

private abbrev sharedPurchaseMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev sharedPurchaseMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := sharedPurchaseMapNorm A B
  infer_instance

attribute [local instance 2300] sharedPurchaseMapOpNorm sharedPurchaseMapTopology

private abbrev sharedPurchaseDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] sharedPurchaseDualSeminorm

private abbrev sharedPurchaseFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev sharedPurchaseFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] sharedPurchaseFormNorm sharedPurchaseFormSeminorm

private abbrev sharedPurchaseFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] sharedPurchaseFormSpace

universe uAngle uIdx uSheet

namespace SpatialGaussianFamily
variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Cov" => StrongDual ℝ S
open PhysicalAngles CriticalEmbedding.SignedPencils.P04

private theorem joint_restrict_jet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p m : ℕ} {v : Pos} {W : Set X} {f : X → Y} {R : ℝ}
    (h : ForcingJet m v W W f R) (le : p ≤ m) : ForcingJet p v W W f R :=
  ⟨h.smooth,h.smooth.of_le (by simp),h.budget.2.1,fun k hk => h.budget.2.2 k (hk.trans le)⟩

/-- The full local conclusion at a specified price, with the primitive
chart, tensor, Gaussian and joint-node obligations in their original order. -/
def JointHaarEstimate {stage : ℕ} (levels : ℕ) (par : PhysicalFeedbackParameters n stage)
    (q : ℕ) (μ : Measure P) [μ.IsAddHaarMeasure] (Kθ : Set P)
    (c : ℝ) (hc : 0 < c) (J N₀ degree count : ℕ) (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (initial floor R₀ mass angular spatial Rad cost price : ℝ) : Prop :=
    let law₀ := compactMaterialHaar Kθ μ
    let B := max 1 ‖(euclidean P).symm.toContinuousLinearMap‖
    let sampling := J+q+n+1
    let m := max sampling (N₀+3)
    let C := historyPurchaseBase tensor R₀ initial floor
    let fee := historyPurchaseFee tensor degree m count c spatial R₀ mass initial floor hc
    let ratio := historyPurchaseRatio tensor degree m count c spatial R₀ mass initial floor hc
    let source := historySourceRate tensor c spatial hc C R₀ mass
    let densityBill := selectedDensityPrice sampling C R₀ mass (fun j : Fin (degree+1) => fee j.val)
    let bound := max (max 1 densityBill) (max spatial (angular * B^sampling))
    ∀ (idx : Type uIdx) [Fintype idx] (I₀ : Type uSheet) [Fintype I₀]
      (site₀ : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M) (i₀ : idx)
      (k₀ : ℕ) (σ₀ : ℝ) (F₀ : M → CriticalEmbedding.E (criticalDim n))
      (D₀ : NormalMeanChart S k₀ F₀ (site₀.chart i₀) σ₀)
      (A₀ : (z : D₀.domain) → PhysicalMeanCover D₀ z.1 z.2 Kθ),
    ∀ (h : ℝ), 0 < h → h ≤ 1 →
    ∀ (l : Fin levels) (r d v u : Pos),
      (v:ℝ) = bandWidth par levels h l.val →
      (d:ℝ) = bandWidth par levels h (l.val+1) →
      (r:ℝ) ≤ (d:ℝ)*h^par.β →
      33 * h^(blockExponent stage/2-blockExponent stage/640) / 128 ≤ (u:ℝ) →
      (d:ℝ) ≤ v → (v:ℝ) ≤ u → (d:ℝ) ≤ 1 →
    ∀ (G : SpatialGaussianFamily A₀ I₀)
      (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
      (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)),
      G.law₀ = compactMaterialHaar Kθ μ →
      (∀ a, (d:ℝ) ≤ (G.plan a).cap) →
      (v:ℝ) ≤ 1 → (d:ℝ)/(v:ℝ) ≤ ratio →
      Fintype.card I₀ ≤ count → G.law₀.real univ ≤ mass →
      D₀.stress = tensor →
      IsCompact (closure D₀.domain) → closure D₀.domain ⊆ (site₀.chart i₀).target →
      ContDiffOn ℝ ∞ (chartTensorField (site₀.chart i₀) T.val) (site₀.chart i₀).target →
      ForcingJet (m+degree) v D₀.domain D₀.domain (chartTensorField (site₀.chart i₀) T.val) initial →
      (∀ (z : D₀.domain) b, (A₀ z).mask b ≠ 0 → (A₀ z).guard b = 1) →
      (∀ (z : D₀.domain) b, ((A₀ z).guard b)^2 ≤ 1) →
      (∀ (z : D₀.domain) b j, ((A₀ z).menu b).positiveWeight j ∈ Icc floor (count:ℝ)) →
    ∀ ρ ≥ (0:ℝ), ρ ≤ Rad*h^par.β →
    ∀ center : X,
    let χ := flightWindow center u
    let compact := flight_window_compact center u
    D₀.support ⊆ closedBall center (8*(u:ℝ)) →
    closedBall center (16*(u:ℝ)) ⊆ D₀.domain →
    (d:ℝ)*(2/h^par.β) ≤ (u:ℝ) →
    ∀ (mark : ∀ a, Fin (G.menu a).size),
      (∀ a, (G.menu a).size = 1) →
      (∀ a, (G.menu a).cutoff = physicalGroundCutoff n) →
      (∀ a, (G.menu a).coordinate = (groundParameterMenu n c bound hc).coordinate) →
      (∀ a, (G.menu a).grade = fun _ => 0) →
      (∀ a, (G.menu a).multi = fun _ _ => 0) →
      (∀ a, G.radius a d = h^par.β) →
    ∀ (unit : ∀ a, G.Coefficients a unitIntensity) (density : I₀ → ℝ)
      (geo : ∀ a, G.SelectedLabelGeometry a),
      (∀ a, (unit a).buffer = (Prod.snd : ℝ × X → X) ⁻¹' D₀.domain) →
      (∀ a, (unit a).density = fun _ => density a) →
      (∀ a, 0 < density a) → (∀ a, |density a| ≤ mass) →
      (∀ a, closure D₀.domain ⊆ interior (unit a).compactCenters) →
      (∀ a, G.transport a = ContinuousLinearEquiv.refl ℝ _) →
      (∀ a, ForcingJet (m+degree) v D₀.domain D₀.domain (geo a).offset R₀) →
      (∀ a, ForcingJet (m+degree) v D₀.domain D₀.domain (geo a).response R₀) →
    ∀ (Y : I₀ → Type) [∀ a, NormedAddCommGroup (Y a)] [∀ a, NormedSpace ℝ (Y a)]
      [∀ a, FiniteDimensional ℝ (Y a)] [∀ a, MeasurableSpace (Y a)] [∀ a, BorelSpace (Y a)]
      (read : ∀ a, P →L[ℝ] Y a)
      (N : NormalMeanChart S k₀ F₀ (site₀.chart i₀) σ₀)
      (basis : Module.Basis (Fin n) ℝ X) (ξ : ∀ a, X × Y a → StrongDual ℝ X)
      (anchor : ∀ a, X × Y a)
      (field : ∀ a, NativeAngularField N basis (fderiv ℝ N.row) (ξ a) (anchor a))
      (shift : ∀ a, X → Y a) (window : Set X),
      (∀ a, ‖read a‖ ≤ 1) → IsOpen window →
      (∀ a, (unit a).compactCenters ⊆ window) →
      (∀ a, ContDiffOn ℝ ∞ (shift a) window) →
      (∀ a, ∀ x ∈ window, ∀ θ : Kθ,
        (x,shift a x + ρ • read a θ.val) ∈ (field a).guard) →
    let shape := fun a => (field a).physicalShape (shift a);
      (∀ a, ∀ x ∈ (unit a).compactCenters, ∀ θ : Kθ, ∀ d₁ : ℝ,
        (unit a).raw =ᶠ[𝓝 (θ.val,(d₁,x))]
          fun t => nativeSheetEntry (G.menu a).size t.2.1 (shape a t.2.2 (ρ • read a t.1))) →
      (∀ a, ∀ x ∈ (unit a).compactCenters, ∀ θ : Kθ, ∀ t ∈ Icc 0 ρ, ∀ j ≤ sampling,
        ‖iteratedFDeriv ℝ j (shape a x) (t • read a θ.val)‖ ≤ angular) →
      (∀ a, ∀ x ∈ (unit a).compactCenters, ∀ θ : Kθ, ∀ t ∈ Icc 0 ρ, ∀ y : X,
        c*‖y‖^2 ≤ (shape a x (t • read a θ.val)).2.1 y y) →
      (∀ a, WeightedJetBound (m+degree) v {t : P × (ℝ × X) | t.1 ∈ Kθ ∧ t.2.2 ∈ D₀.domain}
        (flightRawShape (mark a) (unit a).raw) spatial) →
    ∀ cut : X → ℝ, ContDiff ℝ ∞ cut → WeightedJetBound (J+1) u univ cut cost →
      (∀ x ∈ D₀.domain, x ∉ D₀.support → cut x = 0) →
      (∀ x, cut x ∈ Icc (0:ℝ) 1) →
    let sites := physicalLatticeSites (tsupport χ) compact r
    ∀ (L : ℕ) (cells : Fin L → Set Kθ), JointMomentCells Kθ law₀ q L cells →
    ∀ node : I₀ → ↥sites → Fin L → Kθ, (∀ a j t, node a j t ∈ cells t) →
    Nonempty (∀ (p : Fin (degree+1)) (a : I₀), G.Coefficients a
      (constructedMeanGrade A₀ (fun z => D₀.readGlobalMeanTensor T z.val) C
        (G.table pol).operator (degree-p.val)).2) ∧
    (∀ j ≤ degree, G.NativeHistoryBound pol T C j m v
      (triangularHistoryPrice degree (fun p => source (m+degree-p) (fee p)) (c/2) 1 mass) ((c/2)/2)) ∧
    (∀ a x θ, 0 ≤ G.historyWeight pol T C degree a d x θ) ∧
    (∀ (z : D₀.domain) b j, (A₀ z).guard b = 1 → 1/2 ≤ G.historyIntensity pol T C degree d z b j) ∧
    ∃ R : I₀ → ↥sites → PositiveMomentRule (samplingProbability G.law₀)
      (polynomialMoments (polynomialMomentExponent (σ:=Axes P) q) (coords Kθ)) L,
      let family := fun a => PhysicalStencil.fromPolynomialRule q (coords Kθ) r χ compact (R a)
      let A₁ := G.activeRoom pol T C degree r d cut family
      (∀ a j, (R a j).node = node a j) ∧
      (∀ a j, let φ := polynomialMoments (polynomialMomentExponent (σ:=Axes P) q) (coords Kθ)
        (∑ t, G.law₀.real univ * (R a j).weight t) = G.law₀.real univ ∧
        (∑ t, (G.law₀.real univ * (R a j).weight t) • φ ((R a j).node t)) =
          ∫ θ, φ θ ∂G.law₀) ∧
      (Function.Injective A₁.code ∧
        ∀ s : A₁.Point, (A₁.code s).1 < Fintype.card I₀ ∧ (A₁.code s).2.1 < L) ∧
      (∀ s : A₁.Point,
        let z := physicalLatticeSite (r:ℝ) (A₁.code s).2.2
        cut z ≠ 0 ∧ A₁.mass s ∈ Ioc (0:ℝ) (((r:ℝ)/d)^n * (G.law₀.real univ * bound)) ∧
          IsClosed (A₁.body s) ∧ A₁.body s ⊆ site₀.window i₀ ∧
          tsupport (A₁.positions.realPosition s) ⊆ A₁.body s ∧
          tsupport (A₁.positions.imagPosition s) ⊆ A₁.body s ∧
          ∀ x ∈ A₁.body s, ‖site₀.chart i₀ x - z‖ ≤ (d:ℝ)*(2/h^par.β)) ∧
      ForcingJet J d D₀.domain D₀.support
        ((fun z => cut z • G.historyMean pol T C degree d z) -
          A₁.reading (site₀.chart i₀))
        ((Fintype.card I₀:ℝ) * (G.law₀.real univ * price * h^(blockExponent stage/640))) ∧
      ∀ total : ℝ, price ≤ total → q ≤ degree+1 →
        let diff := polynomialNormalDifference D₀ A₀ (G.table pol) T C d degree
        let nominal := fun x => cut x • normalMeanStressReader tensor (D₀.readGlobalMeanTensor T x + diff x)
        let error := bandContinuumFee tensor c spatial R₀ mass C hc fee degree J q count cost +
          (count:ℝ) * (mass * total)
        ForcingJet J d D₀.domain D₀.support (nominal - A₁.reading (site₀.chart i₀))
          (error * h^(3*blockExponent stage/8192))

/-- Original angular material and the primitive target costs suffice
for the finite draw. The admissible intensity ratio and all jet prices
are fixed before the site, grade history and the angular radius. -/
theorem sample_joint_purchase {stage levels : ℕ}
    (par : PhysicalFeedbackParameters n stage) (pos : 0 < levels) (q : ℕ)
    (order : blockExponent stage/640 ≤ stepExponent par levels * (q:ℝ))
    (μ : Measure P) [μ.IsAddHaarMeasure] (Kθ : Set P)
    (compactBody : IsCompact Kθ) (convex : Convex ℝ Kθ) (interiorZero : (0:P) ∈ interior Kθ) :
    ∀ (c : ℝ) (hc : 0 < c) (J N₀ degree count : ℕ) (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
      (initial floor R₀ mass angular spatial Rad cost : ℝ),
      0 ≤ initial → 0 < floor → 0 ≤ R₀ → 0 ≤ mass → 0 ≤ Rad → 0 ≤ cost →
    ∃ price ≥ (0:ℝ), JointHaarEstimate.{uIdx,uSheet} (M:=M) levels par q μ Kθ
      c hc J N₀ degree count tensor initial floor R₀ mass angular spatial Rad cost price := by
  have book := sample_joint_haar.{uIdx,uSheet} (S:=S) (M:=M)
    par pos q order μ Kθ compactBody convex interiorZero
  intro c hc J N₀ degree count tensor initial floor R₀ mass angular spatial Rad cost hi hf hr hm nr nc
  let C := historyPurchaseBase tensor R₀ initial floor
  let fee := historyPurchaseFee tensor degree (max (J+q+n+1) (N₀+3)) count c spatial R₀ mass initial floor hc
  obtain ⟨price,nn,draw⟩ := book c hc J degree C R₀ mass angular spatial Rad cost
    (fun j => fee j.val) nr nc
  refine ⟨price,nn,?_⟩
  unfold JointHaarEstimate
  intro law₀ B sampling m baseCharge amounts ratio source densityBill bound
  intro idx idxFin I₀ finI site₀ i₀ k₀ σ₀ F₀ D₀ A₀ h hh small l r d v u prior width mesh mask dv vu thin
    G pol T law hd vs narrow size volume stress compactDomain collar regular target plateau guard weight
    ρ nonneg radius center χ compact inner outer flight mark singleton ground coeff grade powers scale
    unit density geo cylinder constant pd cap thick transport offset reader Y yn ys yf ym yb read
    N basis ξ anchor field shift window contract openWindow covered offsets active shape germ frozen damping
    joint cut cutReg cutPrice off rangeCut sites L cells solve node member
  have exactRule : JointMomentCells Kθ G.law₀ q L cells := by rw [law]; exact solve
  unfold JointMomentCells at exactRule
  choose R data using fun a j => exactRule (node a j) (member a j)
  have origin (a : I₀) (θ : Kθ) (x : X) (hx : x ∈ D₀.domain) :
      ∀ᶠ t in 𝓝 (θ.val,((0:ℝ),x)),
        ((unit a).raw t).width = t.2.1 ∧ ((unit a).raw t).weight = 1 := by
    filter_upwards [germ a x ((unit a).contains hx) θ 0] with t ht
    rw [ht]
    exact ⟨rfl,rfl⟩
  have damp (a : I₀) (θ : Kθ) (x : X) (hx : x ∈ D₀.domain) (y : X) :
      c*‖y‖^2 ≤ ((unit a).raw (θ.val,(0,x))).damping y y := by
    have seen := (unit a).contains hx
    rw [(germ a x seen θ 0).self_of_nhds]
    exact damping a x seen θ ρ ⟨nonneg,le_rfl⟩ y
  obtain ⟨H,reg,same,all,jets,native,intensity⟩ := G.purchased_local_history pol T tensor stress
    degree m count v vs size c spatial R₀ mass initial floor hc hr hm hi hf compactDomain collar
    regular target unit thick density constant cap volume transport geo offset reader mark singleton
    ground coeff grade powers origin joint damp plateau guard weight
  have intense := (intensity d narrow).1
  have fit : sampling ≤ m := le_max_left _ _
  have lower := fit.trans (Nat.le_add_right m degree)
  have gain (a : I₀) := unit_table_gain (unit a) d (density a) (pd a) (constant a) (cylinder a)
    (fun x θ => shape a x (ρ • read a θ.val))
    (fun x hx θ => (germ a x hx θ d.val).self_of_nhds)
  have nw := G.history_weight_nonnegative pol T C degree d (fun z b j => (intense z b j).1) gain
  refine ⟨⟨fun p => G.flightGradeCoefficients pol T C unit geo (degree-p.val)
    (H (degree-p.val)) (reg (degree-p.val)) (same (degree-p.val))⟩,native,nw,(intensity d narrow).2,?_⟩
  have paidR := draw idx I₀ site₀ i₀ k₀ σ₀ F₀ D₀ A₀ h hh small l r d v u prior width mesh mask dv vu thin
    G pol T law hd (fun z b j => (intense z b j).1) ρ nonneg radius center inner outer flight mark
    singleton ground coeff grade powers scale unit density geo (fun j => H j.val) cylinder constant pd cap
    (fun j => reg j.val) (fun j => same j.val) (fun a => joint_restrict_jet (offset a) lower)
    (fun a => joint_restrict_jet (reader a) lower) (fun j => joint_restrict_jet (jets j.val (by omega)) fit)
    Y read N basis ξ anchor field shift window contract openWindow covered offsets active
    (fun a x hx θ => (germ a x hx θ d.val).self_of_nhds) frozen damping
    (fun a => ⟨(joint a).1,fun j hj => (joint a).2 j (hj.trans lower)⟩)
    cut cutReg cutPrice off rangeCut L R
  refine ⟨R,?_⟩
  intro family A₁
  refine ⟨fun a j => (data a j).1,paidR.1,paidR.2.1,paidR.2.2.1,paidR.2.2.2,?_⟩
  intro total upper long diff nominal error
  have signedWidth (a : I₀) (s : ℝ) (_ : s ∈ Icc (0:ℝ) (d:ℝ)) (θ : Kθ) (x : X)
      (hx : x ∈ D₀.domain) : ∀ᶠ t in 𝓝 (θ.val,(s,x)),
        ((unit a).raw t).width = t.2.1 ∧ ((unit a).raw t).weight = 1 := by
    filter_upwards [germ a x ((unit a).contains hx) θ s] with t ht
    rw [ht]
    exact ⟨rfl,rfl⟩
  have coercive (a : I₀) (s : ℝ) (_ : s ∈ Icc (0:ℝ) (d:ℝ)) (θ : Kθ) (x : X)
      (hx : x ∈ D₀.domain) (y : X) : c*‖y‖^2 ≤ ((unit a).raw (θ.val,(s,x))).damping y y := by
    have seen := (unit a).contains hx
    rw [(germ a x seen θ s).self_of_nhds]
    exact damping a x seen θ ρ ⟨nonneg,le_rfl⟩ y
  have plain : ForcingJet J d univ univ cut cost :=
    restore_observer_width d (dv.trans vu) cut cutReg
      ⟨cutPrice.1,fun k hk z hz => cutPrice.2 k (Nat.le_succ_of_le hk) z hz⟩
  have maskJet : ForcingJet J d D₀.domain D₀.domain cut cost :=
    ⟨plain.smooth.mono (subset_univ _),(plain.smooth.mono (subset_univ _)).of_le (by simp),
      plain.budget.2.1,fun k hk z _ => plain.budget.2.2 k hk z (mem_univ _)⟩
  have depth : J+1+degree ≤ m+degree := by unfold sampling at fit; omega
  have continuous := G.band_continuum_history pol T C par pos order hh small l tensor stress
    degree J q (m+degree) count depth size v u d vs long le_rfl prior width scale flight hd
    center inner outer c spatial R₀ mass hc unit cylinder density constant cap volume transport
    geo offset reader mark singleton ground coeff grade powers signedWidth joint coercive H reg
    same fee all nw cut maskJet off
  have combined := ForcingJet.add D₀.openDomain D₀.buffered continuous paidR.2.2.2
  rw [sub_add_sub_cancel] at combined
  apply combined.increase
  have step : h^(blockExponent stage/640) ≤ h^(3*blockExponent stage/8192) :=
    Real.rpow_le_rpow_of_exponent_ge hh small (by linarith only [blockExponent_pos stage])
  have smallFactor : (Fintype.card I₀:ℝ) * (G.law₀.real univ * price) ≤ (count:ℝ) * (mass * total) :=
    mul_le_mul (Nat.cast_le.mpr size) (mul_le_mul volume upper nn hm)
      (mul_nonneg measureReal_nonneg nn) (Nat.cast_nonneg _)
  have bc := band_continuum_fee_nonneg tensor c spatial R₀ mass C hc hm fee degree J q count cost nc
  have nonnegative : 0 ≤ error := add_nonneg bc
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hm (nn.trans upper)))
  apply le_trans _ (mul_le_mul_of_nonneg_left step nonnegative)
  unfold error
  rw [add_mul,← mul_assoc (Fintype.card I₀:ℝ) (G.law₀.real univ * price)]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right smallFactor (Real.rpow_nonneg hh.le _))

#print axioms sample_joint_purchase
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
