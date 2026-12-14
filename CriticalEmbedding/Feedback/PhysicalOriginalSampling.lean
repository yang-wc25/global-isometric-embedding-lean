import CriticalEmbedding.Feedback.PhysicalGroundSampling
import CriticalEmbedding.Feedback.PhysicalHistoryDraw
import CriticalEmbedding.Feedback.PhysicalOriginalAngles
import CriticalEmbedding.Feedback.PhysicalNativeShape

/-! Sample the original Haar packet. No cubature box, normalized law,
packet presentation, normalized density jet, mark extension or derivative
estimate of a sampled field is supplied by the caller. The predecessor
stage supplies its actual graded heights and the two original material
prices. -/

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

private abbrev actualMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev actualMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev actualMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] actualMapNorm actualMapSeminorm actualMapSpace

private abbrev actualMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev actualMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := actualMapNorm A B
  infer_instance

attribute [local instance 2300] actualMapOpNorm actualMapTopology

private abbrev actualDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] actualDualSeminorm

private abbrev actualFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev actualFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] actualFormNorm actualFormSeminorm

private abbrev actualFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] actualFormSpace

universe uAngle uIdx uSheet

namespace SpatialGaussianFamily
variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Cov" => StrongDual ℝ S
open PhysicalAngles

private theorem project_native_vector {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : P →L[ℝ] Y) (K : Set P) (θ : K) :
    (L.comp (euclidean P).symm.toContinuousLinearMap) (angularVector (coords K) θ) = L θ.val := by
  change L ((euclidean P).symm (euclidean P θ.val)) = L θ.val
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- The angular budget is selected on the unmodified compact body.
All remaining costs precede the physical site, both widths, the chosen
family, the attained radius and the spectral exclusions. -/
theorem sample_original_haar {stage levels : ℕ}
    (par : PhysicalFeedbackParameters n stage) (pos : 0 < levels)
    (μ : Measure P) [μ.IsAddHaarMeasure] (Kθ : Set P)
    (compactBody : IsCompact Kθ) (convex : Convex ℝ Kθ) (interiorZero : (0:P) ∈ interior Kθ) :
    let base := samplingProbability (compactMaterialHaar Kθ μ)
    let B := max 1 ‖(euclidean P).symm.toContinuousLinearMap‖
    ∃ q : ℕ, 0 < q ∧ blockExponent stage/640 ≤ stepExponent par levels * (q:ℝ) ∧
    ∃ L : ℕ, 0 < L ∧ ∃ budget > (0:ℝ),
    ∀ (c : ℝ) (hc : 0 < c) (J degree : ℕ) (C R₀ mass angular spatial Rad cost : ℝ)
      (fees : Fin (degree+1) → ℝ), 0 ≤ Rad → 0 ≤ cost →
    let m := J+q+n+1
    let bound := max (max 1 (selectedDensityPrice m C R₀ mass fees)) (max spatial (angular * B^m))
    ∃ price ≥ (0:ℝ),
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
      (∀ (z : D₀.domain) b j, 0 ≤ G.historyIntensity pol T C degree d z b j) →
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
      (geo : ∀ a, G.SelectedLabelGeometry a) (H : Fin (degree+1) → X → Cov),
      (∀ a, (unit a).buffer = (Prod.snd : ℝ × X → X) ⁻¹' D₀.domain) →
      (∀ a, (unit a).density = fun _ => density a) →
      (∀ a, 0 < density a) → (∀ a, |density a| ≤ mass) →
      (∀ j, ContDiff ℝ ∞ (H j)) →
      (∀ j (z : D₀.domain), H j z.val = (constructedMeanGrade A₀
        (fun y => D₀.readGlobalMeanTensor T y.val) C (G.table pol).operator j.val).1 z) →
      (∀ a, ForcingJet m v D₀.domain D₀.domain (geo a).offset R₀) →
      (∀ a, ForcingJet m v D₀.domain D₀.domain (geo a).response R₀) →
      (∀ j, ForcingJet m v D₀.domain D₀.domain ((v:ℝ)^j.val • H j) (fees j)) →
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
      (∀ a, ∀ x ∈ (unit a).compactCenters, ∀ θ : Kθ, (unit a).raw (θ.val,(d.val,x)) =
        broadMark (G.menu a).size d (shape a x (ρ • read a θ.val))) →
      (∀ a, ∀ x ∈ (unit a).compactCenters, ∀ θ : Kθ, ∀ t ∈ Icc 0 ρ, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (shape a x) (t • read a θ.val)‖ ≤ angular) →
      (∀ a, ∀ x ∈ (unit a).compactCenters, ∀ θ : Kθ, ∀ t ∈ Icc 0 ρ, ∀ y : X,
        c*‖y‖^2 ≤ (shape a x (t • read a θ.val)).2.1 y y) →
      (∀ a, WeightedJetBound m v {t : P × (ℝ × X) | t.1 ∈ Kθ ∧ t.2.2 ∈ D₀.domain}
        (flightRawShape (mark a) (unit a).raw) spatial) →
    ∀ cut : X → ℝ, ContDiff ℝ ∞ cut → WeightedJetBound (J+1) u univ cut cost →
      (∀ x ∈ D₀.domain, x ∉ D₀.support → cut x = 0) →
      (∀ x, cut x ∈ Icc (0:ℝ) 1) →
    let sites := physicalLatticeSites (tsupport χ) compact r
    ∀ bad : I₀ → ↥sites → Set Kθ, (∀ a j, base (bad a j) ≤ ENNReal.ofReal budget) →
    ∃ R : I₀ → ↥sites → PositiveMomentRule (samplingProbability G.law₀)
      (polynomialMoments (polynomialMomentExponent (σ:=Axes P) q) (coords Kθ)) L,
      let family := fun a => PhysicalStencil.fromPolynomialRule q (coords Kθ) r χ compact (R a)
      let A₁ := G.activeRoom pol T C degree r d cut family
      (∀ a j t, (R a j).node t ∉ bad a j) ∧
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
        ((Fintype.card I₀:ℝ) * (G.law₀.real univ * price * h^(blockExponent stage/640))) := by
  intro base B
  obtain ⟨_,prob,openPos⟩ := original_law μ Kθ compactBody convex interiorZero
  letI : IsProbabilityMeasure base := prob
  letI : base.IsOpenPosMeasure := openPos
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp compactBody
  letI : Nonempty ↥Kθ := ⟨⟨0,interior_subset interiorZero⟩⟩
  obtain ⟨cc,ε,ep,box⟩ := original_coordinate_box Kθ interiorZero
  obtain ⟨q,positive,order,L,nl,budget,nb,book⟩ :=
    paid_moving_ground_sampling (S:=S) (M:=M) par pos base (coords Kθ) cc
      (fun _ => -ε) (fun _ => ε) (fun _ => neg_lt_self ep) box 0
  refine ⟨q,positive,order,L,nl,budget,nb,?_⟩
  intro c hc J degree C R₀ mass angular spatial Rad cost fees nr nc m bound
  have one : 1 ≤ bound := (le_max_left ..).trans (le_max_left ..)
  obtain ⟨price,nn,draw⟩ := book c hc J bound Rad cost one nr nc
  refine ⟨price,nn,?_⟩
  intro idx idxFin I₀ finI site₀ i₀ k₀ σ₀ F₀ D₀ A₀ h hh small l r d v u prior width mesh mask dv vu thin
    G pol T law hd intense ρ hr radius center χ compact inner outer flight mark singleton ground coeff grade
    powers scale unit density geo H cylinder constant pd cap reg same offset reader paid Y yn ys yf ym yb read
    N basis ξ anchor field shift window contract openWindow covered offsets guard shape original frozen damping joint
  choose U op smooth rays using fun a => (field a).physical_shift_window (shift a) window
    openWindow (offsets a) Kθ convex (interior_subset interiorZero) (read a) ρ (guard a)
  let project := fun a => (read a).comp (euclidean P).symm.toContinuousLinearMap
  have norm (a : I₀) : ‖project a‖ ≤ B := by
    apply ((read a).opNorm_comp_le _).trans
    exact (mul_le_of_le_one_left (norm_nonneg _) (contract a)).trans (le_max_right ..)
  have rows (a : I₀) := selected_history_draw G pol T C a degree m d v u dv thin center inner outer
    (by rw [scale]; exact Real.rpow_pos_of_pos hh _) (by rw [scale]; exact flight)
    (ground a) (unit a) (cylinder a) (density a) (constant a) (geo a) H reg same mass R₀ (cap a)
    (offset a) (reader a) fees paid (coords Kθ) cc ρ hr (project a) B (le_max_left ..) (norm a)
    (shape a) (op a) (smooth a)
    (fun x hx θ t ht => by
      rw [show project a (angularVector (coords Kθ) θ) = read a θ.val from project_native_vector _ _ _]
      exact rays a x (covered a hx) θ t ht)
    (by simpa only [project,project_native_vector] using original a) c angular spatial
    (by simpa only [project,project_native_vector] using frozen a)
    (by simpa only [project,project_native_vector] using damping a) (mark a) (joint a)
  choose p bills using rows
  have gain (a : I₀) := unit_table_gain (unit a) d (density a) (pd a) (constant a) (cylinder a)
    (fun x θ => shape a x (ρ • read a θ.val)) (original a)
  have nw := G.history_weight_nonnegative pol T C degree d intense gain
  exact draw idx I₀ site₀ i₀ k₀ σ₀ F₀ D₀ A₀ h hh small l r d v u prior width mesh mask dv vu thin
    G pol T C degree (congrArg samplingProbability law) hd nw ρ hr radius center p mark singleton ground
    coeff grade powers scale (fun a => (bills a).1) (fun a => (bills a).2.1) (fun a => (bills a).2.2.1)

#print axioms sample_original_haar
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
