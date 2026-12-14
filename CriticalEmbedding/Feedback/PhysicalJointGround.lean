import CriticalEmbedding.Feedback.PhysicalGroundSampling
import CriticalEmbedding.Feedback.PhysicalJointSampling

/-! Use a jointly chosen family of angular rules to build the actual
occupied room. The moment count, node values, original law and positive
weights are fixed by the input to this estimate. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev jointMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev jointMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev jointMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] jointMapNorm jointMapSeminorm jointMapSpace

private abbrev jointMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev jointMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := jointMapNorm A B
  infer_instance

attribute [local instance 2300] jointMapOpNorm jointMapTopology

private abbrev jointDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] jointDualSeminorm

private abbrev jointFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev jointFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] jointFormNorm jointFormSeminorm

private abbrev jointFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] jointFormSpace

universe uAngle uIdx uSheet

namespace SpatialGaussianFamily
variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
  {G : SpatialGaussianFamily A I}
  {pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a)}
  {T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)} {C : ℝ} {degree : ℕ}
  {τ : Type uAngle} [Fintype τ]
local notation "X" => CriticalEmbedding.E n
local notation "Ang" => EuclideanSpace ℝ τ
local notation "Pos" => {s : ℝ // 0 < s}

theorem joint_ground_sampling {stage levels : ℕ}
    (par : PhysicalFeedbackParameters n stage) (pos : 0 < levels)
    (base : Measure Kθ) [IsProbabilityMeasure base] [base.IsOpenPosMeasure]
    [CompactSpace ↥Kθ] [Nonempty ↥Kθ] (coords : Kθ → τ → ℝ) (cc : Continuous coords)
    (origin : Ang) (q : ℕ)
    (order : blockExponent stage/640 ≤ stepExponent par levels * (q:ℝ)) :
    ∀ (c : ℝ) (hc : 0 < c) (J : ℕ) (bound Rad cost : ℝ),
      1 ≤ bound → 0 ≤ Rad → 0 ≤ cost → ∃ price ≥ (0:ℝ),
    ∀ (idx : Type uIdx) [Fintype idx] (I₀ : Type uSheet) [Fintype I₀]
      (site₀ : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M) (i₀ : idx)
      (k₀ : ℕ) (σ₀ : ℝ) (F₀ : M → CriticalEmbedding.E (criticalDim n))
      (D₀ : NormalMeanChart S k₀ F₀ (site₀.chart i₀) σ₀)
      (A₀ : (z : D₀.domain) → PhysicalMeanCover D₀ z.1 z.2 Kθ),
    let m := J+q+n+1
    ∀ (h : ℝ), 0 < h → h ≤ 1 →
    ∀ (l : Fin levels) (r d v u : Pos),
      (v:ℝ) = bandWidth par levels h l.val →
      (d:ℝ) = bandWidth par levels h (l.val+1) →
      (r:ℝ) ≤ (d:ℝ)*h^par.β →
      33 * h^(blockExponent stage/2-blockExponent stage/640) / 128 ≤ (u:ℝ) →
      (d:ℝ) ≤ v → (v:ℝ) ≤ u → (d:ℝ) ≤ 1 →
    ∀ (G : SpatialGaussianFamily A₀ I₀)
      (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
      (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ) (degree : ℕ),
      samplingProbability G.law₀ = base →
      (∀ a, (d:ℝ) ≤ (G.plan a).cap) →
      (∀ a x θ, 0 ≤ G.historyWeight pol T C degree a d x θ) →
    ∀ ρ ≥ (0:ℝ), ρ ≤ Rad*h^par.β →
    let key := fun θ => origin+ρ • angularVector coords θ
    ∀ center : X,
    let χ := flightWindow center u
    let compact := flight_window_compact center u
    let zone := contractedAngularBody coords origin ρ
    ∀ (p : ∀ a, G.PacketPresentation pol T C degree a d key χ)
      (mark : ∀ a, Fin (G.menu a).size),
      (∀ a, (G.menu a).size = 1) →
      (∀ a, (G.menu a).cutoff = physicalGroundCutoff n) →
      (∀ a, (G.menu a).coordinate = (groundParameterMenu n c bound hc).coordinate) →
      (∀ a, (G.menu a).grade = fun _ => 0) →
      (∀ a, (G.menu a).multi = fun _ _ => 0) →
      (∀ a, G.radius a d = h^par.β) →
      (∀ a, ∀ b ∈ zone, ∀ z : X, (v:ℝ) • z ∈ tsupport χ → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (fun t => (p a).normalizedGround (mark a) v (t,z)) b‖ ≤ bound) →
      (∀ a θ, ∀ z : X, (v:ℝ) • z ∈ tsupport χ → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (fun t => (p a).normalizedGround (mark a) v (key θ,t)) z‖ ≤ bound) →
      (∀ a, ∀ b ∈ zone, ∀ z ∈ tsupport χ, ∀ y : X, c*‖y‖^2 ≤ ((p a).mark (b,z)).damping y y) →
    ∀ cut : X → ℝ, ContDiff ℝ ∞ cut → WeightedJetBound (J+1) u univ cut cost →
      (∀ x ∈ D₀.domain, x ∉ D₀.support → cut x = 0) →
      (∀ x, cut x ∈ Icc (0:ℝ) 1) →
    let sites := physicalLatticeSites (tsupport χ) compact r
    ∀ (L : ℕ) (R : I₀ → ↥sites → PositiveMomentRule (samplingProbability G.law₀)
      (polynomialMoments (polynomialMomentExponent (σ:=τ) q) coords) L),
      let family := fun a => PhysicalStencil.fromPolynomialRule q coords r χ compact (R a)
      let A₁ := G.activeRoom pol T C degree r d cut family
      (∀ a j, let φ := polynomialMoments (polynomialMomentExponent (σ:=τ) q) coords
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
  have book := prescribed_grid_sampling.{uIdx,uSheet} (S:=S) (M:=M) par pos base coords cc origin q order
  intro c hc J bound Rad cost one nr nc
  let m := J+q+n+1
  let B := (ground_packet_envelope.{uAngle} n m c bound hc one).choose
  have hB : 0 ≤ B := (ground_packet_envelope.{uAngle} n m c bound hc one).choose_spec.1
  obtain ⟨U,hu,window⟩ := flight_window_narrow_price (n:=n) m
  obtain ⟨price,hp,draw⟩ := book (c/2) (half_pos hc) J B U Rad cost hB hu nr nc
  refine ⟨price,hp,?_⟩
  intro idx finIdx I₀ finSheet site₀ i₀ k₀ σ₀ F₀ D₀ A₀ m₀ h hh small l r d v u prior width mesh mask dv vu unit
    G pol T C degree law hd nn ρ hr radius key center χ compact zone p mark singleton ground coeff grade powers
    scale angles centers floor cut smooth paid off outer sites L R
  have inside (θ) : key θ ∈ zone := ⟨(ρ,θ),⟨⟨hr,le_rfl⟩,mem_univ _⟩,rfl⟩
  have rad (a) : G.radius a d ∈ Ioc (0:ℝ) 1 := by
    rw [scale a]
    exact ⟨Real.rpow_pos_of_pos hh _,Real.rpow_le_one hh.le small par.beta_pos.le⟩
  have rows (a : I₀) := (p a).separate_ground_rows (mark a) v (singleton a)
    c bound hc one (ground a) (coeff a) (grade a) (powers a) (rad a) q J zone inside
    (angles a) (centers a) (floor a)
  obtain ⟨moments,estimate⟩ := draw idx I₀ site₀ i₀ k₀ σ₀ F₀ D₀ A₀ h hh small l r d v u v
    prior width mesh mask (dv.trans vu) dv unit G pol T C degree law hd nn ρ hr radius
    (fun _ => χ) (fun _ => flight_window_smooth center u) (fun _ => compact)
    (fun _ => window center u v vu) p (fun a => (rows a).1) (fun a => (rows a).2.1)
    cut smooth paid off L R
  intro family A₁
  have charges := ground_stencil_cost (G:=G) (pol:=pol) (T:=T) (C:=C) (degree:=degree)
    r d v cut family key p mark outer (fun _ => flight_window_range center u) nn
    (L:=bound) (fun a => (rows a).2.2)
  have cutoff (a) (y : X) (hy : y ∈ tsupport (G.menu a).cutoff) : ‖y‖ ≤ 2 := by
    let bump : ContDiffBump (0:X) := ⟨1,2,one_pos,by norm_num⟩
    rw [ground a] at hy
    change y ∈ tsupport (bump : X → ℝ) at hy
    rw [bump.tsupport_eq] at hy
    simpa only [Metric.mem_closedBall,dist_zero_right,bump] using hy
  refine ⟨moments,G.active_room_indices pol T C degree r d cut family (fun _ => rfl),?_,?_⟩
  · exact G.active_room_rows pol T C degree r d cut family (Real.rpow_pos_of_pos hh par.β)
      hd (fun a => (p a).inside) (fun a _ h => (p a).active _ h)
      (fun a => (scale a).symm.le.trans (le_abs_self _)) cutoff charges
  · exact estimate

#print axioms joint_ground_sampling
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
