import CriticalEmbedding.Feedback.PhysicalSliceRows
import CriticalEmbedding.Feedback.PhysicalBandRoomSum

/-! At the same normalized ground data, the value at derivative order zero
pays the true density times the mark. The higher derivatives of these
very data pay the angular and spatial sampling rows. -/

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

private abbrev drawMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] drawMapNorm drawMapSeminorm drawMapSpace

private abbrev drawMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := drawMapNorm A B
  infer_instance

attribute [local instance 2300] drawMapOpNorm drawMapTopology

private abbrev drawDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] drawDualSeminorm

private abbrev drawFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev drawFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormNorm drawFormSeminorm

private abbrev drawFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormSpace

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

namespace PacketPresentation
variable {a : I} {d : {s:ℝ//0<s}} {key : Kθ → EuclideanSpace ℝ τ}
  {χ : CriticalEmbedding.E n → ℝ} (p : G.PacketPresentation pol T C degree a d key χ)

theorem ground_density_at_node (l : Fin (G.menu a).size) (v : Pos)
    (x : X) (hx : x ∈ tsupport χ) (θ : Kθ) :
    (p.normalizedGround l v (key θ,(v:ℝ)⁻¹ • x)).1.2 =
      (G.weights a x θ : ℝ) * G.historyWeight pol T C degree a d x θ := by
  change p.density (key θ,(v:ℝ) • ((v:ℝ)⁻¹ • x)) *
    (p.mark (key θ,(v:ℝ) • ((v:ℝ)⁻¹ • x))).weight = _
  rw [smul_inv_smul₀ v.property.ne',p.paid x hx,p.marks x hx]
  let t := G.historyIntensity pol T C degree d
  let m := (G.menu a).mark θ ((d:ℝ),x)
  let L := G.mother pol a
  change (L.siteIntensity t x * G.jacobian a x * (G.weights a x θ : ℝ)) * m.weight =
    (G.weights a x θ : ℝ) * ((L.siteIntensity t x * G.jacobian a x) *
      (if x ∈ (G.plan a).tube.centerWindow then m.weight else 0))
  rw [if_pos (p.active x (p.inside hx))]
  ring

#print axioms ground_density_at_node

theorem ground_factor (l : Fin (G.menu a).size) (v : Pos) (cut : X → ℝ)
    (outer : ∀ x, cut x ∈ Icc (0:ℝ) 1)
    (inner : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (nn : ∀ x θ, 0 ≤ G.historyWeight pol T C degree a d x θ)
    {L : ℝ} (x : X) (hx : x ∈ tsupport χ) (θ : Kθ)
    (bound : ‖iteratedFDeriv ℝ 0 (p.normalizedGround l v) (key θ,(v:ℝ)⁻¹ • x)‖ ≤ L) :
    G.siteFactor pol T C degree a d (fun z => cut z*χ z) x θ ∈
      Icc (0:ℝ) (G.law₀.real univ * L) := by
  let y := p.normalizedGround l v (key θ,(v:ℝ)⁻¹ • x)
  have h : ‖y‖ ≤ L := by simpa only [y,norm_iteratedFDeriv_zero] using bound
  have scalar : y.1.2 ≤ L := by
    have h₁ : ‖y.1‖ ≤ ‖y‖ := norm_fst_le y
    have h₂ : ‖y.1.2‖ ≤ ‖y.1‖ := norm_snd_le y.1
    rw [Real.norm_eq_abs] at h₂
    exact (le_abs_self _).trans (h₂.trans (h₁.trans h))
  have upper : (G.weights a x θ : ℝ) * G.historyWeight pol T C degree a d x θ ≤ L :=
    (p.ground_density_at_node l v x hx θ).symm.trans_le scalar
  have lower := mul_nonneg (NNReal.coe_nonneg (G.weights a x θ)) (nn x θ)
  have winner := (mul_le_of_le_one_right (outer x).1 (inner x).2).trans (outer x).2
  refine ⟨G.site_factor_positive pol T C degree a d _ x θ
    (mul_nonneg (outer x).1 (inner x).1) (nn x θ),?_⟩
  unfold siteFactor
  rw [mul_assoc (G.law₀.real univ * (cut x*χ x))]
  exact mul_le_mul (mul_le_of_le_one_right measureReal_nonneg winner) upper lower measureReal_nonneg

#print axioms ground_factor

end PacketPresentation

theorem ground_stencil_cost (r d v : Pos) (cut : X → ℝ)
    (family : I → PhysicalStencil (samplingProbability G.law₀) n r)
    (key : Kθ → Ang) (p : ∀ a, G.PacketPresentation pol T C degree a d key (family a).cut)
    (l : ∀ a, Fin (G.menu a).size)
    (outer : ∀ x, cut x ∈ Icc (0:ℝ) 1)
    (inner : ∀ a x, (family a).cut x ∈ Icc (0:ℝ) 1)
    (nn : ∀ a x θ, 0 ≤ G.historyWeight pol T C degree a d x θ)
    {L : ℝ}
    (raw : ∀ a θ x, (v:ℝ) • x ∈ tsupport (family a).cut →
      ‖iteratedFDeriv ℝ 0 ((p a).normalizedGround (l a) v) (key θ,x)‖ ≤ L) :
    ∀ s, G.stencilMass pol T C degree r d cut family s ∈
      Icc (0:ℝ) (((r:ℝ)/d)^n * (G.law₀.real univ * L)) := by
  intro s
  let a := s.1
  let x := (family a).centre s.2
  let θ := (family a).angle s.2
  have hx := (family a).centre_mem s.2
  apply G.stencil_mass_bound pol T C degree r d cut family s
  exact (p a).ground_factor (l a) v cut outer (inner a) (nn a) x hx θ
    (raw a θ ((v:ℝ)⁻¹ • x) (by rw [smul_inv_smul₀ v.property.ne']; exact hx))

#print axioms ground_stencil_cost

/-- The actual normalized scalar is read from the same ground data as
the two sampling estimates. The single node choice is retained through
support, mass, avoidance and the full active Hermitian sum. -/
theorem paid_moving_ground_sampling {stage levels : ℕ}
    (par : PhysicalFeedbackParameters n stage) (pos : 0 < levels)
    (base : Measure Kθ) [IsProbabilityMeasure base] [base.IsOpenPosMeasure]
    [CompactSpace ↥Kθ] [Nonempty ↥Kθ] (coords : Kθ → τ → ℝ) (cc : Continuous coords)
    (lo hi : τ → ℝ) (wide : ∀ j, lo j < hi j)
    (box : Set.pi univ (fun j => Ioo (lo j) (hi j)) ⊆ Set.range coords)
    (origin : Ang) :
    ∃ q : ℕ, 0 < q ∧ blockExponent stage/640 ≤ stepExponent par levels * (q:ℝ) ∧
    ∃ L : ℕ, 0 < L ∧ ∃ budget > (0:ℝ),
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
    ∀ bad : I₀ → ↥sites → Set Kθ, (∀ a j, base (bad a j) ≤ ENNReal.ofReal budget) →
    ∃ R : I₀ → ↥sites → PositiveMomentRule (samplingProbability G.law₀)
      (polynomialMoments (polynomialMomentExponent (σ:=τ) q) coords) L,
      let family := fun a => PhysicalStencil.fromPolynomialRule q coords r χ compact (R a)
      let A₁ := G.activeRoom pol T C degree r d cut family
      (∀ a j t, (R a j).node t ∉ bad a j) ∧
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
  obtain ⟨q,positive,order,L,nl,budget,nb,book⟩ :=
    uniform_moving_paid_sampling (S:=S) (M:=M) par pos base coords cc lo hi wide box origin
  refine ⟨q,positive,order,L,nl,budget,nb,?_⟩
  intro c hc J bound Rad cost one nr nc
  let m := J+q+n+1
  let B := (ground_packet_envelope.{uAngle} n m c bound hc one).choose
  have hB : 0 ≤ B := (ground_packet_envelope.{uAngle} n m c bound hc one).choose_spec.1
  obtain ⟨U,hu,window⟩ := flight_window_narrow_price (n:=n) m
  obtain ⟨price,hp,draw⟩ := book (c/2) (half_pos hc) J B U Rad cost hB hu nr nc
  refine ⟨price,hp,?_⟩
  intro idx finIdx I₀ finSheet site₀ i₀ k₀ σ₀ F₀ D₀ A₀ m₀ h hh small l r d v u prior width mesh mask dv vu unit
    G pol T C degree law hd nn ρ hr radius key center χ compact zone p mark singleton ground coeff grade powers
    scale angles centers floor cut smooth paid off outer sites bad avoid
  have inside (θ) : key θ ∈ zone := ⟨(ρ,θ),⟨⟨hr,le_rfl⟩,mem_univ _⟩,rfl⟩
  have rad (a) : G.radius a d ∈ Ioc (0:ℝ) 1 := by
    rw [scale a]
    exact ⟨Real.rpow_pos_of_pos hh _,Real.rpow_le_one hh.le small par.beta_pos.le⟩
  have rows (a : I₀) := (p a).separate_ground_rows (mark a) v (singleton a)
    c bound hc one (ground a) (coeff a) (grade a) (powers a) (rad a) q J zone inside
    (angles a) (centers a) (floor a)
  obtain ⟨R,miss,moments,estimate⟩ := draw idx I₀ site₀ i₀ k₀ σ₀ F₀ D₀ A₀ h hh small l r d v u v
    prior width mesh mask (dv.trans vu) dv unit G pol T C degree law hd nn ρ hr radius
    (fun _ => χ) (fun _ => flight_window_smooth center u) (fun _ => compact)
    (fun _ => window center u v vu) p (fun a => (rows a).1) (fun a => (rows a).2.1)
    cut smooth paid off bad avoid
  refine ⟨R,?_⟩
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
  refine ⟨miss,moments,G.active_room_indices pol T C degree r d cut family (fun _ => rfl),?_,?_⟩
  · exact G.active_room_rows pol T C degree r d cut family (Real.rpow_pos_of_pos hh par.β)
      hd (fun a => (p a).inside) (fun a _ h => (p a).active _ h)
      (fun a => (scale a).symm.le.trans (le_abs_self _)) cutoff charges
  · exact estimate

#print axioms paid_moving_ground_sampling

/-- A preassigned larger angular body works with the same price. -/
theorem paid_ground_sampling_slices {stage levels : ℕ}
    (par : PhysicalFeedbackParameters n stage) (pos : 0 < levels)
    (base : Measure Kθ) [IsProbabilityMeasure base] [base.IsOpenPosMeasure]
    [CompactSpace ↥Kθ] [Nonempty ↥Kθ] (coords : Kθ → τ → ℝ) (cc : Continuous coords)
    (lo hi : τ → ℝ) (wide : ∀ j, lo j < hi j)
    (box : Set.pi univ (fun j => Ioo (lo j) (hi j)) ⊆ Set.range coords)
    (origin : Ang) (cap : ℝ) :
    ∃ q : ℕ, 0 < q ∧ blockExponent stage/640 ≤ stepExponent par levels * (q:ℝ) ∧
    ∃ L : ℕ, 0 < L ∧ ∃ budget > (0:ℝ),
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
    ∀ ρ ∈ Icc (0:ℝ) cap, ρ ≤ Rad*h^par.β →
    let key := fun θ => origin+ρ • angularVector coords θ
    ∀ center : X,
    let χ := flightWindow center u
    let compact := flight_window_compact center u
    let zone := contractedAngularBody coords origin cap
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
    ∀ bad : I₀ → ↥sites → Set Kθ, (∀ a j, base (bad a j) ≤ ENNReal.ofReal budget) →
    ∃ R : I₀ → ↥sites → PositiveMomentRule (samplingProbability G.law₀)
      (polynomialMoments (polynomialMomentExponent (σ:=τ) q) coords) L,
      let family := fun a => PhysicalStencil.fromPolynomialRule q coords r χ compact (R a)
      let A₁ := G.activeRoom pol T C degree r d cut family
      (∀ a j t, (R a j).node t ∉ bad a j) ∧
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
  obtain ⟨q,positive,order,L,nl,budget,nb,book⟩ :=
    paid_moving_ground_sampling (S:=S) (M:=M) par pos base coords cc lo hi wide box origin
  refine ⟨q,positive,order,L,nl,budget,nb,?_⟩
  intro c hc J bound Rad cost one nr nc
  obtain ⟨price,hp,draw⟩ := book c hc J bound Rad cost one nr nc
  refine ⟨price,hp,?_⟩
  intro idx finIdx I₀ finSheet site₀ i₀ k₀ σ₀ F₀ D₀ A₀ m h hh small l r d v u prior width mesh mask dv vu unit
    G pol T C degree law hd nn ρ hr radius key center χ compact zone p mark singleton ground coeff grade powers
    scale angles centers floor
  have sub : contractedAngularBody coords origin ρ ⊆ zone := by
    rintro _ ⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩
    exact ⟨(s,t),⟨⟨hs.1,hs.2.trans hr.2⟩,ht⟩,rfl⟩
  exact draw idx I₀ site₀ i₀ k₀ σ₀ F₀ D₀ A₀ h hh small l r d v u prior width mesh mask dv vu unit
    G pol T C degree law hd nn ρ hr.1 radius center p mark singleton ground coeff grade powers scale
    (fun a b hb => angles a b (sub hb)) centers (fun a b hb => floor a b (sub hb))

#print axioms paid_ground_sampling_slices

/-- Jointly priced packets can be used without changing the order,
the grid or the price. The two partial derivatives are contractions
of their original joint jets. -/
theorem paid_ground_sampling {stage levels : ℕ}
    (par : PhysicalFeedbackParameters n stage) (pos : 0 < levels)
    (base : Measure Kθ) [IsProbabilityMeasure base] [base.IsOpenPosMeasure]
    [CompactSpace ↥Kθ] [Nonempty ↥Kθ] (coords : Kθ → τ → ℝ) (cc : Continuous coords)
    (lo hi : τ → ℝ) (wide : ∀ j, lo j < hi j)
    (box : Set.pi univ (fun j => Ioo (lo j) (hi j)) ⊆ Set.range coords)
    (origin : Ang) (cap : ℝ) :
    ∃ q : ℕ, 0 < q ∧ blockExponent stage/640 ≤ stepExponent par levels * (q:ℝ) ∧
    ∃ L : ℕ, 0 < L ∧ ∃ budget > (0:ℝ),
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
    ∀ ρ ∈ Icc (0:ℝ) cap, ρ ≤ Rad*h^par.β →
    let key := fun θ => origin+ρ • angularVector coords θ
    ∀ center : X,
    let χ := flightWindow center u
    let compact := flight_window_compact center u
    let zone := contractedAngularBody coords origin cap
    ∀ (p : ∀ a, G.PacketPresentation pol T C degree a d key χ)
      (mark : ∀ a, Fin (G.menu a).size),
      (∀ a, (G.menu a).size = 1) →
      (∀ a, (G.menu a).cutoff = physicalGroundCutoff n) →
      (∀ a, (G.menu a).coordinate = (groundParameterMenu n c bound hc).coordinate) →
      (∀ a, (G.menu a).grade = fun _ => 0) →
      (∀ a, (G.menu a).multi = fun _ _ => 0) →
      (∀ a, G.radius a d = h^par.β) →
      (∀ a, ∀ b ∈ zone, ∀ z : X, (v:ℝ) • z ∈ tsupport χ → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j ((p a).normalizedGround (mark a) v) (b,z)‖ ≤ bound) →
      (∀ a, ∀ b ∈ zone, ∀ z ∈ tsupport χ, ∀ y : X, c*‖y‖^2 ≤ ((p a).mark (b,z)).damping y y) →
    ∀ cut : X → ℝ, ContDiff ℝ ∞ cut → WeightedJetBound (J+1) u univ cut cost →
      (∀ x ∈ D₀.domain, x ∉ D₀.support → cut x = 0) →
      (∀ x, cut x ∈ Icc (0:ℝ) 1) →
    let sites := physicalLatticeSites (tsupport χ) compact r
    ∀ bad : I₀ → ↥sites → Set Kθ, (∀ a j, base (bad a j) ≤ ENNReal.ofReal budget) →
    ∃ R : I₀ → ↥sites → PositiveMomentRule (samplingProbability G.law₀)
      (polynomialMoments (polynomialMomentExponent (σ:=τ) q) coords) L,
      let family := fun a => PhysicalStencil.fromPolynomialRule q coords r χ compact (R a)
      let A₁ := G.activeRoom pol T C degree r d cut family
      (∀ a j t, (R a j).node t ∉ bad a j) ∧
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
  obtain ⟨q,positive,order,L,nl,budget,nb,book⟩ :=
    paid_ground_sampling_slices (S:=S) (M:=M) par pos base coords cc lo hi wide box origin cap
  refine ⟨q,positive,order,L,nl,budget,nb,?_⟩
  intro c hc J bound Rad cost one nr nc
  obtain ⟨price,hp,draw⟩ := book c hc J bound Rad cost one nr nc
  refine ⟨price,hp,?_⟩
  intro idx finIdx I₀ finSheet site₀ i₀ k₀ σ₀ F₀ D₀ A₀ m h hh small l r d v u prior width mesh mask dv vu unit
    G pol T C degree law hd nn ρ hr radius key center χ compact zone p mark singleton ground coeff grade powers
    scale raw
  have inside (θ) : key θ ∈ zone := ⟨(ρ,θ),⟨hr,mem_univ _⟩,rfl⟩
  refine draw idx I₀ site₀ i₀ k₀ σ₀ F₀ D₀ A₀ h hh small l r d v u prior width mesh mask dv vu unit
    G pol T C degree law hd nn ρ hr radius center p mark singleton ground coeff grade powers scale ?_ ?_
  · intro a b hb z hz j hj
    let L₁ := ContinuousLinearMap.inl ℝ Ang X
    have norm : ‖L₁‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro t
      change ‖(t,(0:X))‖ ≤ 1*‖t‖
      simp [Prod.norm_def]
    have eq (t : Ang) : ((0:Ang),z) + L₁ t = (t,z) := by simp [L₁]
    have bill := material_affine_slice_bound _ ((p a).normalized_ground_smooth (mark a) v)
      ((0:Ang),z) L₁ norm b j
    simp only [eq] at bill
    exact bill.trans (raw a b hb z hz j hj)
  · intro a θ z hz j hj
    let L₂ := ContinuousLinearMap.inr ℝ Ang X
    have norm : ‖L₂‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro t
      change ‖((0:Ang),t)‖ ≤ 1*‖t‖
      simp [Prod.norm_def]
    have eq (t : X) : (key θ,(0:X)) + L₂ t = (key θ,t) := by simp [L₂]
    have bill := material_affine_slice_bound _ ((p a).normalized_ground_smooth (mark a) v)
      (key θ,(0:X)) L₂ norm z j
    simp only [eq] at bill
    exact bill.trans (raw a _ (inside θ) z hz j hj)

#print axioms paid_ground_sampling
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
