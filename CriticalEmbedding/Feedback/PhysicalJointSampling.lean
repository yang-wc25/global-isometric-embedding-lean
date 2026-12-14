import CriticalEmbedding.Feedback.PhysicalBandSampling

/-! Sampling at prescribed joint nodes. The grid estimate is uniform in
the moment count and uses the supplied positive weights unaltered. -/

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

private abbrev sharedMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev sharedMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev sharedMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] sharedMapNorm sharedMapSeminorm sharedMapSpace

private abbrev sharedMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev sharedMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := sharedMapNorm A B
  infer_instance

attribute [local instance 2300] sharedMapOpNorm sharedMapTopology

private abbrev sharedDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] sharedDualSeminorm

private abbrev sharedFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev sharedFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] sharedFormNorm sharedFormSeminorm

private abbrev sharedFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] sharedFormSpace




variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "IM" => 𝓘(ℝ,X)
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

namespace SpatialGaussianFamily
variable {τ : Type*} [Fintype τ]
local notation "Ang" => EuclideanSpace ℝ τ
universe uIdx uSheet

theorem prescribed_grid_sampling {stage levels : ℕ}
    (par : PhysicalFeedbackParameters n stage) (pos : 0 < levels)
    (base : Measure Kθ) [IsProbabilityMeasure base] [base.IsOpenPosMeasure]
    [CompactSpace ↥Kθ] [Nonempty ↥Kθ] (coords : Kθ → τ → ℝ) (cc : Continuous coords)
    (origin : Ang) (q : ℕ)
    (order : blockExponent stage/640 ≤ stepExponent par levels * (q:ℝ)) :
    ∀ (c : ℝ), 0 < c → ∀ (J : ℕ) (B U Rad cost : ℝ),
      0 ≤ B → 0 ≤ U → 0 ≤ Rad → 0 ≤ cost → ∃ price ≥ (0:ℝ),
    ∀ (idx : Type uIdx) [Fintype idx] (I₀ : Type uSheet) [Fintype I₀]
      (site₀ : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M) (i₀ : idx)
      (k₀ : ℕ) (σ₀ : ℝ) (F₀ : M → CriticalEmbedding.E (criticalDim n))
      (D₀ : NormalMeanChart S k₀ F₀ (site₀.chart i₀) σ₀)
      (A₀ : (z : D₀.domain) → PhysicalMeanCover D₀ z.1 z.2 Kθ),
    let m := J+q+n+1
    ∀ (h : ℝ), 0 < h → h ≤ 1 →
    ∀ (l : Fin levels) (r d v u w : Pos),
      (v:ℝ) = bandWidth par levels h l.val →
      (d:ℝ) = bandWidth par levels h (l.val+1) →
      (r:ℝ) ≤ (d:ℝ)*h^par.β →
      33 * h^(blockExponent stage/2-blockExponent stage/640) / 128 ≤ (u:ℝ) →
      (d:ℝ) ≤ u → (d:ℝ) ≤ w → (d:ℝ) ≤ 1 →
    ∀ (G : SpatialGaussianFamily A₀ I₀)
      (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
      (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ) (degree : ℕ),
      samplingProbability G.law₀ = base →
      (∀ a, (d:ℝ) ≤ (G.plan a).cap) →
      (∀ a x θ, 0 ≤ G.historyWeight pol T C degree a d x θ) →
    ∀ ρ ≥ (0:ℝ), ρ ≤ Rad*h^par.β →
    let key := fun θ => origin+ρ • angularVector coords θ
    ∀ χ : I₀ → X → ℝ, (∀ a, ContDiff ℝ ∞ (χ a)) → ∀ compact : ∀ a, HasCompactSupport (χ a),
      (∀ a, WeightedJetBound m w univ (χ a) U) →
    ∀ p : ∀ a, G.PacketPresentation pol T C degree a d key (χ a),
      (∀ a, ∀ b ∈ contractedAngularBody coords origin ρ, ∀ z ∈ tsupport (χ a), ∀ y, ∀ k ≤ J,
        ‖iteratedFDeriv ℝ (q+1) (fun t => angularSiteJet (p a).packet k ((t,z),y)) b‖ ≤
          B * Real.exp (-c*‖y‖^2)) →
      (∀ a θ z, (w:ℝ) • z ∈ tsupport (χ a) → ∀ y, ∀ k ≤ m,
        ‖iteratedFDeriv ℝ k (fun t : X × X => (p a).packet ((key θ,(w:ℝ) • t.1),t.2)) (z,y)‖ ≤
          B * Real.exp (-c*‖y‖^2)) →
    ∀ cut : X → ℝ, ContDiff ℝ ∞ cut → WeightedJetBound (J+1) u univ cut cost →
      (∀ x ∈ D₀.domain, x ∉ D₀.support → cut x = 0) →
    let sites := fun a => physicalLatticeSites (tsupport (χ a)) (compact a) r
    ∀ (L : ℕ) (R : ∀ a, ∀ j : ↥(sites a), PositiveMomentRule (samplingProbability G.law₀)
      (polynomialMoments (polynomialMomentExponent (σ:=τ) q) coords) L),
      let family := fun a => PhysicalStencil.fromPolynomialRule q coords r (χ a) (compact a) (R a)
      (∀ a j, let φ := polynomialMoments (polynomialMomentExponent (σ:=τ) q) coords
        (∑ t, G.law₀.real univ * (R a j).weight t) = G.law₀.real univ ∧
        (∑ t, (G.law₀.real univ * (R a j).weight t) • φ ((R a j).node t)) =
          ∫ θ, φ θ ∂G.law₀) ∧
      ForcingJet J d D₀.domain D₀.support
        ((fun z => cut z • G.historyMean pol T C degree d z) -
          G.paidGrid pol T C degree r d cut family)
        ((Fintype.card I₀:ℝ) * (G.law₀.real univ * price * h^(blockExponent stage/640))) := by
  intro c hc J B U Rad cost hB hu nr nc
  obtain ⟨Q,nq,price⟩ := moving_sampling_price (n:=n) (B:=ChartForm X)
    base coords cc c hc q J q B U hB hu
  obtain ⟨D₁,nd,shift⟩ := column_defect_price (n:=n) (B:=ChartForm X)
    (Θ:=↥Kθ) (σ:=τ) (V:=EuclideanSpace ℝ (PolynomialMomentIndex τ q)) J c hc
  refine ⟨sheetCharge J q Rad U B Q D₁ cost,
    sheet_charge_nonneg J q nr hu hB nq nd.le nc,?_⟩
  intro idx finIdx I₀ finSheet site₀ i₀ k₀ σ₀ F₀ D₀ A₀ m h hp small l r d v u w prior width mesh mask du dw unit
    G pol T C degree law hd nn ρ hr radius key χ sc compact wc p angles centers cut smooth paid off sites L R
  have fine : (r:ℝ) ≤ d :=
    mesh.trans (mul_le_of_le_one_right d.property.le (Real.rpow_le_one hp.le small par.beta_pos.le))
  subst base
  intro family
  constructor
  · letI := G.law₀_finite
    intro a j
    exact (R a j).original_moments
  have live : ForcingJet J d univ univ cut cost :=
    restore_observer_width d du cut smooth
      ⟨paid.1,fun k hk z hz => paid.2 k (Nat.le_succ_of_le hk) z hz⟩
  have win : ForcingJet J d D₀.domain D₀.domain cut cost :=
    ⟨live.smooth.mono (subset_univ _),(live.smooth.mono (subset_univ _)).of_le (by simp),
      live.budget.2.1,fun k hk z _ => live.budget.2.2 k hk z (mem_univ _)⟩
  apply G.paid_grid_error pol T C degree r d cut family J
  intro a
  have sample := price origin ρ r d w fine dw unit ρ ⟨hr,le_rfl⟩ (χ a) (sc a) (compact a) (wc a)
    (p a).packet (p a).packet_smooth (angles a) (centers a) L (R a)
  have first := (p a).packet_physical_transfer r (compact a) (R a) (hd a) (nn a)
    cut cost _ win off sample
  have bound (x : X) (_ : x ∈ tsupport (χ a)) : |χ a x| ≤ U := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
      (wc a).2 0 (Nat.zero_le _) x (mem_univ _)
  have columns := shift (samplingProbability G.law₀)
    (polynomialMoments (polynomialMomentExponent (σ:=τ) q) coords) L cut smooth
    r d u fine du cost paid (sites a) (R a) key (χ a) (p a).packet (p a).packet_smooth U B hu hB bound
    (fun j hj => (mem_physicalLatticeSites _ (compact a) r j).mp hj)
    w (fun θ z hz y k hk => centers a θ z hz y k (by unfold m; omega))
  have moved := (p a).packet_move_mask cut r (compact a) (R a) (hd a) (nn a) _ columns
  have total := ForcingJet.add D₀.openDomain D₀.buffered first moved
  rw [sub_add_sub_cancel] at total
  exact total.increase (sheet_charge_price par pos order hp small l r d v u prior width mesh mask
    J q q (Nat.le_succ _) le_rfl nr hu hB nq nd.le nc measureReal_nonneg ⟨hr,radius⟩)

#print axioms prescribed_grid_sampling
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
