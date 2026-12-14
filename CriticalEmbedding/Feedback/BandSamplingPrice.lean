import CriticalEmbedding.Feedback.FinitePhysicalGrid
import CriticalEmbedding.Feedback.SheetCharge
import CriticalEmbedding.Feedback.PositiveStencils

/-! Choose the quadrature fee, number of angular atoms and allowed
exceptional mass before any physical centre, polynomial or eigenvector
is chosen. The output is the original finite Hermitian family. -/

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
variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
variable (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ) (degree : ℕ)
local notation "table" => (G.table pol)
local notation "history" => constructedMeanGrade A (fun z ↦ «D».readGlobalMeanTensor T z.1) C (G.table pol).operator
local notation "input" => (fun q : Fin (degree+1) ↦ (history (degree-q.val)).2)



variable {τ : Type*} [Fintype τ]
local notation "Ang" => EuclideanSpace ℝ τ
local notation "Wide" => (Ang × X) × X


theorem band_sampling_price {stage levels : ℕ}
    (par : PhysicalFeedbackParameters n stage) (pos : 0 < levels)
    (base : Measure Kθ) [IsProbabilityMeasure base] [base.IsOpenPosMeasure]
    [CompactSpace ↥Kθ] [Nonempty ↥Kθ] (coords : Kθ → τ → ℝ) (cc : Continuous coords)
    (lo hi : τ → ℝ) (wide : ∀ j, lo j < hi j)
    (box : Set.pi univ (fun j => Ioo (lo j) (hi j)) ⊆ Set.range coords)
    (origin : Ang) (cap : ℝ) (c : ℝ) (hc : 0 < c) (J : ℕ)
    (B U Rad cost : ℝ) (hB : 0 ≤ B) (hu : 0 ≤ U) (nr : 0 ≤ Rad) (nc : 0 ≤ cost) :
    ∃ q : ℕ, 0 < q ∧ blockExponent stage/640 ≤ stepExponent par levels * (q:ℝ) ∧
    ∃ L : ℕ, 0 < L ∧ ∃ budget > (0:ℝ), ∃ price ≥ (0:ℝ),
    let m := J+q+n+1
    ∀ (h : ℝ), 0 < h → h ≤ 1 →
    ∀ (l : Fin levels) (r d v u w : Pos),
      (v:ℝ) = bandWidth par levels h l.val →
      (d:ℝ) = bandWidth par levels h (l.val+1) →
      (r:ℝ) ≤ (d:ℝ)*h^par.β →
      33 * h^(blockExponent stage/2-blockExponent stage/640) / 128 ≤ (u:ℝ) →
      (d:ℝ) ≤ u → (d:ℝ) ≤ w → (d:ℝ) ≤ 1 →
    ∀ (G : SpatialGaussianFamily A I)
      (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
      (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ) (degree : ℕ),
      samplingProbability G.law₀ = base →
      (∀ a, (d:ℝ) ≤ (G.plan a).cap) →
      (∀ a x θ, 0 ≤ G.historyWeight pol T C degree a d x θ) →
    ∀ ρ ∈ Icc (0:ℝ) cap, ρ ≤ Rad*h^par.β →
    let key := fun θ => origin+ρ • angularVector coords θ
    ∀ χ : I → X → ℝ, (∀ a, ContDiff ℝ ∞ (χ a)) → ∀ compact : ∀ a, HasCompactSupport (χ a),
      (∀ a, WeightedJetBound m w univ (χ a) U) →
    ∀ p : ∀ a, G.PacketPresentation pol T C degree a d key (χ a),
      (∀ a, ∀ b ∈ contractedAngularBody coords origin cap, ∀ z ∈ tsupport (χ a), ∀ y, ∀ k ≤ J,
        ‖iteratedFDeriv ℝ (q+1) (fun t => angularSiteJet (p a).packet k ((t,z),y)) b‖ ≤
          B * Real.exp (-c*‖y‖^2)) →
      (∀ a θ z, (w:ℝ) • z ∈ tsupport (χ a) → ∀ y, ∀ k ≤ m,
        ‖iteratedFDeriv ℝ k (fun t : X × X => (p a).packet ((key θ,(w:ℝ) • t.1),t.2)) (z,y)‖ ≤
          B * Real.exp (-c*‖y‖^2)) →
    ∀ cut : X → ℝ, ContDiff ℝ ∞ cut → WeightedJetBound (J+1) u univ cut cost →
      (∀ x ∈ «D».domain, x ∉ «D».support → cut x = 0) →
    let sites := fun a => physicalLatticeSites (tsupport (χ a)) (compact a) r
    ∀ bad : ∀ a, ↥(sites a) → Set Kθ, (∀ a j, base (bad a j) ≤ ENNReal.ofReal budget) →
    ∃ R : ∀ a, ∀ j : ↥(sites a), PositiveMomentRule (samplingProbability G.law₀)
      (polynomialMoments (polynomialMomentExponent (σ:=τ) q) coords) L,
      let family := fun a => PhysicalStencil.fromPolynomialRule q coords r (χ a) (compact a) (R a)
      (∀ a j t, (R a j).node t ∉ bad a j) ∧
      ∀ a, ForcingJet J d «D».domain «D».support
        ((fun z => cut z • G.historySheet pol T C degree a d z) -
          G.physicalSheet pol T C degree r d cut family a)
        (G.law₀.real univ * price * h^(blockExponent stage/640)) := by
  obtain ⟨q,positive,order⟩ := stencil_order par pos
  obtain ⟨L,nl,budget,nb,cells,_,elect⟩ :=
    PhysicalStencil.positive_stencils base coords cc lo hi wide box q
  obtain ⟨Q,nq,D₀,nd,price⟩ := centred_sheet_price (A:=A) (I:=I)
    base coords cc origin cap c hc q J q B U hB hu
  refine ⟨q,positive,order,L,nl,budget,nb,sheetCharge J q Rad U B Q D₀ cost,
    sheet_charge_nonneg J q nr hu hB nq nd.le nc,?_⟩
  intro m h hp small l r d v u w prior width mesh mask du dw unit
    G pol T C degree law hd nn ρ hr radius key χ sc compact wc p angles centers cut smooth paid off sites bad avoid
  have fine : (r:ℝ) ≤ d :=
    mesh.trans (mul_le_of_le_one_right d.property.le (Real.rpow_le_one hp.le small par.beta_pos.le))
  subst base
  choose R ok using fun a => elect n r (χ a) (compact a) (bad a) (avoid a)
  refine ⟨R,?_⟩
  intro family
  refine ⟨fun a j t => ((ok a).1 j t).2,?_⟩
  intro a
  have approx := price G pol T C degree rfl a r d w fine dw unit (hd a) (nn a)
    ρ hr (χ a) (sc a) (compact a) (wc a) (p a) (angles a) (centers a)
    L (R a) cut cost u du smooth paid off
  exact approx.increase (sheet_charge_price par pos order hp small l r d v u prior width mesh mask
    J q q (Nat.le_succ _) le_rfl nr hu hB nq nd.le nc measureReal_nonneg ⟨hr.1,radius⟩)

#print axioms band_sampling_price
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
