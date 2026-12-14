import CriticalEmbedding.Feedback.PacketPhysicalTransfer

/-! The preselected quadrature constant is independent of the
Gaussian marks, the physical field, and the number of retained centres. -/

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


theorem physical_sheet_price (base : Measure Kθ) [IsProbabilityMeasure base]
    [CompactSpace ↥Kθ] (coords : Kθ → τ → ℝ) (cc : Continuous coords)
    (origin : Ang) (cap : ℝ) (c : ℝ) (hc : 0 < c)
    (P₀ J N : ℕ) (B U : ℝ) (hB : 0 ≤ B) (hu : 0 ≤ U) :
    let m := J+N+n+1
    ∃ Q ≥ (0:ℝ), ∀ (G : SpatialGaussianFamily A I)
      (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
      (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ) (degree : ℕ),
      samplingProbability G.law₀ = base →
      ∀ (a : I) (r d w : Pos), (r:ℝ) ≤ d → (d:ℝ) ≤ w → (d:ℝ) ≤ 1 →
        (d:ℝ) ≤ (G.plan a).cap → (∀ x θ, 0 ≤ G.historyWeight pol T C degree a d x θ) →
      ∀ ρ ∈ Icc (0:ℝ) cap,
      let key := fun θ => origin+ρ • angularVector coords θ
      ∀ χ : X → ℝ, ContDiff ℝ ∞ χ → ∀ compact : HasCompactSupport χ,
        WeightedJetBound m w univ χ U →
      ∀ p : G.PacketPresentation pol T C degree a d key χ,
        (∀ b ∈ contractedAngularBody coords origin cap, ∀ z ∈ tsupport χ, ∀ y, ∀ k ≤ J,
          ‖iteratedFDeriv ℝ (P₀+1) (fun u => angularSiteJet p.packet k ((u,z),y)) b‖ ≤
            B * Real.exp (-c*‖y‖^2)) →
        (∀ θ z, (w:ℝ) • z ∈ tsupport χ → ∀ y, ∀ k ≤ m,
          ‖iteratedFDeriv ℝ k (fun t : X × X => p.packet ((key θ,(w:ℝ) • t.1),t.2)) (z,y)‖ ≤
            B * Real.exp (-c*‖y‖^2)) →
      let sites := physicalLatticeSites (tsupport χ) compact r
      ∀ L : ℕ, ∀ R : ∀ j : ↥sites,
        PositiveMomentRule (samplingProbability G.law₀)
          (polynomialMoments (polynomialMomentExponent (σ:=τ) P₀) coords) L,
      ∀ (cut : X → ℝ) (cost : ℝ),
        ForcingJet J d «D».domain «D».domain cut cost →
        (∀ x ∈ «D».domain, x ∉ «D».support → cut x = 0) →
      let grid := PacketPresentation.sampledFields (G:=G) (pol:=pol) (T:=T)
        (C:=C) (degree:=degree) (a:=a) (d:=d) r compact R
      let target := G.historySheet pol T C degree a d
      ForcingJet J d «D».domain «D».support
        ((fun z => cut z • target z) - (fun z => cut z • grid z))
        ((2:ℝ)^J * cost * (G.law₀.real univ * (Q * (ρ^(P₀+1)+((r:ℝ)/d)^N)))) := by
  intro m
  obtain ⟨Q,nq,price⟩ := simultaneous_sampling_price (n:=n) (B:=ChartForm X)
    base coords cc origin cap c hc P₀ J N B U hB hu
  refine ⟨Q,nq,?_⟩
  intro G pol T C degree law a r d w rd dw unit hd nn ρ hr key χ sc compact wc p
    angles centers sites L R cut cost paid off grid target
  apply p.packet_physical_transfer r compact R hd nn cut cost _ paid off
  subst base
  exact price r d w rd dw unit ρ hr χ sc compact wc p.packet p.packet_smooth angles centers L R

#print axioms physical_sheet_price

end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
