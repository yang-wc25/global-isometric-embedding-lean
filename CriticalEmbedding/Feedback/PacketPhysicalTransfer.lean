import CriticalEmbedding.Feedback.PhysicalSiteMass

/-! Pay the error of the real physical atom sum under the actual
observation mask, with the original Haar normalization. -/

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


namespace PacketPresentation
variable {G pol T C degree} {a : I} {d : {s:ℝ//0<s}}
  {key : Kθ → EuclideanSpace ℝ τ} {χ : CriticalEmbedding.E n → ℝ}
  (p : G.PacketPresentation pol T C degree a d key χ)


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {φ : Kθ → V} {L J : ℕ}

theorem packet_physical_transfer (r : Pos) (compact : HasCompactSupport χ)
    (R : ∀ j : ↥(physicalLatticeSites (tsupport χ) compact r),
      PositiveMomentRule (samplingProbability G.law₀) φ L)
    (hd : (d:ℝ) ≤ (G.plan a).cap)
    (nn : ∀ x θ, 0 ≤ G.historyWeight pol T C degree a d x θ)
    (cut : X → ℝ) (cost price : ℝ)
    (mask : ForcingJet J d «D».domain «D».domain cut cost)
    (off : ∀ x ∈ «D».domain, x ∉ «D».support → cut x = 0) :
    let sites := physicalLatticeSites (tsupport χ) compact r
    let grid := sampledFields (G:=G) (pol:=pol) (T:=T) (C:=C) (degree:=degree) (a:=a) (d:=d) r compact R
    let target := G.historySheet pol T C degree a d
    ForcingJet J d univ univ (angularSiteSample sites r d R key χ p.packet -
      angularSiteContinuum (samplingProbability G.law₀) key χ p.packet d) price →
    ForcingJet J d «D».domain «D».support
      ((fun z => cut z • target z) - (fun z => cut z • grid z))
      ((2:ℝ)^J * cost * (G.law₀.real univ * price)) := by
  intro sites grid target paid
  let m := G.law₀.real univ
  let sample := angularSiteSample sites r d R key χ p.packet
  let mean := angularSiteContinuum (samplingProbability G.law₀) key χ p.packet d
  have fullBound := ForcingJet.neg isOpen_univ Subset.rfl
    (ForcingJet.scale isOpen_univ Subset.rfl m paid)
  rw [abs_of_nonneg (show 0 ≤ m from measureReal_nonneg)] at fullBound
  have localBound : ForcingJet J d «D».domain «D».domain (-(m • (sample - mean))) (m*price) :=
    ⟨fullBound.smooth.mono (subset_univ _),(fullBound.smooth.mono (subset_univ _)).of_le (by simp),
      fullBound.budget.2.1,fun k hk x _ => fullBound.budget.2.2 k hk x (mem_univ _)⟩
  have evidence := ForcingJet.product «D».openDomain Subset.rfl mask localBound
  have whole : ForcingJet J d «D».domain «D».domain
      ((fun z => cut z • target z) - (fun z => cut z • grid z))
      ((2:ℝ)^J * cost * (m * price)) := by
    apply ForcingJet.congr «D».openDomain Subset.rfl evidence
    intro z hz
    by_cases hit : z ∈ «D».support
    · have e : m • mean z = target z := p.packet_probability_continuum hd nn hit
      have f : m • sample z = grid z := p.packet_sample r compact R hd nn («D».inside hz)
      simp only [Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_sub,neg_sub,e,f]
    · simp only [Pi.sub_apply,off z hz hit,zero_smul,sub_zero]
  exact ⟨whole.smooth,whole.budget.1,whole.budget.2.1,
    fun k hk z hz => whole.budget.2.2 k hk z («D».buffered hz)⟩

#print axioms packet_physical_transfer
end PacketPresentation
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
