import CriticalEmbedding.Feedback.StencilPrimary

/-! The continuum remainder and the finite quadrature remainders
give the estimate for the actual Hermitian sum on a complete room. -/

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



variable (r d : {s:ℝ//0<s}) (W : CriticalEmbedding.E n → ℝ)
    (D₀ : I → PhysicalStencil (samplingProbability G.law₀) n r)
local notation "Ix" => PhysicalStencil.Labels D₀


theorem combine_physical_sheets (J : ℕ) (price : I → ℝ)
    (sheet : ∀ a, ForcingJet J d «D».domain «D».support
      ((fun z => W z • G.historySheet pol T C degree a d z) -
        G.physicalSheet pol T C degree r d W D₀ a) (price a)) :
    let mass := G.stencilMass pol T C degree r d W D₀
    let U := G.stencilPrimary r d D₀
    ForcingJet J d «D».domain «D».support
      ((fun z => W z • G.historyMean pol T C degree d z) -
        (fun z => ∑ p : Ix, mass p • U.chartMean (site.chart i) p z))
      (∑ a, price a) := by
  intro mass U
  have eq := G.finite_hermitian_sum pol T C degree r d W D₀
  let diff := fun a : I => (fun z => W z • G.historySheet pol T C degree a d z) -
        G.physicalSheet pol T C degree r d W D₀ a
  have join := ForcingJet.sum «D».openDomain «D».buffered Finset.univ diff price
    (fun a _ => sheet a)
  apply ForcingJet.congr «D».openDomain «D».buffered join
  intro z _
  have same : (∑ p : Ix, mass p • U.chartMean (site.chart i) p z) =
      ∑ a : I, G.physicalSheet pol T C degree r d W D₀ a z := congrFun eq z
  simp only [diff,Pi.sub_apply,Finset.sum_sub_distrib,same,G.history_sum_sheets,Finset.sum_apply,
    Finset.smul_sum]

#print axioms combine_physical_sheets

theorem finite_physical_grid_estimate
    (data : ∀ (j : Fin (degree+1)) (a : I), G.Coefficients a (input j)) :
    ∃ cap > (0:ℝ), ∃ flight > 0,
    ∀ J N : ℕ, ∃ fee ≥ (0:ℝ), ∀ d : Pos, (d:ℝ) ≤ cap → (d:ℝ) ≤ 1 →
      (∀ a, G.radius a d ∈ Ioc (0:ℝ) 1 ∧ |(d:ℝ)/G.radius a d| ≤ flight) →
      (∀ a x θ, 0 ≤ G.historyWeight pol T C degree a d x θ) →
      ∀ (W : X → ℝ) (cost : ℝ),
        ForcingJet J d «D».domain «D».domain W cost →
        (∀ z ∈ «D».domain, z ∉ «D».support → W z = 0) →
      ∀ (r : Pos) (D₁ : I → PhysicalStencil (samplingProbability G.law₀) n r)
        (price : I → ℝ),
      (∀ a, ForcingJet J d «D».domain «D».support
        ((fun z => W z • G.historySheet pol T C degree a d z) -
          G.physicalSheet pol T C degree r d W D₁ a) (price a)) →
      let read := normalMeanStressReader «D».stress
      let w := polynomialNormalDifference «D» A table T C d degree
      let approx := fun x => W x • read («D».readGlobalMeanTensor T x + w x)
      let mass := G.stencilMass pol T C degree r d W D₁
      let U := G.stencilPrimary r d D₁
      let grid := fun z => ∑ p : PhysicalStencil.Labels D₁, mass p • U.chartMean (site.chart i) p z
      let tail := (d:ℝ)^(degree+1) + ∑ a, (G.radius a d)^N
      ForcingJet J d «D».domain «D».support (approx - grid)
        ((2:ℝ)^J*cost*(‖read‖*(fee*tail)) + ∑ a, price a) := by
  obtain ⟨cap,pos,flight,hf,pay⟩ := G.physical_history_estimate pol T C degree data
  refine ⟨cap,pos,flight,hf,?_⟩
  intro J N
  obtain ⟨fee,hn,uniform⟩ := pay J N
  refine ⟨fee,hn,?_⟩
  intro d hd small radii nn W cost cut off r D₁ price sheet read w approx mass U grid tail
  have initial := uniform d hd small radii nn W cost cut off
  have sampled := G.combine_physical_sheets pol T C degree r d W D₁ J price sheet
  have total := ForcingJet.add «D».openDomain «D».buffered initial sampled
  rw [sub_add_sub_cancel] at total
  exact total

#print axioms finite_physical_grid_estimate
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
