import CriticalEmbedding.Feedback.WindowedError
import CriticalEmbedding.Endpoint.SpatialMaterialRows

/-! The continuum error uses the original angular law, the same
intensity history that prices the installed displacement, and a
variable mask on the entire support. -/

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

def historyIntegral (d : ℝ) (x : X) : StrongDual ℝ S :=
  let packet := fun z b l => ∑ j : Fin (degree+1), d^j.val * (history j.val).2 z b l
  let source := fun a => (G.mother pol a).atNativeCenter x
  ∑ a, (source a).transport
    (∫ y, (source a).physicalAmplitude packet y d ∂(source a).nativeMeasure)


/-- One remainder constant for every evaluation of this history in
its admitted interval, including points on the boundary of the mask. -/
theorem windowed_continuum
    (data : ∀ (j : Fin (degree+1)) (a : I), G.Coefficients a (input j)) :
    ∃ cap > (0:ℝ), (∀ a, cap ≤ (G.plan a).cap) ∧ ∃ flight > 0,
    ∀ J N : ℕ, ∃ fee ≥ (0:ℝ), ∀ d : Pos, (d:ℝ) ≤ cap → (d:ℝ) ≤ 1 →
      (∀ a, G.radius a d ∈ Ioc (0:ℝ) 1 ∧ |(d:ℝ)/G.radius a d| ≤ flight) →
      ∀ (cut : X → ℝ) (cost : ℝ),
        ForcingJet J d «D».domain «D».domain cut cost →
        (∀ z ∈ «D».domain, z ∉ «D».support → cut z = 0) →
      let read := normalMeanStressReader «D».stress
      let w := polynomialNormalDifference «D» A table T C d degree
      let approx := fun x => cut x • read («D».readGlobalMeanTensor T x + w x)
      let actual := fun x => cut x • read (G.historyIntegral pol T C degree d x)
      let tail := (d:ℝ)^(degree+1) + ∑ a, (G.radius a d)^N
      ForcingJet J d «D».domain «D».support (approx - actual) ((2:ℝ)^J*cost*(‖read‖*(fee*tail))) := by
  obtain ⟨Z,compact,cover,inside⟩ := exists_compact_between «D».compact «D».openDomain «D».buffered
  obtain ⟨r,positive,admitted,flight,fp,run⟩ :=
    G.exists_constructed_history_continuum_jet_remainder pol T C degree data Z compact inside
  refine ⟨r,positive,admitted,flight,fp,?_⟩
  intro J N
  obtain ⟨fee,fn,uniform⟩ := run J N
  refine ⟨fee,fn,?_⟩
  intro d hd small allowed cut cost mask off read w approx actual tail
  let g := G.historyIntegral pol T C degree d
  let f := fun x => «D».readGlobalMeanTensor T x + w x
  have tn : 0 ≤ tail := add_nonneg (pow_nonneg d.property.le _)
    (Finset.sum_nonneg (fun a _ => pow_nonneg (allowed a).1.1.le _))
  have here (x : X) (hx : x ∈ Z) := (uniform d ⟨d.property,hd⟩ allowed ⟨x,inside hx⟩ hx).2
  exact windowed_error_jet d small «D».domain «D».support Z «D».openDomain «D».compact cover
    inside read f g cut mask off (fun x hx => (here x hx).1) (mul_nonneg fn tn)
    (fun x hx => (here x hx).2)

#print axioms windowed_continuum

end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
