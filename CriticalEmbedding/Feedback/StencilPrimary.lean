import CriticalEmbedding.Feedback.PhysicalStencil

/-! The material grid is indexed by the true sheet, lattice point
and selected atom. Recover the whole finite family without replacing
the physical fields by a tensor-valued surrogate. -/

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


def stencilMass (p : Ix) : ℝ :=
  let D₁ := D₀ p.1
  G.siteMass pol T C degree p.1 r d (fun z => W z * D₁.cut z)
    (D₁.centre p.2) (D₁.angle p.2) (D₁.weight p.2)

def stencilPrimary : GlobalSamplingPrimary Ix n M where
  realPosition p :=
    let x := (D₀ p.1).centre p.2
    ((G.plan p.1).family d x).realPosition ((D₀ p.1).angle p.2)
  imagPosition p :=
    let x := (D₀ p.1).centre p.2
    ((G.plan p.1).family d x).imagPosition ((D₀ p.1).angle p.2)
  realSmooth p := ((G.plan p.1).family d _).realSmooth _
  imagSmooth p := ((G.plan p.1).family d _).imagSmooth _

theorem stencil_mass_bound {B : ℝ} (p : Ix)
    (bounds : G.siteFactor pol T C degree p.1 d (fun z => W z * (D₀ p.1).cut z)
      ((D₀ p.1).centre p.2) ((D₀ p.1).angle p.2) ∈ Icc (0:ℝ) B) :
    G.stencilMass pol T C degree r d W D₀ p ∈ Icc (0:ℝ) (((r:ℝ)/d)^n * B) :=
  G.site_mass_bound pol T C degree p.1 r d _ _ ((D₀ p.1).rule p.2.1) p.2.2 bounds

#print axioms stencil_mass_bound

def physicalSheet (a : I) : X → ChartForm X :=
  PacketPresentation.centreFields (G:=G) (pol:=pol) (T:=T) (C:=C) (degree:=degree)
    (a:=a) (d:=d) W r (D₀ a).compact (D₀ a).rule

theorem finite_hermitian_sum :
    let mass := G.stencilMass pol T C degree r d W D₀
    let U := G.stencilPrimary r d D₀
    (fun z => ∑ p : Ix, mass p • U.chartMean (site.chart i) p z) =
      (fun z => ∑ a : I, G.physicalSheet pol T C degree r d W D₀ a z) := by
  intro mass U
  funext z
  rw [PhysicalStencil.sum_labels]
  rfl

#print axioms finite_hermitian_sum

end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
