import CriticalEmbedding.Feedback.NormalFamily

/-! The nominal mean on a room uses its entire assigned subset
of the original sampled fields, including their real and imaginary
parts and all weights. -/

noncomputable section
noncomputable section
noncomputable section
open Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "IM" => 𝓘(ℝ,X)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000


namespace PhysicalBand
variable {m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
local notation "Site" => MixedPhysicalSite Key idx n M


open CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets RealizedNormalMean
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxSize 4096

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]


open IsManifold CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)
local notation "Raw" => TensorSection (I:=IM) (M:=M)
variable [T2Space M] [CompactSpace M]


variable {site : MixedPhysicalSite (ℕ⊕ℕ) idx n M}
  {T : SymmetricTensorSection (I:=𝓘(ℝ,CriticalEmbedding.E n)) (M:=M)}
  {J cnt : ℕ} {v d : {s:ℝ//0<s}}


def gramOn (A : PhysicalBand n M) (I : Finset (Fin A.count)) : Tensor := by
  let G := fun i => physicalHermitianMeanTensor (A.primary.realPosition i) (A.primary.imagPosition i)
  refine ⟨fun x => ∑ i ∈ I, (G i).val x,?_⟩
  intro x
  constructor
  intro u w
  simp only [LinearMap.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => ((G i).property x).eq u w)

theorem read_gram_on (A : PhysicalBand n M) (I : Finset (Fin A.count))
    (e : OpenPartialHomeomorph M X) :
    chartTensorField e (A.gramOn I).val =
      fun z => ∑ i ∈ I, A.primary.chartMean e i z := by
  funext z
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro w
  simp only [ContinuousLinearMap.sum_apply]
  let x := e.symm z
  let L := inverseChartTangent e z
  change (∑ i ∈ I, (physicalHermitianMeanTensor
    (A.primary.realPosition i) (A.primary.imagPosition i)).val x) (L u) (L w) = _
  simp only [LinearMap.sum_apply]
  rfl

#print axioms read_gram_on

theorem price_gram_on (A : PhysicalBand n M) (I : Finset (Fin A.count))
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    (R : Set M) (closed : IsClosed R)
    (supp : ∀ i ∈ I, tsupport (A.primary.realPosition i) ⊆ R ∧
      tsupport (A.primary.imagPosition i) ⊆ R) :
    let f := chartTensorField e (A.gramOn I).val
    ContDiffOn ℝ ∞ f e.target ∧ ∀ z ∈ e.target, e.symm z ∉ R → f z = 0 := by
  intro f
  unfold f
  rw [read_gram_on]
  let one (i : Fin A.count) : GlobalSamplingPrimary Unit n M :=
    ⟨fun _ => A.primary.realPosition i,fun _ => A.primary.imagPosition i,
      fun _ => A.primary.realSmooth i,fun _ => A.primary.imagSmooth i⟩
  refine ⟨ContDiffOn.sum (fun i _ => (one i).chartMean_smooth e he ()),?_⟩
  intro z hz miss
  apply Finset.sum_eq_zero
  intro i hi
  let atom := one i
  have zero := atom.chartMean_eventually_zero_off e he R closed (fun _ => supp i hi) hz miss
  exact zero.self_of_nhds ()

#print axioms price_gram_on

theorem sum_rooms_gram (A : PhysicalBand n M) (room : Fin A.count → Fin cnt)
    (e : OpenPartialHomeomorph M X) (z : X) :
    chartTensorField e A.gramSection.val z =
      ∑ i, chartTensorField e (A.gramOn (Finset.univ.filter fun j => room j = i)).val z := by
  change chartTensorField e (A.gramOn Finset.univ).val z = _
  simp only [read_gram_on,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

#print axioms sum_rooms_gram

end PhysicalBand
end CriticalEmbedding.Feedback
