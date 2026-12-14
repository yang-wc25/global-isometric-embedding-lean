import CriticalEmbedding.Feedback.RoomResidual
import CriticalEmbedding.Feedback.RoomGram

/-! A single choice of normal fields turns the original chart
quadrature errors into a global defect. The sum is over the occupied
rooms and preserves the partition of unity before any differentiation. -/

noncomputable section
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


theorem finite_strain_read (F : M → Y) (σ : ℝ)
    (W : Fin cnt → QuarticMeanField n M) (e : OpenPartialHomeomorph M X) (z : X) :
    chartTensorField e (linearStrain (I:=IM) σ F (finiteNormalMean Finset.univ W).field) z =
      ∑ i, chartTensorField e (linearStrain (I:=IM) σ F (W i).field) z := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro t
  simp only [ContinuousLinearMap.sum_apply]
  exact (finite_normal_mean_strain Finset.univ W F σ).2 (e.symm z)
    (inverseChartTangent e z u) (inverseChartTangent e z t)

theorem rooms_defect_identity (P : Fin cnt → NormalPlan S site T J v d)
    (A : PhysicalBand n M) (room : Fin A.count → Fin cnt)
    (W : Fin cnt → QuarticMeanField n M) (partition : ∀ x, (∑ i, (P i).mask x) = 1)
    (e : OpenPartialHomeomorph M X) :
    let G := fun i => A.gramOn (Finset.univ.filter fun j => room j = i)
    chartTensorField e ((A.withNormals W).defect site T).val =
      fun z => ∑ i, (1:ℝ) • chartTensorField e ((P i).residual (W i) (G i)) z := by
  intro G
  funext z
  change chartTensorField e (T.val - A.gramSection.val -
    linearStrain (I:=IM) site.slope site.G (finiteNormalMean Finset.univ W).field) z = _
  rw [chartTensorField_sub,chartTensorField_sub]
  simp only [Pi.sub_apply]
  rw [finite_strain_read, sum_rooms_gram A room e z]
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro w
  simp only [NormalPlan.read_residual,Pi.sub_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    one_mul,Finset.sum_sub_distrib,← Finset.sum_mul,partition,G]
  ring

#print axioms finite_strain_read
#print axioms rooms_defect_identity

theorem nominal_room_estimate (P : Fin cnt → NormalPlan S site T J v d)
    (A : PhysicalBand n M) (room : Fin A.count → Fin cnt)
    (W : Fin cnt → QuarticMeanField n M) (data : ∀ i, RoomRead (P i) (W i))
    (partition : ∀ x, (∑ i, (P i).mask x) = 1)
    (covered : ∀ j, tsupport (A.primary.realPosition j) ⊆ (P (room j)).region ∧
      tsupport (A.primary.imagPosition j) ⊆ (P (room j)).region)
    (rooms : ℕ)
    (overlap : ∀ x : M, (Finset.univ.filter fun i => x ∈ (P i).region).card ≤ rooms)
    (N : ℕ) (small : (d:ℝ) ≤ 1) (E₀ : ℝ) (nn : 0 ≤ E₀)
    (target : ∀ i, ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T.val) (site.chart i).target)
    (approximation : ∀ i,
      let e := site.chart (P i).owner
      let H := A.gramOn (Finset.univ.filter fun j => room j = i)
      ForcingJet N d (P i).chart.domain (P i).chart.support
        ((P i).nominal - chartTensorField e H.val) E₀) :
    Priced site ((A.withNormals W).defect site T) N d
      ((rooms:ℝ)*(forcingTransitionPrice (site.transition N) N * E₀)) := by
  intro b
  let assigned := fun i => Finset.univ.filter fun j => room j = i
  let gram := fun i => A.gramOn (assigned i)
  let errors := fun i => (P i).residual (W i) (gram i)
  have maximal (a : idx) : site.chart a ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have body (i : Fin cnt) (j : Fin A.count) (hj : j ∈ assigned i) :
      tsupport (A.primary.realPosition j) ⊆ (P i).region ∧
      tsupport (A.primary.imagPosition j) ⊆ (P i).region := by
    rw [← (show room j = i from (Finset.mem_filter.mp hj).2)]
    exact covered j
  have observed (i : Fin cnt) (a : idx) :=
    price_gram_on A (assigned i) (site.chart a) (maximal a)
      (P i).region (P i).region_closed (body i)
  have count (x : M) :
      (∑ i : Fin cnt with x ∈ (P i).region, |(1:ℝ)|) ≤ (rooms:ℝ) := by
    simp only [abs_one,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast overlap x
  have total := observer_sum site (fun i => (P i).owner) errors (fun i => (P i).region)
    (fun i => (P i).body) (fun _ => 1) (N:=N) small nn (Nat.cast_nonneg rooms)
    (fun i a => (P i).residual_smooth (W i) (gram i) (site.chart a) (maximal a)
      (target a) (observed i a).1)
    (fun i a => (P i).residual_off (W i) (gram i) (site.chart a) (data i) (observed i a).2)
    (fun i => (P i).residual_owner (W i) (gram i) (data i) (target _) (observed i _).1
      (approximation i)) count b
  rw [rooms_defect_identity P A room W partition]
  exact total

#print axioms nominal_room_estimate

end PhysicalBand
end CriticalEmbedding.Feedback
