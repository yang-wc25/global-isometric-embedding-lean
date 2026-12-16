import CriticalEmbedding.Feedback.NormalPlan

/-! Choose all the fields at once and sum only the bills of the
rooms occupied at the point. The estimates apply to any measured
primary with these same normal summands. -/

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

def withNormals (A : PhysicalBand n M) (W : Fin cnt → QuarticMeanField n M) :
    PhysicalBand n M := { A with normals := cnt, field := W }

def RoomRead (P : NormalPlan S site T J v d) (W : QuarticMeanField n M) : Prop :=
  tsupport W.field ⊆ P.region ∧
    ∀ z ∈ P.chart.domain,
      chartTensorField (site.chart P.owner) (linearStrain (I:=IM) site.slope site.G W.field) z +
        P.nominal z =
      P.mask ((site.chart P.owner).symm z) • chartTensorField (site.chart P.owner) T.val z

theorem occupied_price_add (region : Fin cnt → Set M) (price : Fin cnt → ℝ)
    {K : ℝ} (nn : 0 ≤ K) (each : ∀ i, price i ≤ K)
    (rooms : ℕ) (x : M)
    (few : (Finset.univ.filter fun i => x ∈ region i).card ≤ rooms) :
    ∑ i, normalMeanOccupiedPrice (region i) x (price i) ≤ (rooms:ℝ)*K := by
  classical
  let kept := Finset.univ.filter fun i => x ∈ region i
  have eq : ∑ i, normalMeanOccupiedPrice (region i) x (price i) = ∑ i ∈ kept, price i := by
    simp only [kept,Finset.sum_filter,normalMeanOccupiedPrice]
  rw [eq]
  calc
    _ ≤ ∑ _i ∈ kept, K := Finset.sum_le_sum (fun i _ => each i)
    _ = (kept.card:ℝ)*K := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast few) nn

#print axioms occupied_price_add


/-- Retain the fitted germ on the actual fields chosen by the room
construction. The strain equation alone does not identify this germ. -/
theorem assemble_normal_plans_at_source (P : Fin cnt → NormalPlan S site T J v d)
    (rooms : ℕ) (K fee : ℝ) (nn : 0 ≤ K)
    (cap : ∀ i, (normalMeanChartPrice site J:ℝ)*(P i).price ≤ K)
    (overlap : ∀ x : M, (Finset.univ.filter fun i => x ∈ (P i).region).card ≤ rooms)
    (reserve : (rooms:ℝ)*K ≤ fee*site.δ^(-1:ℝ)) :
    ∃ W : Fin cnt → QuarticMeanField n M, (∀ i, RoomRead (P i) (W i)) ∧
      (∀ i, ∀ z ∈ (P i).fitted.domain,
        (W i).field ∘ ((site.chart (P i).owner).symm : X → M) =ᶠ[𝓝 z] (P i).fitted.position) ∧
      ∀ A : PhysicalBand n M, Nonempty (LocalNormals S site (A.withNormals W) J v fee) := by
  choose source cost rest using fun i => (P i).place.2
  choose W support germ read using rest
  refine ⟨W,fun i => ⟨support i,read i⟩,germ,?_⟩
  intro A
  refine ⟨{
    owner := fun i => (P i).owner
    rank := fun i => (P i).rank
    chart := fun i => (P i).fitted
    body := fun i => (P i).body
    support := support
    kernel := fun i => (P i).place.1
    germ := germ
    source := source
    price := ?_ }⟩
  intro b z _
  have each (i : Fin cnt) :
      (normalMeanChartPrice site J:ℝ)*(source i).positionPrice (P i).fitted ≤ K := by
    rw [cost i]
    exact cap i
  exact (occupied_price_add (fun i => (P i).region)
    (fun i => (normalMeanChartPrice site J:ℝ)*(source i).positionPrice (P i).fitted)
    nn each rooms ((site.chart b).symm z) (overlap _)).trans reserve

#print axioms assemble_normal_plans_at_source

theorem assemble_normal_plans (P : Fin cnt → NormalPlan S site T J v d)
    (rooms : ℕ) (K fee : ℝ) (nn : 0 ≤ K)
    (cap : ∀ i, (normalMeanChartPrice site J:ℝ)*(P i).price ≤ K)
    (overlap : ∀ x : M, (Finset.univ.filter fun i => x ∈ (P i).region).card ≤ rooms)
    (reserve : (rooms:ℝ)*K ≤ fee*site.δ^(-1:ℝ)) :
    ∃ W : Fin cnt → QuarticMeanField n M, (∀ i, RoomRead (P i) (W i)) ∧
      ∀ A : PhysicalBand n M, Nonempty (LocalNormals S site (A.withNormals W) J v fee) := by
  obtain ⟨W,read,_,paid⟩ := assemble_normal_plans_at_source P rooms K fee nn cap overlap reserve
  exact ⟨W,read,paid⟩

#print axioms assemble_normal_plans

/-- The second receipts come from the same fitted charts, with a
separate up-front reserve. They are used on the fields already chosen
by the low assembly, before any primary weight is supplied. -/
theorem assemble_normal_plans_paired (P : Fin cnt → NormalPlan S site T J v d)
    (rooms : ℕ) (K fee : ℝ) (nn : 0 ≤ K)
    (cap : ∀ i, (normalMeanChartPrice site J:ℝ)*(P i).price ≤ K)
    (overlap : ∀ x : M, (Finset.univ.filter fun i => x ∈ (P i).region).card ≤ rooms)
    (reserve : (rooms:ℝ)*K ≤ fee*site.δ^(-1:ℝ))
    (H : ℕ) (fine : Pos) (bill fineFee : ℝ)
    (high : ∀ i, ∃ src : SourcePrices (P i).fitted (H+2) fine,
      (normalMeanChartPrice site (H+2):ℝ)*src.positionPrice (P i).fitted ≤ |bill|)
    (fineReserve : (rooms:ℝ)*|bill| ≤ fineFee*site.δ^(-1:ℝ)) :
    ∃ W : Fin cnt → QuarticMeanField n M, (∀ i, RoomRead (P i) (W i)) ∧
      ∀ A : PhysicalBand n M,
        Nonempty (LocalNormals S site (A.withNormals W) J v fee) ∧
        Nonempty (LocalNormals S site (A.withNormals W) (H+2) fine fineFee) := by
  obtain ⟨W,read,germ,low⟩ := assemble_normal_plans_at_source P rooms K fee nn cap overlap reserve
  choose src cost using high
  refine ⟨W,read,fun A => ⟨low A,⟨{
    owner := fun i => (P i).owner
    rank := fun i => (P i).rank
    chart := fun i => (P i).fitted
    body := fun i => (P i).body
    support := fun i => (read i).1
    kernel := fun i => (P i).place.1
    germ := germ
    source := src
    price := ?_ }⟩⟩⟩
  intro b z _
  exact (occupied_price_add (fun i => (P i).region)
    (fun i => (normalMeanChartPrice site (H+2):ℝ)*(src i).positionPrice (P i).fitted)
    (abs_nonneg bill) cost rooms ((site.chart b).symm z) (overlap _)).trans fineReserve

#print axioms assemble_normal_plans_paired

end PhysicalBand
end CriticalEmbedding.Feedback
