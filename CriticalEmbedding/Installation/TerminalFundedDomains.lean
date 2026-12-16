import CriticalEmbedding.Coefficients.NativeFundedPolarChartCover
import CriticalEmbedding.Coefficients.NativeSquaredMaterialPartition
import CriticalEmbedding.Convergence.PhysicalLowNeighbourhood

/-!
# A single squared partition for all terminal observations

The room centers and physical charts are fixed before a native origin or
scale is chosen. The support in any such chart stays inside the eighth-radius
ball on which the original cutoff equals one. A second partition may refine
the force separately on each of these compact supports.
-/

noncomputable section

open Set Function Filter Manifold IsManifold
open scoped Classical BigOperators ContDiff Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.FiniteInstallationFamily Convergence Convergence.Smoothing

variable {n m : ℕ} {M «ι» A : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [Fintype «ι»]
  {atlas : BufferedScalarAtlas «ι» n M} {U : PrefixChartCollars atlas m} {patches : A → Set M}
  (rooms : FundedPolarChartCover atlas U patches)

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Scale" => {s : ℝ // 0 < s}
local notation:max "roomBase" a:arg =>
  Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a / 8)

omit [Fintype «ι»] in
/-- A finite partition is supported in the actual open funded rooms for every
native rescaling of their charts. -/
theorem native_funded_room_partition_support :
    let patch := fun a : ↥rooms.centers =>
      (atlas.chart (rooms.chart a.val)).source ∩
        (atlas.chart (rooms.chart a.val)) ⁻¹' (roomBase a.val)
    ∃ part : SmoothPartitionOfUnity (↥rooms.centers) IM M (univ : Set M),
      (part.IsSubordinate patch ∧
        ∀ a,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x : M => Real.sqrt (part a x))) ∧
      (∀ x : M, ∑ a, part a x = 1) ∧
      ∀ (c : «ι» → Model) (s₀ : Scale) (a : ↥rooms.centers),
        let i := rooms.chart a.val
        let e := atlas.nativeCharts c s₀ i
        let K := e '' tsupport (part a)
        let V := (fun y : Model => c i + (s₀:ℝ) • y) ⁻¹' (roomBase a.val)
        IsCompact K ∧ K ⊆ V ∧
          ∀ y ∈ e.target, y ∉ K → part a (e.symm y) = 0 := by
  classical
  intro patch
  have opened (a : ↥rooms.centers) : IsOpen (patch a) :=
    (atlas.chart (rooms.chart a.val)).continuousOn.isOpen_inter_preimage
      (atlas.chart (rooms.chart a.val)).open_source Metric.isOpen_ball
  have covered : (univ : Set M) ⊆ ⋃ a : ↥rooms.centers, patch a := by
    intro x _
    obtain ⟨a,ha,inSource,inBall⟩ := rooms.covers x
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,inSource,inBall⟩
  obtain ⟨θ₀,sub₀⟩ := SmoothPartitionOfUnity.exists_isSubordinate IM isClosed_univ patch opened covered
  let part := materialSquarePartition θ₀
  have sub : part.IsSubordinate patch := materialSquarePartition_subordinate θ₀ sub₀
  have rootReg (a : ↥rooms.centers) :
      ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x : M => Real.sqrt (part a x)) := by
    have root : (fun x : M => Real.sqrt (part a x)) = materialSquareAmplitude θ₀ a :=
      funext fun x => Real.sqrt_sq (materialSquareAmplitude_nonneg θ₀ a x)
    rw [root]
    exact materialSquareAmplitude_contMDiff θ₀ a
  refine ⟨part,⟨sub,rootReg⟩,fun x => ?_,?_⟩
  · simpa only [finsum_eq_sum_of_fintype] using part.sum_eq_one (mem_univ x)
  intro c s₀ a i e K V
  have ins : tsupport (part a) ⊆ e.source := fun x hx => (sub a hx).1
  refine ⟨(isClosed_tsupport (part a)).isCompact.image_of_continuousOn (e.continuousOn.mono ins),?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have read : c i + (s₀:ℝ) • e x = atlas.chart i x :=
      (nativeCoordinateHomeomorph (c i) s₀).symm_apply_apply (atlas.chart i x)
    change c i + (s₀:ℝ) • e x ∈ roomBase a.val
    rw [read]
    exact (sub a hx).2
  · intro y hy off
    by_contra nonzero
    exact off ⟨e.symm y,subset_tsupport _ nonzero,e.right_inv hy⟩

#print axioms native_funded_room_partition_support

/-- Choose the actual open observation domain and its compact support from
one funded partition, with the original weighted forcing on that domain. -/
theorem native_funded_room_sampling_domains :
    let patch := fun l : ↥rooms.centers => (atlas.chart (rooms.chart l.val)).source ∩
      (atlas.chart (rooms.chart l.val)) ⁻¹' roomBase l.val
    ∃ part : SmoothPartitionOfUnity (↥rooms.centers) IM M (univ : Set M),
      (part.IsSubordinate patch ∧
        ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x : M => Real.sqrt (part l x))) ∧
      (∀ x : M, ∑ l, part l x=1) ∧
      ∀ (c : «ι» → Model) (scale : Scale) (l : ↥rooms.centers)
        {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] (rawForce : Model → E₁),
    let i := rooms.chart l.val
    let e := atlas.nativeCharts c scale i
    let V := (fun y : Model => c i+(scale:ℝ) • y) ⁻¹' roomBase l.val
    let K := e '' tsupport (part l)
    let force := fun y => part l (e.symm y) • rawForce y
    ContDiffOn ℝ ∞ rawForce V →
    ∃ z∈V, IsOpen V ∧ V⊆atlas.observationSet c scale i ∧ V⊆e.target ∧
      IsCompact K ∧ K⊆V ∧ ContDiffOn ℝ ∞ force V ∧ (∀ y∈V,y∉K → force y=0) := by
  classical
  intro patch
  obtain ⟨part,sub,total,supportAt⟩ := native_funded_room_partition_support (atlas:=atlas) (U:=U) rooms
  refine ⟨part,sub,total,?_⟩
  intro c scale l E₁ instGroup instSpace rawForce i e V K force forceRegular
  let co := nativeCoordinateHomeomorph (c i) scale
  let z := co (atlas.chart i l.val)
  have pos : 0<rooms.radius l.val/8 := by linarith [rooms.positive l.val]
  have hit : c i+(scale:ℝ) • z=atlas.chart i l.val := co.symm_apply_apply _
  have hz : z∈V := by
    change c i+(scale:ℝ) • z∈Metric.ball (atlas.chart i l.val) (rooms.radius l.val/8)
    rw [hit]
    exact Metric.mem_ball_self pos
  have seen : V⊆atlas.observationSet c scale i := by
    intro y hy
    have hc := rooms.supported l.val (c i+(scale:ℝ) • y)
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (show rooms.radius l.val/8≤rooms.radius l.val by linarith [rooms.positive l.val]) hy))
    change y∈tsupport (nativeOuterCutoff (atlas.cutoff i) (c i) scale)
    rw [nativeOuterCutoff_tsupport]
    exact subset_tsupport _ (hc.2.1.trans_ne one_ne_zero)
  have into : V⊆e.target := seen.trans (nativeOuterCutoff_support_in_chart (atlas.supportCutoff i) (c i) scale)
  obtain ⟨hK,body,offPart⟩ := supportAt c scale l
  have reg : ContDiffOn ℝ ∞ (fun y=>part l (e.symm y)) V := by
    intro y hy
    have cy := contMDiffAt_symm_of_mem_maximalAtlas
      (nativeChart_mem_maximalAtlas (atlas.smoothChart i) (c i) scale) (into hy)
    exact (((part l).contMDiff.contMDiffAt.comp y cy).contDiffAt).contDiffWithinAt
  have affine : Continuous (fun y : Model => c i + (scale:ℝ) • y) :=
    co.symm.continuous
  refine ⟨z,hz,Metric.isOpen_ball.preimage affine,
    seen,into,hK,body,reg.smul forceRegular,?_⟩
  intro y hy off
  have zero := offPart y (into hy) off
  exact (congrArg (fun r : ℝ => r • rawForce y) zero).trans (zero_smul _ _)

#print axioms native_funded_room_sampling_domains

omit [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,Model) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,Model) M] [Fintype «ι»]

/-- Splitting the complete old forcing preserves its value, including every
component, and sends each active summand to its own funded room. -/
theorem native_funded_room_split_forcing
    {E₁ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    (part : SmoothPartitionOfUnity (↥rooms.centers) IM M (univ : Set M))
    (sub : part.IsSubordinate (fun a =>
      (atlas.chart (rooms.chart a.val)).source ∩
        (atlas.chart (rooms.chart a.val)) ⁻¹' (roomBase a.val)))
    (c : «ι» → Model) (s₀ : Scale) (i : «ι») (mask : M → ℝ) (w : Model → E₁) :
    let old := atlas.nativeCharts c s₀ i
    let F := fun y : Model => -(mask (old.symm y) • w y)
    (fun y : Model => ∑ a : ↥rooms.centers, part a (old.symm y) • F y) = F ∧
      ∀ (a : ↥rooms.centers) (y : Model), part a (old.symm y) • F y ≠ 0 →
        let p := old.symm y
        let e := atlas.nativeCharts c s₀ (rooms.chart a.val)
        e p ∈ e '' tsupport (part a) ∧ e.symm (e p) = p := by
  classical
  intro old F
  constructor
  · funext y
    have total : (∑ a : ↥rooms.centers, part a (old.symm y)) = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using part.sum_eq_one (mem_univ (old.symm y))
    change (∑ a : ↥rooms.centers, part a (old.symm y) • F y) = F y
    rw [← Finset.sum_smul, total, one_smul]
  · intro a y active p e
    have hn : part a p ≠ 0 := fun h => active (by
      change part a p • F y = 0
      rw [h,zero_smul])
    have hit : p ∈ tsupport (part a) := subset_tsupport _ hn
    exact ⟨⟨p,hit,rfl⟩,e.left_inv (sub a hit).1⟩

#print axioms native_funded_room_split_forcing

/-- Refinement only needs the sum identity on the chart image of the
original compact support, even for an arbitrary real module. -/
theorem native_funded_room_refined_forcing
    {E₁ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    (part : SmoothPartitionOfUnity (↥rooms.centers) IM M (univ : Set M))
    (sub : part.IsSubordinate (fun a =>
      (atlas.chart (rooms.chart a.val)).source ∩
        (atlas.chart (rooms.chart a.val)) ⁻¹' (roomBase a.val)))
    (c : «ι» → Model) (s₀ : Scale) (i : «ι») (mask : M → ℝ) (w : Model → E₁)
    {J₁ : ↥rooms.centers → Type*} [∀ a,Fintype (J₁ a)]
    (θ : ∀ a,J₁ a → Model → ℝ)
    (localOne : ∀ a,∀ z∈(atlas.nativeCharts c s₀ (rooms.chart a.val)) '' tsupport (part a),
      (∑ t,θ a t z)=1) :
    let old := atlas.nativeCharts c s₀ i
    let F₁ := fun y : Model => -(mask (old.symm y) • w y)
    (fun y : Model => ∑ a : ↥rooms.centers, ∑ t : J₁ a,
      θ a t (atlas.nativeCharts c s₀ (rooms.chart a.val) (old.symm y)) •
        (part a (old.symm y) • F₁ y)) = F₁ := by
  classical
  intro old F₁
  have first := (native_funded_room_split_forcing rooms part sub c s₀ i mask w).1
  funext y
  refine Eq.trans (Finset.sum_congr rfl ?_) (congrFun first y)
  intro a _
  by_cases h : part a (old.symm y)=0
  · dsimp only [old] at h ⊢
    simp only [h, zero_smul, smul_zero, Finset.sum_const_zero]
  · have zIn : atlas.nativeCharts c s₀ (rooms.chart a.val) (old.symm y) ∈
        (atlas.nativeCharts c s₀ (rooms.chart a.val)) '' tsupport (part a) :=
      ⟨old.symm y,subset_tsupport _ h,rfl⟩
    rw [←Finset.sum_smul,localOne a _ zIn,one_smul]

#print axioms native_funded_room_refined_forcing

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
