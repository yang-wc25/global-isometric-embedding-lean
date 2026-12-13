import CriticalEmbedding.Feedback.FundedCommonMetric

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09 Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical InnerProductSpace

section FundedMetricRestriction
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedRestrictFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedRestrictFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

variable {idx Room M : Type*} {S : Type} {n q : ℕ}
  [Fintype idx] [DecidableEq idx] [Fintype Room]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M
local notation "V" => CriticalEmbedding.E q
local notation "Form" => ChartForm X
local notation "RoomTensor" => SymmetricTensorSection (I:=IM) (M:=M)

open GlobalEmbedding.Continuation
local notation "MetricG" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

/-- Restrict the domain without changing any field, coordinate or
function of the given room. -/
def fundedInsideRoom (site : Site) (a : idx)
    (C : NormalMeanChart S q site.reference (site.chart a) site.σ)
    (inside : C.support ⊆ interior (site.obs a)) :
    NormalMeanChart S q site.reference (site.chart a) site.σ where
  domain := C.domain ∩ interior (site.obs a)
  openDomain := C.openDomain.inter isOpen_interior
  inside := fun _ hy ↦ C.inside hy.1
  support := C.support
  compact := C.compact
  buffered := fun _ hy ↦ ⟨C.buffered hy,inside hy⟩
  stress := C.stress
  metric := C.metric
  row := C.row
  frame := C.frame
  forcing := C.forcing
  metricSmooth := C.metricSmooth.mono inter_subset_left
  rowSmooth := C.rowSmooth.mono inter_subset_left
  frameSmooth := C.frameSmooth.mono inter_subset_left
  forcingSmooth := C.forcingSmooth.mono inter_subset_left
  positive := fun y hy ↦ C.positive y hy.1
  onto := fun y hy ↦ C.onto y hy.1
  vanishes := fun y hy ↦ C.vanishes y hy.1
  normal := fun y hy ↦ C.normal y hy.1
  shape := fun y hy ↦ C.shape y hy.1

theorem fundedInsideRoom_spec (site : Site) (a : idx)
    (C : NormalMeanChart S q site.reference (site.chart a) site.σ)
    (inside : C.support ⊆ interior (site.obs a)) :
    let D := fundedInsideRoom site a C inside
    D.domain ⊆ C.domain ∧ D.domain ⊆ site.obs a ∧ D.support = C.support ∧
    D.stress = C.stress ∧ D.row = C.row ∧ D.frame = C.frame ∧
    D.metric = C.metric ∧ D.forcing = C.forcing := by
  intro D
  exact ⟨fun _ h ↦ h.1,fun _ h ↦ interior_subset h.2,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The very same preassigned multiplier works on the entire reduced
domain, without the unit slack needed when only closed support is known. -/
theorem fundedInsideRoom_metric_price (ag : BufferedScalarAtlas idx n M)
    (g : MetricG) (j : S ≃ₗ[ℝ] SymmetricSquare X) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (site : Site), site.atlas = ag →
      ∀ (a : idx) (C : NormalMeanChart S q site.reference (site.chart a) site.σ),
      C.stress = j → ∀ inside : C.support ⊆ interior (site.obs a),
      ∀ B : ℝ, (∀ y ∈ C.domain, ‖metricRowRightInverse (C.metric y) (C.row y)‖ ≤ B) →
      let D := fundedMetricChart site g a (fundedInsideRoom site a C inside)
      D.domain ⊆ C.domain ∧ D.domain ⊆ site.obs a ∧ D.support = C.support ∧
      D.stress = C.stress ∧ D.row = C.row ∧ D.frame = C.frame ∧
      ∀ y ∈ D.domain, ‖metricRowRightInverse (D.metric y) (D.row y)‖ ≤ K*B := by
  obtain ⟨K,nn,price⟩ := fundedMetricChart_inverse_price (q:=q) ag g j
  refine ⟨K,nn,?_⟩
  intro site same a C stress inside B cap D
  have valid := fundedInsideRoom_spec site a C inside
  refine ⟨valid.1,valid.2.1,rfl,rfl,rfl,rfl,?_⟩
  intro y hy
  exact (price site same a C stress y (valid.1 hy) (valid.2.1 hy)).trans
    (mul_le_mul_of_nonneg_left (cap y (valid.1 hy)) nn)

variable (site : Site) (g : MetricG)

/-- A single observer on the entire space of chart forms. The reader
symmetrizes the supplied form before taking the row coefficient. -/
def fundedMetricOne (a : idx)
    (C : NormalMeanChart S q site.reference (site.chart a) site.σ)
    (z : X) : Form →L[ℝ] Y :=
  let L := fundedMetricChart site g a C
  let R := metricRowRightInverse (L.metric z) (L.row z)
  let J := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  (L.frame z).comp (J.comp ((-1/2:ℝ) •
    (((ContinuousLinearMap.compL ℝ V S ℝ).flip R).comp (integerFeedbackStressRead C.stress))))

theorem fundedMetricOne_apply (a : idx)
    (C : NormalMeanChart S q site.reference (site.chart a) site.σ) (z : X) (f : Form) :
    fundedMetricOne site g a C z f =
      C.frame z (fundedSolveCoordinates (fundedMetricChart site g a C) z
        (integerFeedbackStressRead C.stress f)) := rfl

variable (chart : Room → idx)
  (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
  (N : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ)
local notation "owner" => (fun l ↦ site.chart (chart l))
local notation "selected" => (fun l ↦ fundedMetricChart site g (chart l) (N l))

/-- One operator identity holds on the entire observer domain. Both
antisymmetric and symmetric test forms are allowed. -/
theorem fundedReturnOperator_metric_one
    (dim : q+n = criticalDim n)
    (imm : ∀ x : M, Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x))
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (a : idx) (C : NormalMeanChart S q site.reference (site.chart a) site.σ)
    {z : X} (hz : z ∈ C.domain) :
    fundedReturnOperator site chart part selected a z = fundedMetricOne site g a C z := by
  let ob := site.chart a
  let x := ob.symm z
  have maximal (i : idx) : site.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun w : Y ↦ (site.scale:ℝ)⁻¹ • w) from
      contDiff_id.const_smul ((site.scale:ℝ)⁻¹)).contMDiff.comp site.smooth
  have one : ∑ l, part l x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using part.sum_eq_one (Set.mem_univ x)
  apply ContinuousLinearMap.ext
  intro f
  let ξ := integerFeedbackStressRead C.stress f
  let L := NormalMeanChart.fundedDivided site a (fundedMetricChart site g a C)
  let w := L.frame z (fundedSolveCoordinates L z ξ)
  have total : ∑ l, part l x • w = w := by rw [← Finset.sum_smul,one,one_smul]
  rw [fundedReturnOperator,ContinuousLinearMap.sum_apply]
  refine Eq.trans ?_ total
  refine Finset.sum_congr rfl ?_
  intro l _
  let e := owner l
  let p := e x
  let D := fderiv ℝ ((ob : M → X) ∘ (e.symm : X → M)) p
  let pull : Form →L[ℝ] Form :=
    ((ContinuousLinearMap.compL ℝ X (StrongDual ℝ X) (StrongDual ℝ X))
      ((ContinuousLinearMap.compL ℝ X X ℝ).flip D)).comp
        ((ContinuousLinearMap.compL ℝ X X (StrongDual ℝ X)).flip D)
  let A := NormalMeanChart.fundedDivided site (chart l) (selected l)
  let ψ := integerFeedbackStressRead (N l).stress (pull f)
  let R := metricRowRightInverse (A.metric p) (A.row p)
  let J := (InnerProductSpace.toDual ℝ V).symm
  change A.frame p (J ((-1/2:ℝ) • (part l x • ψ).comp R)) = part l x • w
  have mask : (part l x • ψ).comp R = part l x • ψ.comp R := rfl
  rw [mask,smul_comm (-1/2:ℝ) (part l x),map_smul,map_smul]
  by_cases off : part l x = 0
  · rw [off,zero_smul,zero_smul]
  apply congrArg (fun t : Y ↦ part l x • t)
  have live : x ∈ tsupport (part l) := subset_tsupport _ off
  have hp : p ∈ (N l).domain := (N l).buffered (by
    rw [mapped l]
    exact ⟨x,live,rfl⟩)
  have back : e.symm p = x := e.left_inv (src l live)
  have src' : e.symm p ∈ ob.source := by rw [back]; exact ob.map_target (C.inside hz)
  have atObs : ob (e.symm p) = z := by rw [back]; exact ob.right_inv (C.inside hz)
  have hc : ob (e.symm p) ∈ C.domain := by rw [atObs]; exact hz
  have inj := funded_divided_chart_injective site imm (chart l) p ((N l).inside hp)
  have moved : ξ.comp (fundedStressPush C (N l) D) = ψ := by
    apply (N l).nativeSlotMap_injective
    funext k
    let u := nativeSlotBasis n k.1
    let v := nativeSlotBasis n k.2
    change integerFeedbackStressRead C.stress f
      (fundedStressPush C (N l) D ((N l).stress.symm (symmetricSquareProduct X u v))) =
      integerFeedbackStressRead (N l).stress (pull f)
        ((N l).stress.symm (symmetricSquareProduct X u v))
    rw [fundedStressPush_product,integerFeedbackStressRead_product,integerFeedbackStressRead_product]
    <;> rfl
  have answer : A.frame p (fundedSolveCoordinates A p ψ) =
      L.frame (ob (e.symm p)) (fundedSolveCoordinates L (ob (e.symm p)) ξ) :=
    funded_common_metric_covector L A (maximal a) (maximal (chart l))
      (smooth.of_le (by simp)) dim hp inj src' hc
      (fundedMetricChart_isometry site g a (chart l) C (N l) p ((N l).inside hp) src') ξ ψ moved
  rw [atObs] at answer
  exact answer

theorem fundedReturnOperator_metric_jets
    (dim : q+n = criticalDim n)
    (imm : ∀ x : M, Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x))
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (a : idx) (C : NormalMeanChart S q site.reference (site.chart a) site.σ)
    {z : X} (hz : z ∈ C.domain) :
    let A := fundedReturnOperator site chart part selected a
    let B := fundedMetricOne site g a C
    A =ᶠ[𝓝 z] B ∧ ∀ k, iteratedFDeriv ℝ k A z = iteratedFDeriv ℝ k B z := by
  intro A B
  have same : A =ᶠ[𝓝 z] B := by
    filter_upwards [C.openDomain.mem_nhds hz] with y hy
    exact fundedReturnOperator_metric_one site g chart part N dim imm src mapped a C hy
  exact ⟨same,fun k ↦ (same.iteratedFDeriv ℝ k).eq_of_nhds⟩

#print axioms fundedInsideRoom_spec
#print axioms fundedInsideRoom_metric_price
#print axioms fundedReturnOperator_metric_one
#print axioms fundedReturnOperator_metric_jets
end FundedMetricRestriction
end CriticalEmbedding.Convergence
end

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09 Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical InnerProductSpace

section FundedMetricPull
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedMetricPullFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedMetricPullFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

variable {idx Room M : Type*} {S : Type} {n q : ℕ}
  [Fintype idx] [DecidableEq idx] [Fintype Room]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M
local notation "V" => CriticalEmbedding.E q
local notation "Form" => ChartForm X
local notation "RoomTensor" => SymmetricTensorSection (I:=IM) (M:=M)

open GlobalEmbedding.Continuation
local notation "MetricG" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

/-- The two slots are pulled back by the inverse transition at the
owner point. There is no partition weight. -/
def fundedMetricPullSlots (D : X →L[ℝ] X) : Form →L[ℝ] Form :=
  ((ContinuousLinearMap.compL ℝ X (StrongDual ℝ X) (StrongDual ℝ X))
    ((ContinuousLinearMap.compL ℝ X X ℝ).flip D)).comp
      ((ContinuousLinearMap.compL ℝ X X (StrongDual ℝ X)).flip D)

theorem fundedMetricPullSlots_apply (D : X →L[ℝ] X) (f : Form) (u v : X) :
    fundedMetricPullSlots D f u v = f (D u) (D v) := rfl

variable (site : Site) (g : MetricG)

/-- Evaluate a single real room over a different observation chart,
including the full varying transition before taking derivatives. -/
def fundedMetricOwnerPull (a i : idx)
    (N : NormalMeanChart S q site.reference (site.chart i) site.σ)
    (z : X) : Form →L[ℝ] Y :=
  let p := site.chart i ((site.chart a).symm z)
  let D := fderiv ℝ ((site.chart a : M → X) ∘ ((site.chart i).symm : X → M)) p
  (fundedMetricOne site g i N p).comp (fundedMetricPullSlots D)

theorem fundedMetricOwnerPull_transition
    (dim : q+n = criticalDim n)
    (imm : ∀ x : M, Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x))
    (a i : idx)
    (C : NormalMeanChart S q site.reference (site.chart a) site.σ)
    (N : NormalMeanChart S q site.reference (site.chart i) site.σ)
    {z : X} (hz : z ∈ C.domain)
    (hit : (site.chart a).symm z ∈ (site.chart i).source)
    (hp : site.chart i ((site.chart a).symm z) ∈ N.domain) :
    fundedMetricOne site g a C z = fundedMetricOwnerPull site g a i N z := by
  let ob := site.chart a
  let e := site.chart i
  let x := ob.symm z
  let p := e x
  let D := fderiv ℝ ((ob : M → X) ∘ (e.symm : X → M)) p
  let L := NormalMeanChart.fundedDivided site a (fundedMetricChart site g a C)
  let A := NormalMeanChart.fundedDivided site i (fundedMetricChart site g i N)
  have maximal (j : idx) : site.chart j ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart j) (site.center j) site.scale
  have smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun w : Y ↦ (site.scale:ℝ)⁻¹ • w) from
      contDiff_id.const_smul ((site.scale:ℝ)⁻¹)).contMDiff.comp site.smooth
  have back : e.symm p = x := e.left_inv hit
  have src : e.symm p ∈ ob.source := by rw [back]; exact ob.map_target (C.inside hz)
  have atObs : ob (e.symm p) = z := by rw [back]; exact ob.right_inv (C.inside hz)
  have hc : ob (e.symm p) ∈ C.domain := by rw [atObs]; exact hz
  have inj := funded_divided_chart_injective site imm i p (N.inside hp)
  apply ContinuousLinearMap.ext
  intro f
  let ξ := integerFeedbackStressRead C.stress f
  let ψ := integerFeedbackStressRead N.stress (fundedMetricPullSlots D f)
  have moved : ξ.comp (fundedStressPush C N D) = ψ := by
    apply N.nativeSlotMap_injective
    funext k
    let u := nativeSlotBasis n k.1
    let v := nativeSlotBasis n k.2
    change integerFeedbackStressRead C.stress f
      (fundedStressPush C N D (N.stress.symm (symmetricSquareProduct X u v))) =
      integerFeedbackStressRead N.stress (fundedMetricPullSlots D f)
        (N.stress.symm (symmetricSquareProduct X u v))
    rw [fundedStressPush_product,integerFeedbackStressRead_product,
      integerFeedbackStressRead_product] <;> rfl
  have answer : A.frame p (fundedSolveCoordinates A p ψ) =
      L.frame (ob (e.symm p)) (fundedSolveCoordinates L (ob (e.symm p)) ξ) :=
    funded_common_metric_covector L A (maximal a) (maximal i)
      (smooth.of_le (by simp)) dim hp inj src hc
      (fundedMetricChart_isometry site g a i C N p (N.inside hp) src) ξ ψ moved
  rw [atObs] at answer
  exact answer.symm

variable (chart : Room → idx)
  (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
  (N : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ)
local notation "owner" => (fun l ↦ site.chart (chart l))
local notation "selected" => (fun l ↦ fundedMetricChart site g (chart l) (N l))

/-- Any support room gives the entire operator germ, even at a zero
of its mask. The temporary frame in the observation chart is
constructed from that very room. No observation owner is required. -/
theorem fundedReturnOperator_owner_pull
    (dim : q+n = criticalDim n)
    (imm : ∀ x : M, Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x))
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (a : idx) (z : X) (hz : z ∈ (site.chart a).target)
    (l : Room) (live : (site.chart a).symm z ∈ tsupport (part l)) :
    let A := fundedReturnOperator site chart part selected a
    let B := fundedMetricOwnerPull site g a (chart l) (N l)
    A =ᶠ[𝓝 z] B ∧ ∀ k, iteratedFDeriv ℝ k A z = iteratedFDeriv ℝ k B z := by
  intro A B
  let d := site.chart a
  let e := owner l
  let R := (e : M → X) ∘ (d.symm : X → M)
  let U := d.target ∩ (d.symm : X → M) ⁻¹' e.source
  have atU : z ∈ U := ⟨hz,src l live⟩
  have atRoom : R z ∈ (N l).domain := (N l).buffered (by
    rw [mapped l]
    exact ⟨d.symm z,live,rfl⟩)
  have maximal (j : idx) : site.chart j ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart j) (site.center j) site.scale
  have op : IsOpen U := d.isOpen_inter_preimage_symm e.open_source
  have transition : ContDiffOn ℝ ∞ R U :=
    maximalTransition_contDiffOn (maximal (chart l)) (maximal a)
  have nearRoom : R ⁻¹' (N l).domain ∈ 𝓝 z :=
    (transition.continuousOn.continuousAt (op.mem_nhds atU)).preimage_mem_nhds
      ((N l).openDomain.mem_nhds atRoom)
  obtain ⟨C,hC⟩ := (N l).funded_observer_frame (maximal (chart l)) (maximal a)
    (site.smooth.of_le (by simp)) hz (src l live) atRoom
  have same : A =ᶠ[𝓝 z] B := by
    filter_upwards [op.mem_nhds atU,nearRoom,C.openDomain.mem_nhds hC] with y hy hR hCy
    exact (fundedReturnOperator_metric_one site g chart part N dim imm src mapped a C hCy).trans
      (fundedMetricOwnerPull_transition site g dim imm a (chart l) C (N l) hCy hy.2 hR)
  exact ⟨same,fun k ↦ (same.iteratedFDeriv ℝ k).eq_of_nhds⟩

/-- The physical observation has a positive room. Every room in the
support gives the same jets, independent of that positive choice. -/
theorem fundedReturnOperator_observed_pull
    (dim : q+n = criticalDim n)
    (imm : ∀ x : M, Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x))
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (a : idx) (z : X) (hz : z ∈ site.obs a) :
    let x := (site.chart a).symm z
    let A := fundedReturnOperator site chart part selected a
    (∃ l, 0 < part l x) ∧ ∀ l, x ∈ tsupport (part l) →
      let B := fundedMetricOwnerPull site g a (chart l) (N l)
      A =ᶠ[𝓝 z] B ∧ ∀ k, iteratedFDeriv ℝ k A z = iteratedFDeriv ℝ k B z := by
  intro x A
  have inside : z ∈ (site.chart a).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
  refine ⟨?_,fun l live ↦ fundedReturnOperator_owner_pull site g chart part N dim imm src
    mapped a z inside l live⟩
  have one : ∑ l, part l x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using part.sum_eq_one (Set.mem_univ x)
  by_contra! off
  have zero : ∑ l, part l x = 0 := Finset.sum_eq_zero fun l _ ↦
    le_antisymm (off l) (part.nonneg l x)
  exact one_ne_zero (one.symm.trans zero)

#print axioms fundedMetricOwnerPull_transition
#print axioms fundedReturnOperator_owner_pull
#print axioms fundedReturnOperator_observed_pull
end FundedMetricPull
end CriticalEmbedding.Convergence
end

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09 Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical InnerProductSpace

section FundedMetricKernelPull
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedMetricKernelFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedMetricKernelFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

variable {idx Room M : Type*} {S : Type} {n q : ℕ}
  [Fintype idx] [DecidableEq idx] [Fintype Room]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M
local notation "V" => CriticalEmbedding.E q
local notation "Form" => ChartForm X
local notation "RoomTensor" => SymmetricTensorSection (I:=IM) (M:=M)

open GlobalEmbedding.Continuation
local notation "MetricG" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

variable (site : Site) (g : MetricG)

/-- The unweighted residual in the actual material coordinates. -/
def fundedMetricKernelOne (i : idx)
    (N : NormalMeanChart S q site.reference (site.chart i) site.σ)
    (T : RoomTensor) (u v z : X) : ℝ :=
  let L := fundedMetricChart site g i N
  let t := N.stress.symm (symmetricSquareProduct X u v)
  N.readGlobalMeanTensor T z (L.kernelPart z t)

/-- Both vector slots and the point move to the same receiving room.
All derivatives of the Jacobian remain inside this expression. -/
def fundedMetricKernelPull (a i : idx)
    (N : NormalMeanChart S q site.reference (site.chart i) site.σ)
    (T : RoomTensor) (u v z : X) : ℝ :=
  let R := (site.chart i : M → X) ∘ ((site.chart a).symm : X → M)
  let J := fderiv ℝ R z
  fundedMetricKernelOne site g i N T (J u) (J v) (R z)

/-- At an overlap, transport of the whole residual is exact. Neither
individual covector is assumed to annihilate its own row kernel. -/
theorem fundedMetricKernelPull_transition
    (dim : q+n = criticalDim n)
    (imm : ∀ x : M, Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x))
    (a i : idx)
    (C : NormalMeanChart S q site.reference (site.chart a) site.σ)
    (N : NormalMeanChart S q site.reference (site.chart i) site.σ)
    {z : X} (hz : z ∈ C.domain)
    (hit : (site.chart a).symm z ∈ (site.chart i).source)
    (hp : site.chart i ((site.chart a).symm z) ∈ N.domain)
    (T : RoomTensor) (u v : X) :
    fundedMetricKernelOne site g a C T u v z = fundedMetricKernelPull site g a i N T u v z := by
  let d := site.chart a
  let e := site.chart i
  let R := (e : M → X) ∘ (d.symm : X → M)
  let p := R z
  let J := fderiv ℝ R z
  let U := fundedStressPush N C J
  let L := fundedMetricChart site g a C
  let B := fundedMetricChart site g i N
  have maximal (j : idx) : site.chart j ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart j) (site.center j) site.scale
  have smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun w : Y ↦ (site.scale:ℝ)⁻¹ • w) from
      contDiff_id.const_smul ((site.scale:ℝ)⁻¹)).contMDiff.comp site.smooth
  have commute (w : S) : U (L.kernelPart z w) = B.kernelPart p (U w) :=
    funded_common_metric_projector (NormalMeanChart.fundedDivided site i B)
      (NormalMeanChart.fundedDivided site a L) (maximal i) (maximal a)
      (smooth.of_le (by simp)) dim hz (funded_divided_chart_injective site imm a z (C.inside hz))
      hit hp (fundedMetricChart_isometry site g i a N C z (C.inside hz) hit) w
  have moved : (N.readGlobalMeanTensor T p).comp U = C.readGlobalMeanTensor T z := by
    apply C.nativeSlotMap_injective
    funext k
    let s := nativeSlotBasis n k.1
    let t := nativeSlotBasis n k.2
    change N.readGlobalMeanTensor T p (fundedStressPush N C J
      (C.stress.symm (symmetricSquareProduct X s t))) =
      C.readGlobalMeanTensor T z (C.stress.symm (symmetricSquareProduct X s t))
    rw [fundedStressPush_product,N.readGlobalMeanTensor_slot,C.readGlobalMeanTensor_slot]
    exact (quarticPacketComponent_chart_transition e d (maximal i) (maximal a) T.val
      z s t (C.inside hz) hit).symm
  let w := C.stress.symm (symmetricSquareProduct X u v)
  have cov : C.readGlobalMeanTensor T z (L.kernelPart z w) =
      N.readGlobalMeanTensor T p (U (L.kernelPart z w)) :=
    (DFunLike.congr_fun moved (L.kernelPart z w)).symm
  have slot : U w = N.stress.symm (symmetricSquareProduct X (J u) (J v)) :=
    fundedStressPush_product N C J u v
  rw [commute,slot] at cov
  exact cov

variable (chart : Room → idx)
  (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
  (N : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ)
local notation "owner" => (fun l ↦ site.chart (chart l))
local notation "selected" => (fun l ↦ fundedMetricChart site g (chart l) (N l))

theorem fundedRoomResidual_metric_one
    (dim : q+n = criticalDim n)
    (imm : ∀ x : M, Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x))
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (a : idx) (C : NormalMeanChart S q site.reference (site.chart a) site.σ)
    {z : X} (hz : z ∈ C.domain) (T : RoomTensor) (u v : X) :
    fundedRoomResidual site part owner selected T a u v z =
      fundedMetricKernelOne site g a C T u v z := by
  let x := (site.chart a).symm z
  let r := fundedMetricKernelOne site g a C T u v z
  have one : ∑ l, part l x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using part.sum_eq_one (Set.mem_univ x)
  have total : ∑ l, part l x * r = r := by rw [← Finset.sum_mul,one,one_mul]
  change ∑ l, part l x * fundedMetricKernelPull site g a (chart l) (N l) T u v z = r
  refine Eq.trans (Finset.sum_congr rfl ?_) total
  intro l _
  by_cases off : part l x = 0
  · rw [off,zero_mul,zero_mul]
  have live : x ∈ tsupport (part l) := subset_tsupport _ off
  have hp : owner l x ∈ (N l).domain := (N l).buffered (by
    rw [mapped l]
    exact ⟨x,live,rfl⟩)
  exact congrArg (fun t : ℝ ↦ part l x * t)
    (fundedMetricKernelPull_transition site g dim imm a (chart l) C (N l) hz
      (src l live) hp T u v).symm

/-- At any support point a single open neighborhood gives the equality
for all tensors and vector slots at once. No control of derivatives of
weights is used, even if the chosen weight vanishes at the center. -/
theorem fundedRoomResidual_owner_pull_germ
    (dim : q+n = criticalDim n)
    (imm : ∀ x : M, Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x))
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (a : idx) (z : X) (hz : z ∈ (site.chart a).target)
    (l : Room) (live : (site.chart a).symm z ∈ tsupport (part l)) :
    ∀ᶠ y in 𝓝 z, ∀ (T : RoomTensor) (u v : X),
      fundedRoomResidual site part owner selected T a u v y =
        fundedMetricKernelPull site g a (chart l) (N l) T u v y := by
  let d := site.chart a
  let e := owner l
  let R := (e : M → X) ∘ (d.symm : X → M)
  let U := d.target ∩ (d.symm : X → M) ⁻¹' e.source
  have atU : z ∈ U := ⟨hz,src l live⟩
  have atRoom : R z ∈ (N l).domain := (N l).buffered (by
    rw [mapped l]
    exact ⟨d.symm z,live,rfl⟩)
  have maximal (j : idx) : site.chart j ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart j) (site.center j) site.scale
  have op : IsOpen U := d.isOpen_inter_preimage_symm e.open_source
  have transition : ContDiffOn ℝ ∞ R U :=
    maximalTransition_contDiffOn (maximal (chart l)) (maximal a)
  have nearRoom : R ⁻¹' (N l).domain ∈ 𝓝 z :=
    (transition.continuousOn.continuousAt (op.mem_nhds atU)).preimage_mem_nhds
      ((N l).openDomain.mem_nhds atRoom)
  obtain ⟨C,hC⟩ := (N l).funded_observer_frame (maximal (chart l)) (maximal a)
    (site.smooth.of_le (by simp)) hz (src l live) atRoom
  filter_upwards [op.mem_nhds atU,nearRoom,C.openDomain.mem_nhds hC] with y hy hR hCy
  intro T u v
  exact (fundedRoomResidual_metric_one site g chart part N dim imm src mapped a C hCy T u v).trans
    (fundedMetricKernelPull_transition site g dim imm a (chart l) C (N l) hCy hy.2 hR T u v)

/-- Use T = site.demand and T = fundedNegativeGram P with exactly the
same l, z, scale and derivative order. -/
theorem fundedRoomResidual_owner_pull
    (dim : q+n = criticalDim n)
    (imm : ∀ x : M, Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x))
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (a : idx) (z : X) (hz : z ∈ site.obs a)
    (l : Room) (live : (site.chart a).symm z ∈ tsupport (part l))
    (T : RoomTensor) (u v : X) :
    let K := fundedRoomResidual site part owner selected T a u v
    let R := fundedMetricKernelPull site g a (chart l) (N l) T u v
    K =ᶠ[𝓝 z] R ∧ ∀ k, iteratedFDeriv ℝ k K z = iteratedFDeriv ℝ k R z := by
  intro K R
  have inside : z ∈ (site.chart a).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
  have same : K =ᶠ[𝓝 z] R :=
    (fundedRoomResidual_owner_pull_germ site g chart part N dim imm src mapped a z
      inside l live).mono (fun _ eq ↦ eq T u v)
  exact ⟨same,fun k ↦ (same.iteratedFDeriv ℝ k).eq_of_nhds⟩

#print axioms fundedMetricKernelPull_transition
#print axioms fundedRoomResidual_metric_one
#print axioms fundedRoomResidual_owner_pull_germ
#print axioms fundedRoomResidual_owner_pull
end FundedMetricKernelPull
end CriticalEmbedding.Convergence
end
