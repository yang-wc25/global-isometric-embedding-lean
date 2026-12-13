import CriticalEmbedding.Convergence.PhysicalForcingSourceJets
import CriticalEmbedding.Feedback.FundedMetricPull

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter CriticalEmbedding.Phase1
open scoped Topology ContDiff InnerProductSpace
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 200000

section FundedProjectionMetric
variable {S W X : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem funded_metric_pair_upper {A : S →L[ℝ] StrongDual ℝ S}
    {M : ℝ} (up : ‖A‖ ≤ M) (v w : S) :
    A v w ≤ M * ‖v‖ * ‖w‖ := by
  calc
    _ ≤ ‖A v w‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖A‖ * ‖v‖ * ‖w‖ := A.le_opNorm₂ v w
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right up (norm_nonneg _))
      (norm_nonneg _)

/-- One-sided metric orthogonality bounds both pieces of the splitting.
No estimate on the row or on its right inverse is needed. -/
theorem funded_metric_projection_values
    (A : S ≃L[ℝ] StrongDual ℝ S) (R : S →L[ℝ] W) (onto : Surjective R)
    {M c : ℝ} (hc : 0 < c) (low : ∀ v : S, c * ‖v‖^2 ≤ A v v)
    (up : ‖A.toContinuousLinearMap‖ ≤ M) (x : S) :
    let y := metricKernelProjection A R x
    ‖y‖ ≤ M/c * ‖x‖ ∧ ‖x-y‖ ≤ M/c * ‖x‖ := by
  intro y
  have hm := (norm_nonneg _).trans up
  have pos (v : S) (hv : v ≠ 0) : 0 < A v v :=
    (mul_pos hc (pow_pos (norm_pos_iff.mpr hv) 2)).trans_le (low v)
  have orth : A (x-y) y = 0 :=
    metricKernelProjection_orthogonal A R x y (metricKernelProjection_mem A pos R onto x)
  have pay (w : S) (h : A w w ≤ M*‖x‖*‖w‖) : ‖w‖ ≤ M/c*‖x‖ := by
    by_cases zero : w = 0
    · rw [zero,norm_zero]
      positivity
    apply le_of_mul_le_mul_left _ (mul_pos hc (norm_pos_iff.mpr zero))
    calc
      c * ‖w‖ * ‖w‖ = c * ‖w‖^2 := by ring
      _ ≤ _ := (low w).trans h
      _ = c * ‖w‖ * (M / c * ‖x‖) := by field_simp <;> ring
  constructor
  · apply pay
    have same : A x y = A y y := by
      rwa [map_sub,ContinuousLinearMap.sub_apply,sub_eq_zero] at orth
    exact same.symm.le.trans (funded_metric_pair_upper up x y)
  · apply pay
    calc
      A (x-y) (x-y) = A (x-y) x := by rw [map_sub (A (x-y)) x y,orth,sub_zero]
      _ ≤ M * ‖x-y‖ * ‖x‖ := funded_metric_pair_upper up (x-y) x
      _ = _ := by ring

/-- Differentiate QP = P and the weighted orthogonality of x-Px to
Qw for a fixed vector w. Take w = DP[h]x only after differentiation.
The three terms contain just DQ, DA and undifferentiated evaluations. -/
theorem funded_metric_projection_energy
    (A : X → S →L[ℝ] StrongDual ℝ S) (P Q : X → S →L[ℝ] S)
    {z : X} (da : DifferentiableAt ℝ A z)
    (dp : DifferentiableAt ℝ P z) (dq : DifferentiableAt ℝ Q z)
    (fixes : (fun y ↦ (Q y).comp (P y)) =ᶠ[𝓝 z] P)
    (orth : ∀ᶠ y in 𝓝 z, ∀ x w : S, A y (x-P y x) (Q y w) = 0)
    (h : X) (x : S) :
    let w := fderiv ℝ P z h x
    let r := x-P z x
    A z w w = A z r (fderiv ℝ Q z h w) +
      fderiv ℝ A z h r (Q z w) + A z w (fderiv ℝ Q z h (P z x)) := by
  intro w r
  have split : w = Q z w + fderiv ℝ Q z h (P z x) := by
    have equation := fderiv_clm_comp dq dp
    rw [fixes.fderiv_eq] at equation
    exact congrArg (fun L : X →L[ℝ] S →L[ℝ] S ↦ L h x) equation
  have px : HasFDerivAt (fun y ↦ P y x) ((fderiv ℝ P z).flip x) z :=
    (ContinuousLinearMap.apply ℝ S x).hasFDerivAt.comp z dp.hasFDerivAt
  have dr : HasFDerivAt (fun y ↦ x-P y x) (-((fderiv ℝ P z).flip x)) z := by
    simpa only [zero_sub] using ((hasFDerivAt_const (𝕜:=ℝ) x z).sub px)
  have qw : HasFDerivAt (fun y ↦ Q y w) ((fderiv ℝ Q z).flip w) z :=
    (ContinuousLinearMap.apply ℝ S w).hasFDerivAt.comp z dq.hasFDerivAt
  have vanish : (fun y ↦ A y (x-P y x) (Q y w)) =ᶠ[𝓝 z] (fun _ ↦ (0:ℝ)) :=
    orth.mono (fun _ hy ↦ hy x w)
  have derivative := (da.hasFDerivAt.clm_apply dr).clm_apply qw
  have zero := congrArg (fun L : X →L[ℝ] ℝ ↦ L h)
    (derivative.fderiv.symm.trans (vanish.fderiv_eq.trans
      (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) z).fderiv))
  change A z r (fderiv ℝ Q z h w) +
    (A z (-w) (Q z w) + fderiv ℝ A z h r (Q z w)) = 0 at zero
  rw [map_neg,ContinuousLinearMap.neg_apply] at zero
  have pair := congrArg (A z w) split
  rw [map_add] at pair
  linarith only [pair,zero]

/-- The derivative price of the physical metric kernel projection uses
the already measured Riesz projection derivative. The row derivative
does not occur, even if the row changes rapidly along its range. -/
theorem funded_metric_projection_derivative
    (met : X → S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] W)
    {Ω : Set X} (opened : IsOpen Ω) {z : X} (hit : z ∈ Ω)
    (smooth : ContDiffOn ℝ ∞ (fun y ↦ (met y).toContinuousLinearMap) Ω)
    (regular : ContDiffOn ℝ ∞ row Ω)
    (positive : ∀ y ∈ Ω, ∀ v : S, v ≠ 0 → 0 < met y v v)
    (onto : ∀ y ∈ Ω, Surjective (row y))
    {M D c B : ℝ} (hc : 0 < c) (low : ∀ v : S, c*‖v‖^2 ≤ met z v v)
    (up : ‖(met z).toContinuousLinearMap‖ ≤ M)
    (grad : ‖fderiv ℝ (fun y ↦ (met y).toContinuousLinearMap) z‖ ≤ D)
    (riesz : ‖fderiv ℝ (fun y ↦ metricKernelProjection
      (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (row y)) z‖ ≤ B) :
    let P := fun y ↦ metricKernelProjection (met y) (row y)
    ‖P z‖ ≤ M/c ∧ ‖fderiv ℝ P z‖ ≤ (M/c) * (D + 2*M*B) / c := by
  intro P
  let J := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  let Q := fun y ↦ metricKernelProjection J (row y)
  let A := fun y ↦ (met y).toContinuousLinearMap
  have hM := (norm_nonneg _).trans up
  have hD := (norm_nonneg _).trans grad
  have hB := (norm_nonneg _).trans riesz
  have pos (v : S) (hv : v ≠ 0) : 0 < J v v := real_inner_self_pos.mpr hv
  have da : DifferentiableAt ℝ A z :=
    (smooth.contDiffAt (opened.mem_nhds hit)).differentiableAt (by simp)
  have dp : DifferentiableAt ℝ P z :=
    ((contDiffOn_metricKernelProjection met row smooth regular positive onto).contDiffAt
      (opened.mem_nhds hit)).differentiableAt (by simp)
  have dq : DifferentiableAt ℝ Q z :=
    ((contDiffOn_metricKernelProjection (fun _ ↦ J) row contDiffOn_const regular
      (fun _ _ ↦ pos) onto).contDiffAt (opened.mem_nhds hit)).differentiableAt (by simp)
  have fixes : (fun y ↦ (Q y).comp (P y)) =ᶠ[𝓝 z] P := by
    filter_upwards [opened.mem_nhds hit] with y hy
    apply ContinuousLinearMap.ext
    intro x
    exact metricKernelProjection_of_mem J (row y) _ (metricKernelProjection_mem (met y)
      (positive y hy) (row y) (onto y hy) x)
  have orth : ∀ᶠ y in 𝓝 z, ∀ x w : S, A y (x-P y x) (Q y w) = 0 := by
    filter_upwards [opened.mem_nhds hit] with y hy
    intro x w
    exact metricKernelProjection_orthogonal (met y) (row y) x (Q y w)
      (metricKernelProjection_mem J pos (row y) (onto y hy) w)
  have bounds (x : S) : ‖P z x‖ ≤ M/c*‖x‖ ∧ ‖x-P z x‖ ≤ M/c*‖x‖ :=
    funded_metric_projection_values (met z) (row z) (onto z hit) hc low up x
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x ↦ (bounds x).1),?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let w := fderiv ℝ P z h x
  let r := x - P z x
  change ‖w‖ ≤ _
  by_cases zero : w = 0
  · rw [zero,norm_zero]
    positivity
  have hw := norm_pos_iff.mpr zero
  have dQ (v : S) : ‖fderiv ℝ Q z h v‖ ≤ B*‖h‖*‖v‖ :=
    ((fderiv ℝ Q z).le_opNorm₂ h v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right riesz (norm_nonneg h)) (norm_nonneg v))
  have smallQ : ‖Q z w‖ ≤ ‖w‖ := by
    have star : Q z = (row z).ker.starProjection :=
      metricKernelProjection_eq_starProjection J (fun _ _ ↦ rfl) (row z) (onto z hit)
    rw [star]
    exact (row z).ker.norm_starProjection_apply_le w
  have one : A z r (fderiv ℝ Q z h w) ≤ M * (M/c*‖x‖) * (B*‖h‖*‖w‖) :=
    (funded_metric_pair_upper up r _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (bounds x).2 hM) (dQ w) (norm_nonneg _) (by positivity))
  have two : fderiv ℝ A z h r (Q z w) ≤ D*‖h‖ * (M/c*‖x‖) * ‖w‖ := by
    have dh : ‖fderiv ℝ A z h‖ ≤ D*‖h‖ :=
      ((fderiv ℝ A z).le_opNorm h).trans (mul_le_mul_of_nonneg_right grad (norm_nonneg h))
    exact (funded_metric_pair_upper dh r _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (bounds x).2 (by positivity)) smallQ (norm_nonneg _) (by positivity))
  have three : A z w (fderiv ℝ Q z h (P z x)) ≤ M*‖w‖ * (B*‖h‖ * (M/c*‖x‖)) :=
    (funded_metric_pair_upper up w _).trans (mul_le_mul_of_nonneg_left
      ((dQ _).trans (mul_le_mul_of_nonneg_left (bounds x).1 (by positivity))) (by positivity))
  have identity : A z w w = A z r (fderiv ℝ Q z h w) +
      fderiv ℝ A z h r (Q z w) + A z w (fderiv ℝ Q z h (P z x)) :=
    funded_metric_projection_energy A P Q da dp dq fixes orth h x
  apply le_of_mul_le_mul_left _ (mul_pos hc hw)
  calc
    c * ‖w‖ * ‖w‖ = c * ‖w‖^2 := by ring
    _ ≤ A z w w := low w
    _ = _ := identity
    _ ≤ _ := add_le_add (add_le_add one two) three
    _ = c * ‖w‖ * (M/c * (D+2*M*B)/c * ‖h‖ * ‖x‖) := by field_simp <;> ring

#print axioms funded_metric_projection_values
#print axioms funded_metric_projection_energy
#print axioms funded_metric_projection_derivative
end FundedProjectionMetric
end CriticalEmbedding.Convergence
end

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09 Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical InnerProductSpace

section FundedMetricProjectionPrice
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedProjectionPriceFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedProjectionPriceFormSpace (n : ℕ) :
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

/-- Uniform price on actual observed samples. M, c and the affine
derivative bound are chosen on the original finite atlas. The only
moving-room input to the price is the Riesz projection derivative. -/
theorem fundedMetricChart_projection_price
    (ag : BufferedScalarAtlas idx n M) (g : MetricG) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (site : Site), site.atlas = ag →
      ∀ (a : idx) (N : NormalMeanChart S q site.reference (site.chart a) site.σ),
      N.stress = j → ∀ z ∈ N.domain, z ∈ site.obs a →
      ‖fderiv ℝ (fun y ↦ metricKernelProjection
        (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (N.row y)) z‖ ≤ B →
      let C := fundedMetricChart site g a N
      let P := fun y ↦ metricKernelProjection (C.metric y) (C.row y)
      ‖P z‖ ≤ K ∧ ‖fderiv ℝ P z‖ ≤ K := by
  let menu := BufferedScalarAtlas.actualChartStressMetricMenu ag g (fun _ ↦ j)
  obtain ⟨M₀,hM,c,hc,buy⟩ := exists_compact_metric_menu_pullback_price 1
    menu.1.domain menu.1.samples menu.1.openDomain menu.1.compact menu.1.inside
    menu.1.metric menu.1.smooth menu.1.positive
  let price := M₀/c * (M₀ + 2*M₀*B) / c
  refine ⟨max (M₀/c) price,(div_nonneg hM hc.le).trans (le_max_left _ _),?_⟩
  intro site same a N stress z hz obs old C P
  let aff := fun y : X ↦ site.center a + (site.scale:ℝ) • y
  let ell : {t : ℝ // 0 < t} := ⟨1,zero_lt_one⟩
  have wide : (ell:ℝ)*(site.scale:ℝ) ≤ 1 := by
    change 1*(site.scale:ℝ) ≤ 1
    rw [one_mul]
    exact site.smallScale
  have valid : MapsTo aff N.domain (menu.1.domain a) := by
    rw [menu.2.1]
    change MapsTo aff N.domain (ag.chart a).target
    rw [← same]
    exact fun _ hy ↦ N.inside hy
  have sample : MapsTo aff {z} (menu.1.samples a) := by
    rw [menu.2.2.1]
    change MapsTo aff {z} (tsupport (ag.cutoff a))
    rw [← same]
    intro y hy
    rw [mem_singleton_iff.mp hy]
    change z ∈ tsupport (nativeOuterCutoff (site.atlas.cutoff a) (site.center a) site.scale) at obs
    rw [nativeOuterCutoff_tsupport] at obs
    exact obs
  have chosen : EqOn (fun y ↦ (C.metric y).toContinuousLinearMap)
      (fun y ↦ (menu.1.metric a (aff y)).toContinuousLinearMap) N.domain := by
    intro y _
    change ((BufferedScalarAtlas.actualChartStressMetricMenu site.atlas g
      (fun _ ↦ N.stress)).1.metric a (aff y)).toContinuousLinearMap = _
    rw [stress,same] <;> rfl
  obtain ⟨jet,_,coercive⟩ := buy a (site.center a) site.scale ell N.domain {z} C.metric
    wide N.openDomain (singleton_subset_iff.mpr hz) valid sample chosen
  have upper : ‖(C.metric z).toContinuousLinearMap‖ ≤ M₀ := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      jet.budget.2.2 0 zero_le_one z (mem_singleton _)
  have grad : ‖fderiv ℝ (fun y ↦ (C.metric y).toContinuousLinearMap) z‖ ≤ M₀ := by
    simpa only [ell,pow_one,one_mul,norm_iteratedFDeriv_one] using
      jet.budget.2.2 1 le_rfl z (mem_singleton _)
  have bound := funded_metric_projection_derivative C.metric C.row C.openDomain hz
    C.metricSmooth C.rowSmooth C.positive C.onto hc (coercive z (mem_singleton _)) upper grad old
  exact ⟨bound.1.trans (le_max_left _ _),bound.2.trans (le_max_right _ _)⟩

/-- This is directly applicable to the D₀ witness in FundedMetricEscape.
The equality of row functions passes the old derivative unchanged. -/
theorem fundedMetricChart_projection_at_support
    (ag : BufferedScalarAtlas idx n M) (g : MetricG) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (site : Site), site.atlas = ag →
      ∀ (a : idx) (N D : NormalMeanChart S q site.reference (site.chart a) site.σ),
      N.stress = j → N.support ⊆ site.obs a → D.domain ⊆ N.domain →
      D.support = N.support → D.stress = N.stress → D.row = N.row →
      (∀ z ∈ N.domain, ‖fderiv ℝ (fun y ↦ metricKernelProjection
        (N.metric y) (N.row y)) z‖ ≤ B) →
      (∀ z, N.metric z = (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv) →
      ∀ z ∈ D.support,
      let C := fundedMetricChart site g a D
      let P := fun y ↦ metricKernelProjection (C.metric y) (C.row y)
      ‖P z‖ ≤ K ∧ ‖fderiv ℝ P z‖ ≤ K := by
  obtain ⟨K,nn,buy⟩ := fundedMetricChart_projection_price (q:=q) ag g j B
  refine ⟨K,nn,?_⟩
  intro site same a N D stress covered sub supp read row old riesz z hz
  have live := D.buffered hz
  have obs := covered (show z ∈ N.support from supp ▸ hz)
  refine buy site same a D (read.trans stress) z live obs ?_
  have price := old z (sub live)
  rw [row]
  simpa only [riesz] using price

#print axioms fundedMetricChart_projection_price
#print axioms fundedMetricChart_projection_at_support
/-- All restrictions of the installed room have the same first
projection price once the metric is changed. -/
def FundedStableRoom (site : Site) (g : MetricG) (j : S ≃ₗ[ℝ] SymmetricSquare X) (B : ℝ)
    (a : idx) (N : NormalMeanChart S q site.reference (site.chart a) site.σ) : Prop :=
  let K := (fundedMetricChart_projection_at_support (q:=q) site.atlas g j B).choose
  N.support ⊆ site.obs a ∧
  (∀ p ∈ N.domain, ‖N.frame p‖ ≤ 1 ∧
    ‖metricRowRightInverse (N.metric p) (N.row p)‖ ≤ B) ∧
  0 ≤ K ∧
  ∀ D₀ : NormalMeanChart S q site.reference (site.chart a) site.σ,
    D₀.domain ⊆ N.domain → D₀.support = N.support → D₀.stress = N.stress → D₀.row = N.row →
    ∀ z ∈ D₀.support,
      let C := fundedMetricChart site g a D₀
      let P := fun y ↦ metricKernelProjection (C.metric y) (C.row y)
      ‖P z‖ ≤ K ∧ ‖fderiv ℝ P z‖ ≤ K

theorem funded_stable_room (site : Site) (g : MetricG) (j : S ≃ₗ[ℝ] SymmetricSquare X) (B : ℝ)
    (a : idx) (N : NormalMeanChart S q site.reference (site.chart a) site.σ)
    (seen : N.support ⊆ site.obs a) (stress : N.stress = j)
    (room : ∀ p ∈ N.domain, ‖N.frame p‖ ≤ 1 ∧ ‖metricRowRightInverse (N.metric p) (N.row p)‖ ≤ B)
    (old : ∀ p ∈ N.domain,
      ‖fderiv ℝ (fun y ↦ metricKernelProjection (N.metric y) (N.row y)) p‖ ≤ B)
    (eq : ∀ p, N.metric p = (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv) :
    FundedStableRoom site g j B a N := by
  let buy := fundedMetricChart_projection_at_support (q:=q) site.atlas g j B
  refine ⟨seen,room,buy.choose_spec.1,?_⟩
  intro D₀ sub supp read row
  exact buy.choose_spec.2 site rfl a N D₀ stress seen sub supp read row old eq

#print axioms funded_stable_room

end FundedMetricProjectionPrice
end CriticalEmbedding.Convergence
end

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09 Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical InnerProductSpace

section FundedMetricReadFee
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedReadFeeFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedReadFeeFormSpace (n : ℕ) :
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


section LocalKernel
variable {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
  (C : NormalMeanChart S q F e σ)

/-- This intrinsic first reading is only evaluated on an actual kernel
vector. It therefore uses only the derivative of the row on the kernel. -/
def fundedMetricKernelFirst (T : RoomTensor) (p h : X) (w : S) : ℝ :=
  fderiv ℝ (C.readGlobalMeanTensor T) p h w -
    C.readGlobalMeanTensor T p (metricRowRightInverse (C.metric p) (C.row p)
      (fderiv ℝ C.row p h w))

def fundedMetricTrace (T : RoomTensor) (y : X) : StrongDual ℝ S :=
  (C.readGlobalMeanTensor T y).comp (metricKernelProjection (C.metric y) (C.row y))

theorem fundedMetricTrace_price (T : RoomTensor) {p : X} (hp : p ∈ C.domain)
    (smooth : ContDiffOn ℝ ∞ (chartTensorField e T.val) e.target)
    {K E₀ E₁ : ℝ} (h₀ : 0 ≤ E₀) (h₁ : 0 ≤ E₁)
    (paid :
      let P := fun y ↦ metricKernelProjection (C.metric y) (C.row y)
      ‖P p‖ ≤ K ∧ ‖fderiv ℝ P p‖ ≤ K)
    (zero : ∀ w ∈ (C.row p).ker, ‖C.readGlobalMeanTensor T p w‖ ≤ E₀*‖w‖)
    (one : ∀ (h : X) (w : S), w ∈ (C.row p).ker →
      ‖fundedMetricKernelFirst C T p h w‖ ≤ E₁ * ‖h‖ * ‖w‖) :
    let ρ := fundedMetricTrace C T
    DifferentiableAt ℝ ρ p ∧ ‖ρ p‖ ≤ E₀*K ∧ ‖fderiv ℝ ρ p‖ ≤ E₁*K+E₀*K*K := by
  intro ρ
  let ψ := C.readGlobalMeanTensor T
  let P := fun y ↦ metricKernelProjection (C.metric y) (C.row y)
  have dψ : DifferentiableAt ℝ ψ p := by
    unfold ψ
    rw [C.readGlobalMeanTensor_eq_fixedStressRead T]
    exact (((integerFeedbackStressRead C.stress).contDiff.comp_contDiffOn
      (smooth.mono C.inside)).contDiffAt (C.openDomain.mem_nhds hp)).differentiableAt (by simp)
  have dp : DifferentiableAt ℝ P p :=
    ((contDiffOn_metricKernelProjection C.metric C.row C.metricSmooth C.rowSmooth
      C.positive C.onto).contDiffAt (C.openDomain.mem_nhds hp)).differentiableAt (by simp)
  have diff : DifferentiableAt ℝ ρ p := dψ.clm_comp dp
  have nn := (norm_nonneg _).trans paid.1
  have small (w : S) : ‖P p w‖ ≤ K*‖w‖ :=
    ((P p).le_opNorm w).trans (mul_le_mul_of_nonneg_right paid.1 (norm_nonneg _))
  have low (w : S) : ‖ρ p w‖ ≤ E₀*K*‖w‖ := by
    rw [mul_assoc]
    exact (zero (P p w) (C.kernelPart_mem hp w)).trans
      (mul_le_mul_of_nonneg_left (small w) h₀)
  refine ⟨diff,ContinuousLinearMap.opNorm_le_bound _ (by positivity) low,?_⟩
  have idem : (fun y ↦ (ρ y).comp (P y)) =ᶠ[𝓝 p] ρ := by
    filter_upwards [C.openDomain.mem_nhds hp] with y hy
    apply ContinuousLinearMap.ext
    intro w
    exact congrArg (ψ y) (metricKernelProjection_of_mem (C.metric y) (C.row y)
      (P y w) (C.kernelPart_mem hy w))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have split : fderiv ℝ ρ p h v =
      ρ p (fderiv ℝ P p h v) + fderiv ℝ ρ p h (P p v) := by
    have eq := fderiv_clm_comp diff dp
    rw [idem.fderiv_eq] at eq
    exact congrArg (fun L : X →L[ℝ] StrongDual ℝ S ↦ L h v) eq
  have intrinsic (w : S) (hw : w ∈ (C.row p).ker) :
      fderiv ℝ ρ p h w = fundedMetricKernelFirst C T p h w := by
    have eq : fderiv ℝ ρ p h w = ψ p (fderiv ℝ P p h w) + fderiv ℝ ψ p h (P p w) :=
      congrArg (fun L : X →L[ℝ] StrongDual ℝ S ↦ L h w) (fderiv_clm_comp dψ dp)
    have same : P p w = w := metricKernelProjection_of_mem (C.metric p) (C.row p) w hw
    have jet : fderiv ℝ P p h w =
        -metricRowRightInverse (C.metric p) (C.row p) (fderiv ℝ C.row p h w) :=
      fderiv_metricKernelProjection_apply_of_mem C.openDomain C.metric C.row
        (C.metricSmooth.of_le (by simp)) (C.rowSmooth.of_le (by simp)) C.positive C.onto hp h w hw
    rw [eq,same,jet,map_neg,add_comm,← sub_eq_add_neg] <;> rfl
  have jet : ‖fderiv ℝ P p h v‖ ≤ K * ‖h‖ * ‖v‖ :=
    ((fderiv ℝ P p).le_opNorm₂ h v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right paid.2 (norm_nonneg h)) (norm_nonneg v))
  rw [split,intrinsic (P p v) (C.kernelPart_mem hp v)]
  refine (norm_add_le _ _).trans ?_
  exact (add_le_add
    ((low _).trans (mul_le_mul_of_nonneg_left jet (by positivity)))
    ((one h (P p v) (C.kernelPart_mem hp v)).trans
      (mul_le_mul_of_nonneg_left (small v) (by positivity)))).trans_eq (by ring)

end LocalKernel

/-- One change of chart consumes three powers of the transition
constant, including the two terms from differentiating the slots. -/
theorem fundedMetricTrace_pull_price (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ρ : X → StrongDual ℝ S) (R : X → X) (z u v : X)
    (diff : DifferentiableAt ℝ ρ (R z)) (reg : DifferentiableAt ℝ R z)
    (jac : DifferentiableAt ℝ (fderiv ℝ R) z)
    {τ L₀ L₁ : ℝ} (base : ‖ρ (R z)‖ ≤ L₀) (first : ‖fderiv ℝ ρ (R z)‖ ≤ L₁)
    (d1 : ‖fderiv ℝ R z‖ ≤ τ) (d2 : ‖fderiv ℝ (fderiv ℝ R) z‖ ≤ τ^2) :
    let f := fun y ↦ normalMeanStressReader j (ρ (R y)) (fderiv ℝ R y u) (fderiv ℝ R y v)
    ‖fderiv ℝ f z‖ ≤ ‖normalMeanStressReader j‖ * τ^3 * (L₁+2*L₀) * (‖u‖*‖v‖) := by
  intro f
  let L := normalMeanStressReader j
  let J := fderiv ℝ R
  let B := L (ρ (R z))
  have ht := (norm_nonneg _).trans d1
  have h₀ := (norm_nonneg _).trans base
  have h₁ := (norm_nonneg _).trans first
  have bnd : ‖B‖ ≤ ‖L‖ * L₀ :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left base (norm_nonneg _))
  have single (w : X) : ‖J z w‖ ≤ τ * ‖w‖ :=
    ((J z).le_opNorm _).trans (mul_le_mul_of_nonneg_right d1 (norm_nonneg _))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  let D := fderiv ℝ J z h
  let C := L (fderiv ℝ ρ (R z) (J z h))
  have twice (w : X) : ‖D w‖ ≤ τ^2 * ‖h‖ * ‖w‖ :=
    ((fderiv ℝ J z).le_opNorm₂ h w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d2 (norm_nonneg h)) (norm_nonneg w))
  have cnd : ‖C‖ ≤ ‖L‖ * (L₁ * (τ * ‖h‖)) :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (((fderiv ℝ ρ (R z)).le_opNorm _).trans (mul_le_mul first (single h)
        (norm_nonneg _) h₁)) (norm_nonneg _))
  have pulled := L.hasFDerivAt.comp z (diff.hasFDerivAt.comp z reg.hasFDerivAt)
  have slot (a : X) := (ContinuousLinearMap.apply ℝ X a).hasFDerivAt.comp z jac.hasFDerivAt
  have product : fderiv ℝ f z h =
      B (J z u) (D v) + (B (D u) (J z v) + C (J z u) (J z v)) :=
    congrArg (fun A : X →L[ℝ] ℝ ↦ A h) ((pulled.clm_apply (slot u)).clm_apply (slot v)).fderiv
  have pay (Q : X →L[ℝ] StrongDual ℝ X) (x y : X) {b c d : ℝ}
      (q₀ : ‖Q‖ ≤ b) (x₀ : ‖x‖ ≤ c) (y₀ : ‖y‖ ≤ d) :
      ‖Q x y‖ ≤ b*c*d :=
    (Q.le_opNorm₂ x y).trans (mul_le_mul
      (mul_le_mul q₀ x₀ (norm_nonneg _) ((norm_nonneg _).trans q₀)) y₀ (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans q₀) ((norm_nonneg _).trans x₀)))
  rw [product]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (pay B _ _ bnd (single u) (twice v))
    ((norm_add_le _ _).trans (add_le_add (pay B _ _ bnd (twice u) (single v))
      (pay C _ _ cnd (single u) (single v))))).trans_eq ?_
  dsimp only [L]
  ring

variable (site : Site) (g : MetricG)

/-- The entire first-order owner pull uses a pre-existing atlas price
and just the two intrinsic kernel readings. -/
theorem fundedMetricKernelPull_first_price
    (a i : idx) (N : NormalMeanChart S q site.reference (site.chart i) site.σ)
    (z : X) (hz : z ∈ site.obs a) (live : (site.chart a).symm z ∈ (site.chart i).source)
    (inside : site.chart i ((site.chart a).symm z) ∈ N.domain)
    (observed : site.chart i ((site.chart a).symm z) ∈ site.obs i)
    (T : RoomTensor)
    (smooth : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T.val) (site.chart i).target)
    (u v : X) {K E₀ E₁ : ℝ} (h₀ : 0 ≤ E₀) (h₁ : 0 ≤ E₁) :
    let p := site.chart i ((site.chart a).symm z)
    let C := fundedMetricChart site g i N
    let P := fun y ↦ metricKernelProjection (C.metric y) (C.row y)
    let τ := fundedReturnOverlap site.atlas
    (‖P p‖ ≤ K ∧ ‖fderiv ℝ P p‖ ≤ K) →
    (∀ w ∈ (C.row p).ker, ‖C.readGlobalMeanTensor T p w‖ ≤ E₀*‖w‖) →
    (∀ (h : X) (w : S), w ∈ (C.row p).ker →
      ‖fundedMetricKernelFirst C T p h w‖ ≤ E₁ * ‖h‖ * ‖w‖) →
    ‖fderiv ℝ (fundedMetricKernelPull site g a i N T u v) z‖ ≤
      ‖normalMeanStressReader N.stress‖ * τ^3 * (E₁*K+E₀*K*K+2*(E₀*K)) * (‖u‖*‖v‖) := by
  intro p C P τ paid zero one
  let d := site.chart a
  let e := site.chart i
  let x := d.symm z
  let R := (e : M → X) ∘ (d.symm : X → M)
  let U := d.target ∩ (d.symm : X → M) ⁻¹' e.source
  have target : z ∈ d.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
  have atU : z ∈ U := ⟨target,live⟩
  have maximal (k : idx) : site.chart k ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart k) (site.center k) site.scale
  have op : IsOpen U := d.isOpen_inter_preimage_symm e.open_source
  have transition : ContDiffOn ℝ ∞ R U := maximalTransition_contDiffOn (maximal i) (maximal a)
  have db : DifferentiableAt ℝ R z :=
    (transition.contDiffAt (op.mem_nhds atU)).differentiableAt (by simp)
  have dj : DifferentiableAt ℝ (fderiv ℝ R) z :=
    ((transition.fderiv_of_isOpen op (m:=∞) (by simp)).contDiffAt
      (op.mem_nhds atU)).differentiableAt (by simp)
  let ag := site.atlas
  have tr := ag.integerPacketTransitionCost_spec ag.observationBody
    (fun j ↦ (ag.compact_observationBody j).isClosed) ag.observationBody_subset_source 0
  have view : x ∈ ag.observationBody i := by
    refine ⟨site.center i + (site.scale:ℝ) • p,?_,?_⟩
    · change p ∈ tsupport (nativeOuterCutoff (ag.cutoff i) (site.center i) site.scale) at observed
      rwa [nativeOuterCutoff_tsupport] at observed
    · exact e.left_inv live
  have d1 : ‖fderiv ℝ R z‖ ≤ τ := by
    simpa only [norm_iteratedFDeriv_one,pow_one] using
      tr.2 site.center site.scale site.smallScale i a z hz view 1 le_rfl (by norm_num)
  have d2 : ‖fderiv ℝ (fderiv ℝ R) z‖ ≤ τ^2 := by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact tr.2 site.center site.scale site.smallScale i a z hz view 2 (by norm_num) (by norm_num)
  obtain ⟨diff,base,first⟩ := fundedMetricTrace_price C T inside smooth h₀ h₁ paid zero one
  exact fundedMetricTrace_pull_price N.stress (fundedMetricTrace C T) R z u v
    diff db dj base first d1 d2

variable (chart : Room → idx)
  (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
  (N : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ)
local notation "owner" => (fun l ↦ site.chart (chart l))
local notation "selected" => (fun l ↦ fundedMetricChart site g (chart l) (N l))

/-- For every selected support room a strict overrun of this first
derivative forces one of the two actual kernel readings to exceed its
quoted amount. In particular this holds for a room chosen before T. -/
theorem fundedRoomResidual_first_excess
    (dim : q+n = criticalDim n)
    (imm : ∀ x : M, Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x))
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (covered : ∀ l, (N l).support ⊆ site.obs (chart l))
    (a : idx) (z : X) (hz : z ∈ site.obs a)
    (l : Room) (live : (site.chart a).symm z ∈ tsupport (part l))
    (T : RoomTensor)
    (smooth : ContDiffOn ℝ ∞ (chartTensorField (owner l) T.val) (owner l).target)
    (u v : X) {K E₀ E₁ : ℝ} (h₀ : 0 ≤ E₀) (h₁ : 0 ≤ E₁) :
    let p := owner l ((site.chart a).symm z)
    let C := selected l
    let P := fun y ↦ metricKernelProjection (C.metric y) (C.row y)
    let τ := fundedReturnOverlap site.atlas
    (‖P p‖ ≤ K ∧ ‖fderiv ℝ P p‖ ≤ K) →
    site.δ * (‖normalMeanStressReader (N l).stress‖ * τ^3 *
      (E₁*K+E₀*K*K+2*(E₀*K)) * (‖u‖*‖v‖)) <
      site.δ^1 * ‖iteratedFDeriv ℝ 1 (fundedRoomResidual site part owner selected T a u v) z‖ →
    (∃ w ∈ (C.row p).ker, E₀*‖w‖ < ‖C.readGlobalMeanTensor T p w‖) ∨
      ∃ (h : X) (w : S), w ∈ (C.row p).ker ∧
        E₁*‖h‖*‖w‖ < ‖fundedMetricKernelFirst C T p h w‖ := by
  intro p C P τ paid high
  have supp : p ∈ (N l).support := by
    rw [mapped l]
    exact ⟨_,live,rfl⟩
  have same := fundedRoomResidual_owner_pull site g chart part N dim imm src mapped a z hz l live T u v
  rw [same.2 1,pow_one,norm_iteratedFDeriv_one] at high
  by_contra! small
  have price := fundedMetricKernelPull_first_price site g a (chart l) (N l) z hz (src l live)
    ((N l).buffered supp) (covered l supp) T smooth u v h₀ h₁ paid small.1 small.2
  have pos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  exact high.not_ge (mul_le_mul_of_nonneg_left price pos.le)

#print axioms fundedMetricTrace_price
#print axioms fundedMetricTrace_pull_price
#print axioms fundedMetricKernelPull_first_price
#print axioms fundedRoomResidual_first_excess
end FundedMetricReadFee
end CriticalEmbedding.Convergence
end
