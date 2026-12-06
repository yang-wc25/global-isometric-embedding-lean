import CriticalEmbedding.Installation.Bridges
import GlobalEmbedding.Offline.RepairMetricIdentity

/-! The change of the original residual under a finite simultaneous
update, compared with the individual updates at the same base map. -/

noncomputable section
open Bundle Manifold
open scoped BigOperators ContDiff
namespace CriticalEmbedding.NewBatch09
open Installation GlobalEmbedding.Offline GlobalEmbedding.Paper
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "D" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,D)
local notation "MetricM" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _)

omit [IsManifold IM ∞ M] in
private theorem cross_same_scale (A B : M → Y)
    (hA : ContMDiff IM 𝓘(ℝ,Y) ∞ A) (hB : ContMDiff IM 𝓘(ℝ,Y) ∞ B) (μ : ℝ) (x : M) :
    metricCrossTerm (I := IM) (μ • A) (μ • B) x =
      μ ^ 2 • metricCrossTerm (I := IM) A B x := by
  have h := inducedMetric_add (μ • A) (μ • B) (contMDiff_const_rescale A hA μ)
    (contMDiff_const_rescale B hB μ) x
  rw [← smul_add μ A B, inducedMetric_const_rescale (A + B) (hA.add hB) μ x,
    inducedMetric_add A B hA hB x, inducedMetric_const_rescale A hA μ x,
    inducedMetric_const_rescale B hB μ x] at h
  simp only [smul_add] at h
  ext v w
  have hvw := congrArg (fun t : LinearMap.BilinForm ℝ (TangentSpace IM x) => t v w) h
  let γ (P : M → Y) := inducedMetric (I := IM) P x v w
  change μ ^ 2 * γ A + μ ^ 2 * metricCrossTerm (I := IM) A B x v w + μ ^ 2 * γ B =
    μ ^ 2 * γ A + metricCrossTerm (I := IM) (μ • A) (μ • B) x v w + μ ^ 2 * γ B at hvw
  change metricCrossTerm (I := IM) (μ • A) (μ • B) x v w =
    μ ^ 2 * metricCrossTerm (I := IM) A B x v w
  linarith only [hvw]

omit [IsManifold IM ∞ M] in
private theorem cross_range_left (m : ℕ) (N : ℕ → M → Y) (V : M → Y)
    (hN : ∀ i < m, ContMDiff IM 𝓘(ℝ,Y) ∞ (N i)) :
    metricCrossTerm (I := IM) (∑ i ∈ Finset.range m, N i) V =
      ∑ i ∈ Finset.range m, metricCrossTerm (I := IM) (N i) V := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    funext x
    have hzero : ContMDiff IM 𝓘(ℝ,Y) ∞ (0 : M → Y) := contMDiff_const
    have h := metricCrossTerm_sub_left (I := IM) (0 : M → Y) 0 V hzero hzero x
    simp only [sub_self] at h
    ext v w
    have hvw := congrArg (fun t : LinearMap.BilinForm ℝ (TangentSpace IM x) => t v w) h
    change metricCrossTerm (I := IM) 0 V x v w =
      metricCrossTerm (I := IM) 0 V x v w - metricCrossTerm (I := IM) 0 V x v w at hvw
    change metricCrossTerm (I := IM) 0 V x v w = 0
    exact hvw.trans (sub_self _)
  | succ m ih =>
    have hprev : ∀ i < m, ContMDiff IM 𝓘(ℝ,Y) ∞ (N i) :=
      fun i hi => hN i (Nat.lt_succ_of_lt hi)
    let P := ∑ i ∈ Finset.range m, N i
    have hP : ContMDiff IM 𝓘(ℝ,Y) ∞ P :=
      contMDiff_finsetSum' (fun i hi => hprev i (Finset.mem_range.mp hi))
    rw [Finset.sum_range_succ N, Finset.sum_range_succ (fun i => metricCrossTerm (I := IM) (N i) V),
      ← ih hprev]
    funext x
    change metricCrossTerm (I := IM) (P + N m) V x =
      metricCrossTerm (I := IM) P V x + metricCrossTerm (I := IM) (N m) V x
    have h := metricCrossTerm_sub_left (I := IM) (P + N m) P V
      (hP.add (hN m (Nat.lt_succ_self m))) hP x
    rw [show P + N m - P = N m by abel] at h
    exact (eq_sub_iff_add_eq.mp h).symm.trans (add_comm _ _)

private theorem residual_change_add (g : MetricM) (F A B : M → Y)
    (hF : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (hA : ContMDiff IM 𝓘(ℝ,Y) ∞ A)
    (hB : ContMDiff IM 𝓘(ℝ,Y) ∞ B) (μ : ℝ) :
    originalResidual g (F + μ • (A + B)) - originalResidual g F =
      (originalResidual g (F + μ • A) - originalResidual g F) +
      (originalResidual g (F + μ • B) - originalResidual g F) -
      μ ^ 2 • metricCrossTerm (I := IM) A B := by
  rw [show F + μ • (A + B) = (F + μ • A) + μ • B by rw [smul_add, add_assoc]]
  funext x
  let G := (g.inner x).toLinearMap₁₂
  let γ (P : M → Y) := inducedMetric (I := IM) P x
  have h := inducedMetric_actual_update (F + μ • A) F (μ • B)
    (hF.add (contMDiff_const_rescale A hA μ)) hF (contMDiff_const_rescale B hB μ) x
  rw [show F + μ • A - F = μ • A by abel, cross_same_scale A B hA hB μ x] at h
  change γ ((F + μ • A) + μ • B) - γ (F + μ • A) - (γ (F + μ • B) - γ F) =
    μ ^ 2 • metricCrossTerm (I := IM) A B x at h
  change (G - γ ((F + μ • A) + μ • B)) - (G - γ F) =
    ((G - γ (F + μ • A)) - (G - γ F)) + ((G - γ (F + μ • B)) - (G - γ F)) -
    μ ^ 2 • metricCrossTerm (I := IM) A B x
  ext v w
  have hvw := congrArg (fun t : LinearMap.BilinForm ℝ (TangentSpace IM x) => t v w) h
  change γ ((F + μ • A) + μ • B) v w - γ (F + μ • A) v w -
    (γ (F + μ • B) v w - γ F v w) = μ ^ 2 * metricCrossTerm (I := IM) A B x v w at hvw
  change (G v w - γ ((F + μ • A) + μ • B) v w) - (G v w - γ F v w) =
    ((G v w - γ (F + μ • A) v w) - (G v w - γ F v w)) +
    ((G v w - γ (F + μ • B) v w) - (G v w - γ F v w)) -
    μ ^ 2 * metricCrossTerm (I := IM) A B x v w
  linarith only [hvw]

/-- Every independent update uses the original base map. For each pair
`j < i` the full physical cross tensor appears once, with the deficit sign. -/
theorem originalResidual_range_update_eq_sum_sub_cross
    (g : MetricM) (m : ℕ) (F : M → Y) (N : ℕ → M → Y)
    (hF : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (hN : ∀ i < m, ContMDiff IM 𝓘(ℝ,Y) ∞ (N i)) (μ : ℝ) :
    originalResidual g (F + μ • (∑ i ∈ Finset.range m, N i)) - originalResidual g F =
      (∑ i ∈ Finset.range m,
        (originalResidual g (F + μ • N i) - originalResidual g F)) -
      μ ^ 2 • (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range i,
        metricCrossTerm (I := IM) (N j) (N i)) := by
  let Δ (P : M → Y) := originalResidual g (F + μ • P) - originalResidual g F
  let pairs (i : ℕ) := ∑ j ∈ Finset.range i, metricCrossTerm (I := IM) (N j) (N i)
  change Δ (∑ i ∈ Finset.range m, N i) =
    (∑ i ∈ Finset.range m, Δ (N i)) - μ ^ 2 • (∑ i ∈ Finset.range m, pairs i)
  induction m with
  | zero =>
    simp [Δ]
    funext x
    ext v w
    change originalResidual g F x v w - originalResidual g F x v w = (0 : ℝ) - 0
    ring
  | succ m ih =>
    have hprev : ∀ i < m, ContMDiff IM 𝓘(ℝ,Y) ∞ (N i) :=
      fun i hi => hN i (Nat.lt_succ_of_lt hi)
    let P := ∑ i ∈ Finset.range m, N i
    have hP : ContMDiff IM 𝓘(ℝ,Y) ∞ P :=
      contMDiff_finsetSum' (fun i hi => hprev i (Finset.mem_range.mp hi))
    have hstep : Δ (P + N m) = Δ P + Δ (N m) -
        μ ^ 2 • metricCrossTerm (I := IM) P (N m) :=
      residual_change_add g F P (N m) hF hP (hN m (Nat.lt_succ_self m)) μ
    have hpair : metricCrossTerm (I := IM) P (N m) = pairs m :=
      cross_range_left m N (N m) hprev
    rw [Finset.sum_range_succ N, hstep, ih hprev, hpair,
      Finset.sum_range_succ (fun i => Δ (N i)), Finset.sum_range_succ pairs, smul_add]
    abel

end CriticalEmbedding.NewBatch09
