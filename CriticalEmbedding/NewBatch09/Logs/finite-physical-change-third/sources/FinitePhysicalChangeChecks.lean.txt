import CriticalEmbedding.NewBatch09.Normal.FinitePhysicalChange

/-! Exact two-packet, repeated, opposite, empty and zero-amplitude physical updates. -/

noncomputable section
open Bundle Manifold
open scoped BigOperators ContDiff
set_option autoImplicit false

namespace CriticalEmbedding.NewBatch09

open Installation GlobalEmbedding.Offline

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "D" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,D)
local notation "MetricM" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _)

/-- Two actual overlapping maps give one complete cross section at the same base. -/
example (g : MetricM) (F U V : M → Y)
    (hF : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (hU : ContMDiff IM 𝓘(ℝ,Y) ∞ U)
    (hV : ContMDiff IM 𝓘(ℝ,Y) ∞ V) (μ : ℝ) :
    originalResidual g (F + μ • (U + V)) - originalResidual g F =
      ((originalResidual g (F + μ • U) - originalResidual g F) +
       (originalResidual g (F + μ • V) - originalResidual g F)) -
      μ ^ 2 • metricCrossTerm (I := IM) U V := by
  let N : ℕ → M → Y := fun i => if i = 0 then U else V
  have hN (i : ℕ) (_ : i < 2) : ContMDiff IM 𝓘(ℝ,Y) ∞ (N i) := by
    dsimp only [N]
    split <;> assumption
  simpa [N, Finset.sum_range_succ] using
    originalResidual_range_update_eq_sum_sub_cross g 2 F N hF hN μ

/-- On the Euclidean line use the true identity map scaled from slope three.
At amplitude two, two identical unit increments give change -40 whereas
two opposite unit increments give zero. Both individual updates are nonzero. -/
example (g : ContMDiffRiemannianMetric 𝓘(ℝ,E 1) ∞ (E 1) (TangentSpace 𝓘(ℝ,E 1) : E 1 → Type _)) :
    let P : E 1 → E (criticalDim 1) := id
    let v : E 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let Δ := fun t : ℝ => originalResidual g ((3 + 2 * t) • P) 0 v v -
      originalResidual g ((3 : ℝ) • P) 0 v v
    Δ 1 = -16 ∧ Δ (-1) = 8 ∧
      Δ (1 + 1) = -40 ∧ Δ (1 + 1) - (Δ 1 + Δ 1) = -8 ∧
      Δ (1 + (-1)) = 0 ∧ Δ (1 + (-1)) - (Δ 1 + Δ (-1)) = 8 := by
  intro P v Δ
  have hP : ContMDiff 𝓘(ℝ,E 1) 𝓘(ℝ,E (criticalDim 1)) ∞ P := contMDiff_id
  have hunit : GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ,E 1)) P 0 v v = 1 := by
    let vt : TangentSpace 𝓘(ℝ,E 1) (0 : E 1) := v
    have hd : mfderiv 𝓘(ℝ,E 1) 𝓘(ℝ,E 1) (id : E 1 → E 1) 0 =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ,E 1) (0 : E 1)) := mfderiv_id
    have hv := DFunLike.congr_fun hd vt
    have hnorm : inner ℝ v v = 1 := by
      rw [real_inner_self_eq_norm_sq]
      change ‖(PiLp.single 2 (0 : Fin 1) (1 : ℝ) : E 1)‖ ^ 2 = 1
      rw [PiLp.norm_single, norm_one, one_pow]
    exact (congrArg (fun z : TangentSpace 𝓘(ℝ,E 1) (0 : E 1) =>
      inner ℝ (tangentSpaceCastModel 𝓘(ℝ,E 1) (0 : E 1) z)
        (tangentSpaceCastModel 𝓘(ℝ,E 1) (0 : E 1) z)) hv).trans hnorm
  have hR (s : ℝ) : originalResidual g (s • P) 0 v v = g.inner 0 v v - s ^ 2 := by
    change g.inner 0 v v - GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ,E 1)) (s • P) 0 v v = _
    rw [inducedMetric_const_rescale P hP s]
    change g.inner 0 v v - s ^ 2 * GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ,E 1)) P 0 v v = _
    rw [hunit, mul_one]
  have hΔ (t : ℝ) : Δ t = -(12 * t + 4 * t ^ 2) := by
    change originalResidual g ((3 + 2 * t) • P) 0 v v - originalResidual g ((3 : ℝ) • P) 0 v v = _
    rw [hR, hR]
    ring
  simp only [hΔ]
  norm_num

/-- Both zero-amplitude and empty-prefix endpoints are the original physical map. -/
example (g : MetricM) (F : M → Y) (N : ℕ → M → Y) (m : ℕ) (μ : ℝ) :
    originalResidual g (F + (0 : ℝ) • (∑ i ∈ Finset.range m, N i)) - originalResidual g F = 0 ∧
    originalResidual g (F + μ • (∑ i ∈ Finset.range 0, N i)) - originalResidual g F = 0 := by
  have hz : originalResidual g F - originalResidual g F = 0 := by
    funext x
    ext v w
    change originalResidual g F x v w - originalResidual g F x v w = (0 : ℝ)
    exact sub_self _
  constructor
  · rw [zero_smul, add_zero]
    exact hz
  · rw [Finset.range_zero, Finset.sum_empty, smul_zero, add_zero]
    exact hz

set_option pp.deepTerms true
set_option pp.maxSteps 100000

#check @originalResidual_range_update_eq_sum_sub_cross

#print axioms GlobalEmbedding.Offline.inducedMetric_actual_update
#print axioms GlobalEmbedding.Offline.metricCrossTerm_sub_left
#print axioms GlobalEmbedding.Offline.inducedMetric_const_rescale
#print axioms originalResidual_range_update_eq_sum_sub_cross

end CriticalEmbedding.NewBatch09
