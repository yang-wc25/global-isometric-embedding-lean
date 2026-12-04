import CriticalEmbedding.Stress.SphereCompressionPath
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! # Rank and surjectivity on the same coefficient path -/

namespace CriticalEmbedding.Stress

open Filter
open scoped Topology

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise continuity of a family of finite-source operators implies
persistence of every lower rank bound at the reference parameter. -/
theorem eventually_finrank_range_ge_of_apply (C : ℝ → D →ₗ[ℝ] E)
    (hc : ∀ v, ContinuousAt (fun t => C t v) 0)
    (m : ℕ) (hm : m ≤ Module.finrank ℝ (C 0).range) :
    ∀ᶠ t in 𝓝 (0 : ℝ), m ≤ Module.finrank ℝ (C t).range := by
  let L : ℝ → D →L[ℝ] E := fun t => (C t).toContinuousLinearMap
  have hL : ContinuousAt L 0 := continuousAt_clm_apply.mpr hc
  have hop : IsOpen {B : D →L[ℝ] E | m ≤ Module.finrank ℝ B.range} := by
    convert isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := D) (F := E) m using 1
    ext B
    change m ≤ Module.finrank ℝ B.range ↔ (m : Cardinal) ≤ Module.rank ℝ B.range
    rw [← Module.finrank_eq_rank]
    norm_cast
  exact hL.eventually (hop.mem_nhds (show m ≤ Module.finrank ℝ (L 0).range from hm))

/-- One radius works for all finitely many actual coefficient paths, with no
requirement that the fiber operators be constant away from the reference time. -/
theorem exists_common_rank_interval {I : Type*} [Finite I]
    (P : I → ℝ → D →ₗ[ℝ] E) (m : I → ℕ)
    (hc : ∀ i v, ContinuousAt (fun t => P i t v) 0)
    (hr : ∀ i, m i ≤ Module.finrank ℝ (P i 0).range) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ i, m i ≤ Module.finrank ℝ (P i t).range := by
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, m i ≤ Module.finrank ℝ (P i t).range :=
    eventually_all.mpr fun i => eventually_finrank_range_ge_of_apply (P i) (hc i) (m i) (hr i)
  obtain ⟨δ, hδ, hw⟩ := Metric.eventually_nhds_iff.mp hall
  exact ⟨δ, hδ, fun t ht => hw (by simpa only [Real.dist_eq, sub_zero] using ht)⟩

/-- Specialize the common interval to the explicit, normalized paths through A.
The coefficient at each time is the same one used by the energy and derivative theorems. -/
theorem coefficientSpherePath_rank_interval {I V : Type*} [Finite I]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A H : I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] V)
    (R : I → ℝ) (hR : ∀ i, 0 < R i) (hr : ∀ i, 3 ≤ Module.finrank ℝ (A i).range) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ i,
      3 ≤ Module.finrank ℝ (coefficientSpherePath (R i) (A i) (H i) t).range := by
  refine exists_common_rank_interval (fun i => coefficientSpherePath (R i) (A i) (H i))
    (fun _ => 3) (fun i v => ?_) (fun i => ?_)
  · exact (coefficientSpherePath_hasDerivAt (hR i) (A i) (H i) v).continuousAt
  · change 3 ≤ Module.finrank ℝ (coefficientSpherePath (R i) (A i) (H i) 0).range
    rw [coefficientSpherePath_zero (hR i)]
    exact hr i

/-- A full-rank compression on a fixed actual stress fiber remains onto for
all nearby times on its specified path. -/
theorem exists_surjective_interval_of_apply [FiniteDimensional ℝ E]
    (C : ℝ → D →ₗ[ℝ] E) (hc : ∀ v, ContinuousAt (fun t => C t v) 0)
    (h₀ : Function.Surjective (C 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → Function.Surjective (C t) := by
  have hz : Module.finrank ℝ E ≤ Module.finrank ℝ (C 0).range := by
    rw [LinearMap.range_eq_top.mpr h₀, finrank_top]
  have h := eventually_finrank_range_ge_of_apply C hc (Module.finrank ℝ E) hz
  obtain ⟨δ, hδ, hw⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ, hδ, fun t ht => LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  exact le_antisymm (C t).range.finrank_le (hw (by simpa only [Real.dist_eq, sub_zero] using ht))

/-- The actual uniform lower norm bound on an operator path loses at most half
on a common interval. Specializing D to an adjoint gives a surjectivity floor. -/
theorem exists_lower_norm_interval {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : ℝ → X →L[ℝ] Y) (hc : ContinuousAt L 0) (κ : ℝ) (hκ : 0 < κ)
    (h₀ : ∀ x, κ * ‖x‖ ≤ ‖L 0 x‖) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ x, (κ/2) * ‖x‖ ≤ ‖L t x‖ := by
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), dist (L t) (L 0) < κ/2 :=
    Metric.tendsto_nhds.mp hc _ (half_pos hκ)
  obtain ⟨δ, hδ, hw⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨δ, hδ, fun t ht x => ?_⟩
  have hdiff : ‖L 0 - L t‖ ≤ κ/2 := by
    rw [← dist_eq_norm, dist_comm]
    exact (hw (by simpa only [Real.dist_eq, sub_zero] using ht)).le
  have hbounded : ‖L 0 x - L t x‖ ≤ κ/2 * ‖x‖ :=
    ((L 0 - L t).le_opNorm x).trans (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _))
  have htriangle := norm_le_norm_sub_add (L 0 x) (L t x)
  linarith [h₀ x]

/-- Quantitative adjoint lower bound for the very same compression path,
without taking a minimum over unit vectors of a possibly noninjective compression. -/
theorem exists_adjoint_floor_interval {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (C : ℝ → X →L[ℝ] Y) (hc : ContinuousAt C 0) (κ : ℝ) (hκ : 0 < κ)
    (h₀ : ∀ y, κ * ‖y‖ ≤ ‖(C 0).adjoint y‖) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ y, (κ/2) * ‖y‖ ≤ ‖(C t).adjoint y‖ := by
  apply exists_lower_norm_interval (fun t => (C t).adjoint) _ κ hκ h₀
  exact (ContinuousLinearMap.adjoint : (X →L[ℝ] Y) ≃ₗᵢ⋆[ℝ] (Y →L[ℝ] X)).continuous.continuousAt.comp hc

/-- At a nominated mark, one interval preserves both the ranks of the actual
coefficient operators and surjectivity of the compression made from their
original named rows. In particular this applies to the path realizing δC. -/
theorem exists_joint_compression_rank_interval {I W V : Type*} [Fintype I]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (P : I → ℝ → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] V)
    (row : I → W →ₗ[ℝ] ℝ) (r : I → EuclideanSpace ℝ (Fin 4))
    (hc : ∀ i v, ContinuousAt (fun t => P i t v) 0)
    (hr : ∀ i, 3 ≤ Module.finrank ℝ (P i 0).range)
    (h₀ : Function.Surjective (fun w => ∑ i, row i w • P i 0 (r i))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      (∀ i, 3 ≤ Module.finrank ℝ (P i t).range) ∧
      Function.Surjective (fun w => ∑ i, row i w • P i t (r i)) := by
  classical
  let C : ℝ → W →ₗ[ℝ] V := fun t => ∑ i, (row i).smulRight (P i t (r i))
  have hC (t : ℝ) (w : W) : C t w = ∑ i, row i w • P i t (r i) := by
    simp only [C, LinearMap.sum_apply, LinearMap.smulRight_apply]
  have hcont (w : W) : ContinuousAt (fun t => C t w) 0 := by
    simp only [hC]
    have aux (J : Finset I) : ContinuousAt (fun t => ∑ i ∈ J, row i w • P i t (r i)) 0 := by
      induction J using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuousAt_const
      | insert i J hi ih =>
        simp only [Finset.sum_insert hi]
        exact (continuousAt_const.smul (hc i (r i))).add ih
    exact aux Finset.univ
  have hC₀ : Function.Surjective (C 0) := by simpa only [Function.Surjective, hC] using h₀
  obtain ⟨a, ha, har⟩ := exists_common_rank_interval P (fun _ => 3) hc hr
  obtain ⟨b, hb, hbr⟩ := exists_surjective_interval_of_apply C hcont hC₀
  refine ⟨min a b, lt_min ha hb, fun t ht => ⟨har t (lt_of_lt_of_le ht (min_le_left _ _)), ?_⟩⟩
  simpa only [Function.Surjective, hC] using hbr t (lt_of_lt_of_le ht (min_le_right _ _))

#print axioms exists_joint_compression_rank_interval
#print axioms eventually_finrank_range_ge_of_apply
#print axioms exists_common_rank_interval
#print axioms coefficientSpherePath_rank_interval
#print axioms exists_surjective_interval_of_apply
#print axioms exists_lower_norm_interval
#print axioms exists_adjoint_floor_interval

end CriticalEmbedding.Stress
