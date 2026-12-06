module

public import CriticalEmbedding.NewBatch10.LocalImmersionCoercivity
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-! # Separation after displacements in the two endpoint normal spaces -/

public section

namespace CriticalEmbedding.ThirdBatch02

open scoped Topology

/-- On one sheet of a C² immersion, a small normal displacement at the first
endpoint preserves a uniform chord lower bound after any normal displacement
at the second endpoint. Both normal spaces belong to the given map. -/
theorem exists_local_normal_offset_chord_lower {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : E → F} {a : E}
    (hf : ContDiffAt ℝ 2 f a) (hinj : Function.Injective (fderiv ℝ f a)) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∃ U ∈ 𝓝 a,
      ∀ x ∈ U, ∀ y ∈ U, ∀ v w : F,
        v ∈ (LinearMap.range (fderiv ℝ f x).toLinearMap)ᗮ →
        w ∈ (LinearMap.range (fderiv ℝ f y).toLinearMap)ᗮ →
        ‖v‖ ≤ r → c * ‖x - y‖ ≤ ‖(f x + v) - (f y + w)‖ := by
  have hf₁ : ContDiffAt ℝ 1 f a := hf.of_le one_le_two
  have hDf : ContDiffAt ℝ 1 (fderiv ℝ f) a := hf.fderiv_right le_rfl
  obtain ⟨k, hk, S, hS, hchord⟩ :=
    NewBatch10.exists_local_chord_tangent_coercivity hf₁ hinj
  obtain ⟨L, V, hV, hLip⟩ := hDf.exists_lipschitzOnWith
  let B : ℝ := ‖fderiv ℝ f a‖ + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  let W := {y | ‖fderiv ℝ f y‖ < B}
  have hW : W ∈ 𝓝 a :=
    hDf.continuousAt.norm.eventually_lt_const (by dsimp only [B]; linarith)
  have hL₁ : 0 < (L : ℝ) + 1 := by positivity
  let r : ℝ := (k / 2) / ((L : ℝ) + 1)
  have hr : 0 < r := div_pos (half_pos hk) hL₁
  have hrL : r * (L : ℝ) ≤ k / 2 := calc
    r * (L : ℝ) ≤ r * ((L : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hr.le
    _ = k / 2 := div_mul_cancel₀ _ hL₁.ne'
  refine ⟨r, (k / 2) / B, hr, div_pos (half_pos hk) hB, (S ∩ V) ∩ W,
    Filter.inter_mem (Filter.inter_mem hS hV) hW, ?_⟩
  intro x hx y hy v w hv hw hvsize
  let h := x - y
  let t := (fderiv ℝ f y) h
  let z := (f x + v) - (f y + w)
  have hvx : inner ℝ v ((fderiv ℝ f x) h) = 0 :=
    Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ h) hv
  have hwy : inner ℝ w t = 0 :=
    Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ h) hw
  have hdif : ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ (L : ℝ) * ‖h‖ := by
    simpa only [h, norm_sub_rev y x] using
      (lipschitzOnWith_iff_norm_sub_le.mp hLip y hy.1.2 x hx.1.2)
  have htan : ‖(fderiv ℝ f y - fderiv ℝ f x) h‖ ≤ (L : ℝ) * ‖h‖ * ‖h‖ :=
    ((fderiv ℝ f y - fderiv ℝ f x).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right hdif (norm_nonneg _))
  have hchange : inner ℝ v t = inner ℝ v ((fderiv ℝ f y - fderiv ℝ f x) h) := by
    change inner ℝ v t = inner ℝ v (t - (fderiv ℝ f x) h)
    rw [inner_sub_right, hvx, sub_zero]
  have hprice : |inner ℝ v t| ≤ (k / 2) * ‖h‖ ^ 2 := calc
    |inner ℝ v t| = |inner ℝ v ((fderiv ℝ f y - fderiv ℝ f x) h)| := by rw [hchange]
    _ ≤ ‖v‖ * ‖(fderiv ℝ f y - fderiv ℝ f x) h‖ := abs_real_inner_le_norm _ _
    _ ≤ r * ((L : ℝ) * ‖h‖ * ‖h‖) := mul_le_mul hvsize htan (norm_nonneg _) hr.le
    _ = (r * (L : ℝ)) * ‖h‖ ^ 2 := by ring
    _ ≤ (k / 2) * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right hrL (sq_nonneg _)
  have hpair : inner ℝ z t = inner ℝ (f x - f y) t + inner ℝ v t := by
    simp only [z, inner_sub_left, inner_add_left, hwy]
    ring
  have hbase : k * ‖h‖ ^ 2 ≤ inner ℝ (f x - f y) t := hchord x hx.1.1 y hy.1.1
  have hlower : (k / 2) * ‖h‖ ^ 2 ≤ inner ℝ z t := by
    rw [hpair]
    linarith only [hbase, (abs_le.mp hprice).1]
  have hDfB : ‖fderiv ℝ f y‖ < B := hy.2
  have ht : ‖t‖ ≤ B * ‖h‖ :=
    ((fderiv ℝ f y).le_opNorm h).trans (mul_le_mul_of_nonneg_right hDfB.le (norm_nonneg _))
  have hboth := (hlower.trans (real_inner_le_norm z t)).trans
    (mul_le_mul_of_nonneg_left ht (norm_nonneg z))
  change (k / 2) / B * ‖h‖ ≤ ‖z‖
  by_cases hh : h = 0
  · simp [hh]
  · have hbaseDist : 0 < ‖h‖ := norm_pos_iff.mpr hh
    rw [div_mul_eq_mul_div, div_le_iff₀ hB]
    apply le_of_mul_le_mul_right _ hbaseDist
    calc
      k / 2 * ‖h‖ * ‖h‖ = k / 2 * ‖h‖ ^ 2 := by ring
      _ ≤ ‖z‖ * (B * ‖h‖) := hboth
      _ = ‖z‖ * B * ‖h‖ := by ring

end CriticalEmbedding.ThirdBatch02

#print axioms CriticalEmbedding.ThirdBatch02.exists_local_normal_offset_chord_lower
