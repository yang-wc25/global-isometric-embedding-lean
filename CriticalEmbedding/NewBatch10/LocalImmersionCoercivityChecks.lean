import CriticalEmbedding.NewBatch10.LocalImmersionCoercivity
import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-! # Exclusion of nonzero chords normal to the derivative at their second endpoint -/

set_option pp.deepTerms true

open scoped Topology

#check @CriticalEmbedding.NewBatch10.exists_local_chord_tangent_coercivity
#print axioms CriticalEmbedding.NewBatch10.exists_local_chord_tangent_coercivity

example {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : E → F} {a : E}
    (hf : ContDiffAt ℝ 1 f a) (hinj : Function.Injective (fderiv ℝ f a)) :
    ∃ U ∈ 𝓝 a, ∀ x ∈ U, ∀ y ∈ U,
      f x - f y ∈ (LinearMap.range (fderiv ℝ f y).toLinearMap)ᗮ → x = y := by
  obtain ⟨c, hc, U, hU, hbound⟩ :=
    CriticalEmbedding.NewBatch10.exists_local_chord_tangent_coercivity hf hinj
  refine ⟨U, hU, ?_⟩
  intro x hx y hy hnormal
  have hrange : (fderiv ℝ f y) (x - y) ∈ LinearMap.range (fderiv ℝ f y).toLinearMap :=
    LinearMap.mem_range_self (fderiv ℝ f y).toLinearMap (x - y)
  have hzero : inner ℝ (f x - f y) ((fderiv ℝ f y) (x - y)) = 0 :=
    Submodule.inner_left_of_mem_orthogonal hrange hnormal
  have hle := hbound x hx y hy
  rw [hzero] at hle
  by_contra hxy
  exact (not_lt_of_ge hle) (mul_pos hc (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) 2))
