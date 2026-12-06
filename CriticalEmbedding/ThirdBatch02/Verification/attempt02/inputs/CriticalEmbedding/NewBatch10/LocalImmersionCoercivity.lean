module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Local lower bound for a chord paired with its endpoint derivative -/

public section

namespace CriticalEmbedding.NewBatch10

open scoped NNReal Topology

/-- Near a point where the derivative is injective, the chord paired with the
derivative at its second endpoint controls the squared distance in the source. -/
theorem exists_local_chord_tangent_coercivity {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : E → F} {a : E}
    (hf : ContDiffAt ℝ 1 f a) (hinj : Function.Injective (fderiv ℝ f a)) :
    ∃ c : ℝ, 0 < c ∧ ∃ U ∈ 𝓝 a, ∀ x ∈ U, ∀ y ∈ U,
      c * ‖x - y‖ ^ 2 ≤ inner ℝ (f x - f y) ((fderiv ℝ f y) (x - y)) := by
  let A := fderiv ℝ f a
  obtain ⟨K, _, hK⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hinj
  obtain ⟨m, hm, hA⟩ :=
    (antilipschitzWith_iff_exists_mul_le_norm (f := A.toLinearMap)).mp ⟨K, hK⟩
  let δ : ℝ := m / 4
  have hδ : 0 < δ := div_pos hm (by norm_num)
  have hmδ : m = 4 * δ := by dsimp [δ]; ring
  let r : ℝ≥0 := ⟨δ, hδ.le⟩
  have hr : 0 < r := hδ
  obtain ⟨U, hU, happrox⟩ := (hf.hasStrictFDerivAt one_ne_zero).approximates_deriv_on_nhds
    (c := r) (Or.inr hr)
  let V := (fderiv ℝ f) ⁻¹' Metric.ball A δ
  have hV : V ∈ 𝓝 a :=
    (hf.continuousAt_fderiv one_ne_zero).preimage_mem_nhds (Metric.ball_mem_nhds A hδ)
  refine ⟨3 * δ ^ 2, mul_pos (by norm_num) (sq_pos_of_pos hδ), U ∩ V,
    Filter.inter_mem hU hV, ?_⟩
  intro x hx y hy
  let h := x - y
  let q := f x - f y
  let t := (fderiv ℝ f y) h
  have hchord : ‖q - A h‖ ≤ δ * ‖h‖ := happrox x hx.1 y hy.1
  have hop : ‖fderiv ℝ f y - A‖ ≤ δ := by
    have hball : fderiv ℝ f y ∈ Metric.ball A δ := hy.2
    simpa only [dist_eq_norm] using (Metric.mem_ball.mp hball).le
  have htangent : ‖t - A h‖ ≤ δ * ‖h‖ := calc
    ‖t - A h‖ = ‖(fderiv ℝ f y - A) h‖ := rfl
    _ ≤ ‖fderiv ℝ f y - A‖ * ‖h‖ := (fderiv ℝ f y - A).le_opNorm h
    _ ≤ _ := mul_le_mul_of_nonneg_right hop (norm_nonneg h)
  have herr : ‖t - q‖ ≤ 2 * δ * ‖h‖ := calc
    ‖t - q‖ ≤ ‖t - A h‖ + ‖A h - q‖ := by
      simpa only [dist_eq_norm] using dist_triangle t (A h) q
    _ = ‖t - A h‖ + ‖q - A h‖ := by rw [norm_sub_rev (A h) q]
    _ ≤ δ * ‖h‖ + δ * ‖h‖ := add_le_add htangent hchord
    _ = _ := by ring
  have hreverse : ‖A h‖ - ‖t‖ ≤ ‖t - A h‖ := by
    rw [norm_sub_rev t (A h)]
    exact norm_sub_norm_le (A h) t
  have hlow : 3 * δ * ‖h‖ ≤ ‖t‖ := calc
    3 * δ * ‖h‖ = m * ‖h‖ - δ * ‖h‖ := by rw [hmδ]; ring
    _ ≤ ‖A h‖ - ‖t - A h‖ := sub_le_sub (hA h) htangent
    _ ≤ ‖t‖ := by linarith only [hreverse]
  have hgap : δ * ‖h‖ ≤ ‖t‖ - 2 * δ * ‖h‖ := by linarith only [hlow]
  have hinner := (real_inner_le_norm (t - q) t).trans
    (mul_le_mul_of_nonneg_right herr (norm_nonneg t))
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hinner
  change 3 * δ ^ 2 * ‖h‖ ^ 2 ≤ inner ℝ q t
  calc
    3 * δ ^ 2 * ‖h‖ ^ 2 = (3 * δ * ‖h‖) * (δ * ‖h‖) := by ring
    _ ≤ ‖t‖ * (‖t‖ - 2 * δ * ‖h‖) :=
      mul_le_mul hlow hgap (mul_nonneg hδ.le (norm_nonneg h)) (norm_nonneg t)
    _ ≤ inner ℝ q t := by nlinarith only [hinner]

end CriticalEmbedding.NewBatch10

#print axioms CriticalEmbedding.NewBatch10.exists_local_chord_tangent_coercivity
