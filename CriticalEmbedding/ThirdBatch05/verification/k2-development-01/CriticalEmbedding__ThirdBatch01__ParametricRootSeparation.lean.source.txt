module

public import CriticalEmbedding.ThirdBatch05.UniformMarkSeparation
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Separation of two marks at a common parameter

At line 1513 of the prescribed-metric manuscript, two distinct roots at
the same parameter may converge to a single mark. A uniform lower bound
for vertical chords excludes this collision at a regular mark. -/

public section

namespace CriticalEmbedding.ThirdBatch01

open Filter
open scoped Topology

variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An injective vertical derivative gives one lower chord bound for all
nearby parameters and all pairs of nearby marks at the same parameter. -/
theorem exists_uniform_vertical_chord_lower (f : P × E → F) (p : P) (x : E)
    (hf : ContDiffAt ℝ 1 f (p, x))
    (hi : Function.Injective (fderiv ℝ (fun y : E ↦ f (p, y)) x)) :
    ∃ c : ℝ, 0 < c ∧ ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 x,
      ∀ a ∈ U, ∀ y ∈ V, ∀ z ∈ V, c * ‖y - z‖ ≤ ‖f (a, y) - f (a, z)‖ := by
  let L := fderiv ℝ f (p, x)
  let A := fderiv ℝ (fun y : E ↦ f (p, y)) x
  have hstrict : HasStrictFDerivAt f L (p, x) := hf.hasStrictFDerivAt one_ne_zero
  have hpartial : A = L.comp (ContinuousLinearMap.inr ℝ P E) :=
    (hstrict.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) p x)).fderiv
  have hvertical (v : E) : L (0, v) = A v :=
    (DFunLike.congr_fun hpartial v).symm
  obtain ⟨K, _, hK⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hi
  obtain ⟨m, hm, hlower⟩ :=
    (antilipschitzWith_iff_exists_mul_le_norm (f := A.toLinearMap)).mp ⟨K, hK⟩
  refine ⟨m / 2, half_pos hm, ?_⟩
  apply CriticalEmbedding.ThirdBatch05.exists_uniform_mark_chord_lower_of_bound hstrict hm
  intro v
  rw [hvertical]
  exact hlower v

/-- If distinct marks with identical readings at a common parameter converge
to one mark, the vertical derivative there is noninjective. The parameter
and each mark may approach their limits through any nontrivial filter. -/
theorem not_injective_vertical_fderiv_of_coalescing_collisions
    {ι : Type*} {l : Filter ι} [l.NeBot]
    (f : P × E → F) (p : P) (x : E) (hf : ContDiffAt ℝ 1 f (p, x))
    (a : ι → P) (y z : ι → E) (ha : Tendsto a l (𝓝 p))
    (hy : Tendsto y l (𝓝 x)) (hz : Tendsto z l (𝓝 x))
    (hsep : ∀ᶠ i in l, y i ≠ z i)
    (heq : ∀ᶠ i in l, f (a i, y i) = f (a i, z i)) :
    ¬ Function.Injective (fderiv ℝ (fun v : E ↦ f (p, v)) x) := by
  intro hi
  obtain ⟨c, hc, U, hU, V, hV, hchord⟩ := exists_uniform_vertical_chord_lower f p x hf hi
  have hfalse : ∀ᶠ _i in l, False := by
    filter_upwards [ha hU, hy hV, hz hV, hsep, heq] with i hai hyi hzi hne hequal
    have hbound := hchord (a i) hai (y i) hyi (z i) hzi
    rw [hequal, sub_self, norm_zero] at hbound
    exact (not_lt_of_ge hbound) (mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  exact hfalse.exists.elim fun _ h ↦ h

end CriticalEmbedding.ThirdBatch01
