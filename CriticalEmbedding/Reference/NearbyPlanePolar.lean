import CriticalEmbedding.Foundations.Target
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith

/-! # Transport between nearby normal planes

TeX 323–325 uses the polar of the restricted orthogonal projection. The gap
condition is checked on the two actual ambient orthogonal projections.
-/

noncomputable section
namespace CriticalEmbedding.Reference

variable {m : ℕ}

/-- Orthogonal projection from the actual source plane into the target. -/
def planeProjection (S T : Submodule ℝ (E m)) : S →L[ℝ] T :=
  T.orthogonalProjectionOnto.comp S.subtypeL

theorem nearby_planeProjection_lower (S T : Submodule ℝ (E m)) (v : S) :
    (1 - ‖S.starProjection - T.starProjection‖) * ‖v‖ ≤ ‖planeProjection S T v‖ := by
  have h := (S.starProjection - T.starProjection).le_opNorm (v : E m)
  rw [ContinuousLinearMap.sub_apply, S.starProjection_eq_self_iff.mpr v.property] at h
  have hd := norm_sub_norm_le (v : E m) (T.starProjection (v : E m))
  change (1 - ‖S.starProjection - T.starProjection‖) * ‖(v:E m)‖ ≤ ‖T.starProjection (v:E m)‖
  linarith

theorem nearby_planeProjection_injective (S T : Submodule ℝ (E m))
    (h : ‖S.starProjection - T.starProjection‖ < 1) : Function.Injective (planeProjection S T) := by
  intro v w he
  have hz : planeProjection S T (v-w) = 0 := by rw [map_sub,he,sub_self]
  have hl := nearby_planeProjection_lower S T (v-w)
  rw [hz,norm_zero] at hl
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact le_antisymm (nonpos_of_mul_nonpos_right hl (sub_pos.mpr h)) (norm_nonneg _)

/-- Ambient-valued form for successive projections of ambient columns. -/
theorem nearby_starProjection_injective_on_plane (S T : Submodule ℝ (E m))
    (h : ‖T.starProjection - S.starProjection‖ < 1) :
    Function.Injective (fun v : S => T.starProjection (v : E m)) := by
  intro v w he
  apply nearby_planeProjection_injective S T (by rwa [norm_sub_rev])
  exact Subtype.ext he

/-- Applying the same estimate in both directions forces equal rank and
surjectivity, without separately assuming the dimensions match. -/
theorem nearby_planeProjection_bijective (S T : Submodule ℝ (E m))
    (h : ‖S.starProjection - T.starProjection‖ < 1) : Function.Bijective (planeProjection S T) := by
  have hST := nearby_planeProjection_injective S T h
  have hTS := nearby_planeProjection_injective T S (by rwa [norm_sub_rev])
  have hd : Module.finrank ℝ S = Module.finrank ℝ T := le_antisymm
    (LinearMap.finrank_le_finrank_of_injective (f := (planeProjection S T).toLinearMap) hST)
    (LinearMap.finrank_le_finrank_of_injective (f := (planeProjection T S).toLinearMap) hTS)
  exact ⟨hST,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := (planeProjection S T).toLinearMap)).mp hST⟩

end CriticalEmbedding.Reference
