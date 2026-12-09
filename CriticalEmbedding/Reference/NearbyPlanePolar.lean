import CriticalEmbedding.Foundations.Target
import CriticalEmbedding.NewBatch10.LocalImmersionCoercivity
import GlobalEmbedding.Paper.SmoothImmersionNormalProjection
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

open Manifold
open scoped ContDiff

/-- On one symmetric neighborhood of the diagonal, every normal push-off
meets its original sheet only at an unchanged point. The neighborhood depends
only on the immersion and works for every normal vector at every base point. -/
theorem exists_open_diagonal_normal_intersection {n N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (f : M → E N) (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E N) f x)) :
    ∃ U : Set (M × M), IsOpen U ∧ Set.diagonal M ⊆ U ∧
      (∀ x y : M, (x, y) ∈ U ↔ (y, x) ∈ U) ∧
      ∀ x y : M, (x, y) ∈ U → ∀ v ∈ GlobalEmbedding.Paper.normalSpace
        (I := 𝓘(ℝ, E n)) f x, f y = f x + v ↔ y = x ∧ v = 0 := by
  let I := 𝓘(ℝ, E n)
  let J := 𝓘(ℝ, E N)
  let ν (x : M) := GlobalEmbedding.Paper.normalSpace (I := I) f x
  let Q (x : M) : E N →L[ℝ] E N := ContinuousLinearMap.id ℝ (E N) - (ν x).starProjection
  have hQ : ContMDiff I 𝓘(ℝ, E N →L[ℝ] E N) ∞ Q :=
    contMDiff_const.sub (GlobalEmbedding.Paper.smooth_immersion_normal_projection f hf hinj)
  let G (xy : M × M) := Q xy.1 (f xy.2)
  have hG : ContMDiff (I.prod I) J ∞ G :=
    (hQ.comp contMDiff_fst).clm_apply (hf.comp contMDiff_snd)
  have hslice (x : M) : Function.Injective (mvfderiv I (fun y : M ↦ G (x, y)) x) := by
    change Function.Injective (mfderiv I J ((Q x) ∘ f) x)
    rw [mfderiv_comp x (Q x).differentiableAt.mdifferentiableAt (hf.mdifferentiableAt (by simp)),
      (Q x).mfderiv_eq]
    let df : TangentSpace I x →L[ℝ] E N := mfderiv I J f x
    have hfix (v : TangentSpace I x) : Q x (df v) = df v := by
      change df v - (ν x).starProjection (df v) = df v
      have hz : (ν x).starProjection (df v) = 0 := by
        apply (ν x).starProjection_apply_eq_zero_iff.mpr
        change df v ∈ (df.toLinearMap.range)ᗮᗮ
        exact df.toLinearMap.range.le_orthogonal_orthogonal ⟨v, rfl⟩
      rw [hz, sub_zero]
    intro u v huv
    apply hinj x
    exact (hfix u).symm.trans (huv.trans (hfix v))
  obtain ⟨U, hU, hdiag, hsymm, hiso⟩ :=
    NewBatch10.exists_open_diagonal_fiber_isolation G hG hslice
  refine ⟨U, hU, hdiag, hsymm, fun x y hxy v hv ↦ ⟨?_, ?_⟩⟩
  · intro heq
    have hQv : Q x v = 0 := by
      change v - (ν x).starProjection v = 0
      rw [Submodule.starProjection_eq_self_iff.mpr hv, sub_self]
    have hyx := hiso x y hxy (by
      change Q x (f y) = Q x (f x)
      rw [heq, map_add, hQv, add_zero])
    subst y
    exact ⟨rfl, (add_left_cancel ((add_zero (f x)).trans heq)).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact (add_zero _).symm

/-- The difference between the original sheet and a normal push-off is a
submersion at a diagonal intersection where the normal section is transverse.
Varying the second point spans the tangent space. Varying both points along
the diagonal gives the negative section derivative and spans the normal space. -/
theorem normal_pushoff_mvfderiv_surjective_on_diagonal {n N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (f s : M → E N) (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ f)
    (hs : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ s) (x : M)
    (htrans : (mvfderiv 𝓘(ℝ, E n) s x).toLinearMap.range =
      GlobalEmbedding.Paper.normalSpace (I := 𝓘(ℝ, E n)) f x) :
    Function.Surjective (mvfderiv ((𝓘(ℝ, E n)).prod 𝓘(ℝ, E n))
      (fun xy : M × M ↦ f xy.2 - (f xy.1 + s xy.1)) (x, x)) := by
  let I := 𝓘(ℝ, E n)
  let J := 𝓘(ℝ, E N)
  let G (xy : M × M) := f xy.2 - (f xy.1 + s xy.1)
  have hG : ContMDiff (I.prod I) J ∞ G :=
    (hf.comp contMDiff_snd).sub ((hf.add hs).comp contMDiff_fst)
  let D := mvfderiv (I.prod I) G (x, x)
  let df := mvfderiv I f x
  let ds := mvfderiv I s x
  let j (y : M) := (x, y)
  let δ (y : M) := (y, y)
  have hj : ContMDiff I (I.prod I) ∞ j := contMDiff_const.prodMk contMDiff_id
  have hδ : ContMDiff I (I.prod I) ∞ δ := contMDiff_id.prodMk contMDiff_id
  have htan : D.comp (mfderiv I (I.prod I) j x) = df := by
    change (mvfderiv (I.prod I) G (j x)).comp (mfderiv I (I.prod I) j x) = df
    rw [← mvfderiv_comp x (hG.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))]
    change mvfderiv I (f - (fun _ ↦ f x + s x)) x = df
    rw [mvfderiv_sub (hf.mdifferentiableAt (by simp)) mdifferentiableAt_const, mvfderiv_const]
    exact sub_zero df
  have hnorm : D.comp (mfderiv I (I.prod I) δ x) = -ds := by
    change (mvfderiv (I.prod I) G (δ x)).comp (mfderiv I (I.prod I) δ x) = -ds
    rw [← mvfderiv_comp x (hG.mdifferentiableAt (by simp)) (hδ.mdifferentiableAt (by simp))]
    have he : G ∘ δ = -s := by
      funext y
      change f y - (f y + s y) = -s y
      rw [sub_add_eq_sub_sub, sub_self, zero_sub]
    rw [he, mvfderiv_neg]
  intro v
  obtain ⟨a, ⟨u, hu⟩, b, hb, hab⟩ := df.toLinearMap.range.exists_add_mem_mem_orthogonal v
  change b ∈ GlobalEmbedding.Paper.normalSpace (I := I) f x at hb
  rw [← htrans] at hb
  obtain ⟨w, hw⟩ := hb
  refine ⟨mfderiv I (I.prod I) j x u - mfderiv I (I.prod I) δ x w, ?_⟩
  change D (_ - _) = v
  calc
    _ = df u - (-ds w) := by
      rw [map_sub]
      exact congrArg₂ (· - ·) (DFunLike.congr_fun htan u) (DFunLike.congr_fun hnorm w)
    _ = a + b := by rw [sub_neg_eq_add, show df u = a from hu, show ds w = b from hw]
    _ = v := hab.symm

end CriticalEmbedding.Reference
