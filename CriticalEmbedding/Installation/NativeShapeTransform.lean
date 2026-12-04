import CriticalEmbedding.Installation.NativeJets
import CriticalEmbedding.Installation.NativeNaturality
import GlobalEmbedding.Paper.TrueSecondFormChart

/-!
# Transport of the projected native Hessian in both tangent slots

For a tangent vector expressed by the original chart differential, the
projected Hessian of the centered native map is the radius times the physical
second form. The differential of the rescaled coordinate map divides each
tangent input by that radius. With both native inputs, multiplying the output
by the radius recovers the original normal-valued second form.
-/

noncomputable section

open Bundle Manifold GlobalEmbedding.Paper
open scoped ContDiff

namespace CriticalEmbedding.Installation

open PolarGap

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

/-- Ambient value of the true orthogonal projection of a coordinate Hessian
on two specified coordinate directions. -/
def nativeProjectedHessian (f : E n → E N) (y a b : E n) : E N :=
  (firstJetNormal (fderiv ℝ f y)).starProjection (fderiv ℝ (fderiv ℝ f) y a b)

private theorem nativeProjectedHessian_smul (f : E n → E N) (y a b : E n) (r : ℝ) :
    nativeProjectedHessian f y (r • a) (r • b) = r • r • nativeProjectedHessian f y a b := by
  simp [nativeProjectedHessian]

/-- The ordinary twice-iterated derivative of the actual centered map gains
one power of its radius. Both directions are held fixed. -/
theorem native_hessian_apply (f : E n → E N) (c : E n) (s : {r : ℝ // 0 < r})
    (y a b : E n) (hf : ContDiffAt ℝ 2 f (c + (s : ℝ) • y)) :
    fderiv ℝ (fderiv ℝ (nativePosition f c s)) y a b =
      (s : ℝ) • fderiv ℝ (fderiv ℝ f) (c + (s : ℝ) • y) a b := by
  let m : Fin 2 → E n := ![a, b]
  have h := congrArg (fun B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E n) (E N) => B m)
    (iteratedFDeriv_nativePosition_succ f c s 1 y hf)
  simpa [iteratedFDeriv_two_apply, m] using h

/-- Actual derivative of the rescaled source coordinates. This applies to
both tangent slots of the projected native Hessian. -/
theorem mvfderiv_native_chart_coordinates (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M) (x : M) (hx : x ∈ e.source)
    (c : E n) (s : {r : ℝ // 0 < r}) :
    mvfderiv 𝓘(ℝ, E n) (fun p : M => (s : ℝ)⁻¹ • (e p - c)) x =
      (s : ℝ)⁻¹ • mvfderiv 𝓘(ℝ, E n) (e : M → E n) x := by
  have he' := (contMDiffAt_of_mem_maximalAtlas he hx).mdifferentiableAt (by simp)
  have hsub : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) (fun p : M => e p - c) x :=
    he'.sub (mdifferentiableAt_const (c := c))
  rw [mvfderiv_fun_smul (mdifferentiableAt_const (c := (s : ℝ)⁻¹)) hsub,
    mvfderiv_fun_sub he' (mdifferentiableAt_const (c := c)), mvfderiv_const, mvfderiv_const]
  simp

variable [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]

private theorem physical_projected_hessian (F : M → E N)
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (x : M) (hx : x ∈ e.source) (v w : TangentSpace 𝓘(ℝ, E n) x) :
    (normalSpace (I := 𝓘(ℝ, E n)) F x).starProjection
      (fderiv ℝ (fderiv ℝ (F ∘ (e.symm : E n → M))) (e x)
        (mvfderiv 𝓘(ℝ, E n) (e : M → E n) x v) (mvfderiv 𝓘(ℝ, E n) (e : M → E n) x w)) =
      (trueSecondForm F hF x (symmetricSquareProduct (TangentSpace 𝓘(ℝ, E n) x) v w) : E N) := by
  have he2 : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) 2 M :=
    IsManifold.maximalAtlas_subset_of_le (by norm_num) he
  have h := trueSecondForm_chart F hF x e he2 hx v w
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id] at h
  exact congrArg Subtype.val h

/-- When both tangent vectors are pushed by the original chart, the ambient
projected native Hessian is the radius times the actual second form. -/
theorem nativeProjectedHessian_chart_tangents (F : M → E N)
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (x : M) (hx : x ∈ e.source) (c : E n) (s : {r : ℝ // 0 < r}) (y : E n)
    (hy : c + (s : ℝ) • y = e x) (v w : TangentSpace 𝓘(ℝ, E n) x) :
    nativeProjectedHessian (nativePosition (F ∘ (e.symm : E n → M)) c s) y
      (mvfderiv 𝓘(ℝ, E n) (e : M → E n) x v) (mvfderiv 𝓘(ℝ, E n) (e : M → E n) x w) =
      (s : ℝ) • (trueSecondForm F hF x (symmetricSquareProduct (TangentSpace 𝓘(ℝ, E n) x) v w) : E N) := by
  let z := c + (s : ℝ) • y
  have hz : z ∈ e.target := by simpa only [z, hy] using e.map_source hx
  have hphys : e.symm z = x := (congrArg e.symm hy).trans (e.left_inv hx)
  have hreg : ContDiffAt ℝ 2 (F ∘ (e.symm : E n → M)) z :=
    (((hF _).comp z (contMDiffAt_symm_of_mem_maximalAtlas he hz)).contDiffAt).of_le (by norm_num)
  have hn := native_firstJetNormal_eq F e he c s y hz ((hF _).mdifferentiableAt (by simp))
  have hp := congrArg (fun K : Submodule ℝ (E N) => K.starProjection) (hn.trans (congrArg
    (normalSpace (I := 𝓘(ℝ, E n)) F) hphys))
  unfold nativeProjectedHessian
  rw [hp, native_hessian_apply _ c s y _ _ hreg, hy, map_smul, physical_projected_hessian F hF e he x hx]

/-- With both actual rescaled coordinate differentials as inputs, the
physical second form is the radius times the projected native Hessian. -/
theorem nativeProjectedHessian_rescaled_tangents (F : M → E N)
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (x : M) (hx : x ∈ e.source) (c : E n) (s : {r : ℝ // 0 < r}) (y : E n)
    (hy : c + (s : ℝ) • y = e x) (v w : TangentSpace 𝓘(ℝ, E n) x) :
    let T := mvfderiv 𝓘(ℝ, E n) (fun p : M => (s : ℝ)⁻¹ • (e p - c)) x
    (s : ℝ) • nativeProjectedHessian (nativePosition (F ∘ (e.symm : E n → M)) c s) y (T v) (T w) =
      (trueSecondForm F hF x (symmetricSquareProduct (TangentSpace 𝓘(ℝ, E n) x) v w) : E N) := by
  dsimp only
  rw [mvfderiv_native_chart_coordinates e he x hx c s]
  simp only [smul_apply, nativeProjectedHessian_smul,
    nativeProjectedHessian_chart_tangents F hF e he x hx c s y hy, smul_smul,
    inv_mul_cancel₀ s.property.ne', mul_inv_cancel₀ s.property.ne', one_smul]

/-- Two native charts recover the identical physical second form when each
uses its own rescaled tangent slots and its own radius. -/
theorem nativeProjectedHessian_eq_on_overlap (F : M → E N)
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
    (e d : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (x : M) (hxe : x ∈ e.source) (hxd : x ∈ d.source)
    (c b : E n) (s t : {r : ℝ // 0 < r}) (y z : E n)
    (hy : c + (s : ℝ) • y = e x) (hz : b + (t : ℝ) • z = d x)
    (v w : TangentSpace 𝓘(ℝ, E n) x) :
    let T := mvfderiv 𝓘(ℝ, E n) (fun p : M => (s : ℝ)⁻¹ • (e p - c)) x
    let S := mvfderiv 𝓘(ℝ, E n) (fun p : M => (t : ℝ)⁻¹ • (d p - b)) x
    (s : ℝ) • nativeProjectedHessian (nativePosition (F ∘ (e.symm : E n → M)) c s) y (T v) (T w) =
      (t : ℝ) • nativeProjectedHessian (nativePosition (F ∘ (d.symm : E n → M)) b t) z (S v) (S w) :=
  (nativeProjectedHessian_rescaled_tangents F hF e he x hxe c s y hy v w).trans
    (nativeProjectedHessian_rescaled_tangents F hF d hd x hxd b t z hz v w).symm

#print axioms native_hessian_apply
#print axioms mvfderiv_native_chart_coordinates
#print axioms nativeProjectedHessian_chart_tangents
#print axioms nativeProjectedHessian_rescaled_tangents
#print axioms nativeProjectedHessian_eq_on_overlap

end CriticalEmbedding.Installation
