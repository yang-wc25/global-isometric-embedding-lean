import Round2.GaugeProduct
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Span.Basic

/-! # Range of the derivative of an operator family evaluated on its fiber -/

namespace CriticalEmbedding.NewBatch10

open Filter
open scoped Topology

/-- If `L` annihilates `A` near `x` and `A x` fills the kernel of `L x`,
the derivative of the evaluation map has range equal to the pullback of the
derivative range obtained by varying `L` at the fixed vector `A x w`. -/
theorem range_fderiv_clm_apply_eq_comap {X W V Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : X → W →L[ℝ] V) (L : X → V →L[ℝ] Z) (x : X) (w : W)
    (hA : DifferentiableAt ℝ A x) (hL : DifferentiableAt ℝ L x)
    (hann : ∀ᶠ y in 𝓝 x, (L y).comp (A y) = 0)
    (hker : (L x).toLinearMap.ker ≤ (A x).toLinearMap.range) :
    (fderiv ℝ (fun p : X × W ↦ A p.1 p.2) (x, w)).toLinearMap.range =
      ((fderiv ℝ (fun y : X ↦ L y (A x w)) x).toLinearMap.range).comap (L x).toLinearMap := by
  let DG := fderiv ℝ (fun p : X × W ↦ A p.1 p.2) (x, w)
  let DS := fderiv ℝ (fun y : X ↦ L y (A x w)) x
  have hG (h : X) (k : W) : DG (h, k) = A x k + (fderiv ℝ A x h) w := by
    have hfirst : HasFDerivAt (fun p : X × W ↦ A p.1)
        ((fderiv ℝ A x).comp (ContinuousLinearMap.fst ℝ X W)) (x, w) :=
      HasFDerivAt.comp (f := @Prod.fst X W) (g := A) (x, w) hA.hasFDerivAt
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, w)))
    have hg := hfirst.clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, w)))
    exact DFunLike.congr_fun hg.fderiv (h, k)
  have hS (h : X) : DS h = (fderiv ℝ L x h) (A x w) := by
    have hs := hL.hasFDerivAt.clm_apply (hasFDerivAt_const (A x w) x)
    have he : DS = (fderiv ℝ L x).flip (A x w) := by
      simpa only [ContinuousLinearMap.comp_zero, zero_add] using hs.fderiv
    exact DFunLike.congr_fun he h
  have hzero (k : W) : L x (A x k) = 0 := DFunLike.congr_fun hann.self_of_nhds k
  have hincident (h : X) (k : W) : L x (DG (h, k)) = -DS h := by
    have hc := DFunLike.congr_fun
      (GlobalEmbedding.Upgrade.fderiv_normal_tangent_constraint L A x hL hA hann h) w
    change (fderiv ℝ L x h) (A x w) = -(L x ((fderiv ℝ A x h) w)) at hc
    rw [hG, map_add, hzero, zero_add, hS, hc, neg_neg]
  have hvertical : (A x).toLinearMap.range ≤ DG.toLinearMap.range := by
    rintro _ ⟨k, rfl⟩
    refine ⟨(0, k), ?_⟩
    change DG (0, k) = A x k
    simpa using hG 0 k
  have hmap : DG.toLinearMap.range.map (L x).toLinearMap = DS.toLinearMap.range := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨⟨h, k⟩, rfl⟩, rfl⟩
      refine ⟨-h, ?_⟩
      change DS (-h) = L x (DG (h, k))
      rw [map_neg, hincident]
    · rintro _ ⟨h, rfl⟩
      refine ⟨DG (-h, 0), ⟨(-h, 0), rfl⟩, ?_⟩
      change L x (DG (-h, 0)) = DS h
      rw [hincident, map_neg, neg_neg]
  exact (Submodule.comap_map_eq_self (hker.trans hvertical)).symm.trans
    (congrArg (fun S : Submodule ℝ Z ↦ S.comap (L x).toLinearMap) hmap)

end CriticalEmbedding.NewBatch10

#print axioms CriticalEmbedding.NewBatch10.range_fderiv_clm_apply_eq_comap
