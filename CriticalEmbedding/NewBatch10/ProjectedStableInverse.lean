module

public import CriticalEmbedding.NewBatch10.TransverseComplement
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Explicit inverse on a transverse summand

Read the first component in the original stable trivialization. Its value is
unchanged by subtracting a vector on the distinguished line. On the orthogonal
hyperplane this gives the inverse of the projected left summand.
-/

@[expose] public section
noncomputable section

open Bundle Manifold
open scoped ContDiff

namespace CriticalEmbedding.NewBatch10

variable {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Subtracting the distinguished component leaves the original first coordinate unchanged. -/
theorem stableFst_projection (e : (W × ℝ) ≃L[ℝ] V) (u : V)
    (hline : ℝ ∙ u = ℝ ∙ (e (0, 1))) (v : V) :
    (e.symm (unitNormalProjection u v)).1 = (e.symm v).1 := by
  have hmem : u ∈ ℝ ∙ (e (0, 1)) := hline.le (Submodule.mem_span_singleton_self u)
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
  have hzero : (e.symm u).1 = 0 := by
    rw [← ht, e.symm.map_smul, e.symm_apply_apply]
    simp
  change (e.symm (v - inner ℝ u v • u)).1 = _
  simp [map_sub, map_smul, hzero]

theorem projectedStableEquiv_symm_apply (e : (W × ℝ) ≃L[ℝ] V) (u : V)
    (hu : ‖u‖ = 1) (hline : ℝ ∙ u = ℝ ∙ (e (0, 1))) (v : (ℝ ∙ u)ᗮ) :
    (projectedStableEquiv e.toLinearEquiv u hu hline).symm v = (e.symm (v : V)).1 := by
  let L := projectedStableEquiv e.toLinearEquiv u hu hline
  have h := congrArg (fun w : (ℝ ∙ u)ᗮ ↦ (e.symm (w : V)).1) (L.apply_symm_apply v)
  change (e.symm (unitNormalProjection u (e (L.symm v, 0)))).1 = (e.symm (v : V)).1 at h
  rw [stableFst_projection e u hline, e.symm_apply_apply] at h
  exact h

/-- The continuous linear equivalence on the actual normal fiber, with the
original splitting coordinate as its bounded inverse. -/
def projectedStableContinuousEquiv (e : (W × ℝ) ≃L[ℝ] V) (u : V)
    (hu : ‖u‖ = 1) (hline : ℝ ∙ u = ℝ ∙ (e (0, 1))) : W ≃L[ℝ] (ℝ ∙ u)ᗮ where
  toLinearEquiv := projectedStableEquiv e.toLinearEquiv u hu hline
  continuous_toFun := by
    exact ((unitNormalProjection u).continuous.comp
      (e.continuous.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))))).subtype_mk _
  continuous_invFun := by
    have hfun : ((projectedStableEquiv e.toLinearEquiv u hu hline).symm : (ℝ ∙ u)ᗮ → W) =
        fun v : (ℝ ∙ u)ᗮ ↦ (e.symm (v : V)).1 := funext (projectedStableEquiv_symm_apply e u hu hline)
    change Continuous ((projectedStableEquiv e.toLinearEquiv u hu hline).symm : (ℝ ∙ u)ᗮ → W)
    rw [hfun]
    exact continuous_fst.comp (e.symm.continuous.comp continuous_subtype_val)

@[simp] theorem projectedStableContinuousEquiv_apply (e : (W × ℝ) ≃L[ℝ] V) (u : V)
    (hu : ‖u‖ = 1) (hline : ℝ ∙ u = ℝ ∙ (e (0, 1))) (w : W) :
    (projectedStableContinuousEquiv e u hu hline w : V) = unitNormalProjection u (e (w, 0)) := rfl

@[simp] theorem projectedStableContinuousEquiv_symm_apply (e : (W × ℝ) ≃L[ℝ] V) (u : V)
    (hu : ‖u‖ = 1) (hline : ℝ ∙ u = ℝ ∙ (e (0, 1))) (v : (ℝ ∙ u)ᗮ) :
    (projectedStableContinuousEquiv e u hu hline).symm v = (e.symm (v : V)).1 :=
  projectedStableEquiv_symm_apply e u hu hline v

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A single smooth ambient evaluation extends every inverse on the moving
hyperplane. Smoothness of the forward stable trivialization suffices. -/
theorem contMDiff_projectedStableInverse_eval [CompleteSpace W]
    (e : M → (W × ℝ) ≃L[ℝ] V)
    (he : ContMDiff I 𝓘(ℝ, (W × ℝ) →L[ℝ] V) ∞ (fun x ↦ (e x).toContinuousLinearMap)) :
    ContMDiff (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, W) ∞ (fun z : M × V ↦ ((e z.1).symm z.2).1) := by
  have hinv : ContMDiff I 𝓘(ℝ, V →L[ℝ] (W × ℝ)) ∞
      (fun x ↦ (e x).symm.toContinuousLinearMap) := by
    intro x
    have hi := (contDiffAt_map_inverse (n := ∞) (e x)).contMDiffAt.comp x (he x)
    apply hi.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun y ↦ (ContinuousLinearMap.inverse_equiv (e y)).symm)
  exact (ContinuousLinearMap.fst ℝ W ℝ).contMDiff.comp
    ((hinv.comp contMDiff_fst).clm_apply contMDiff_snd)

end CriticalEmbedding.NewBatch10
