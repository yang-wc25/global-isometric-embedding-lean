import CriticalEmbedding.Installation.Bridges
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The original metric residual in the installed native chart

For the fixed baseline in TeX 2291–2303, scaling the coordinate argument by
a positive radius and dividing the displacement by that radius preserves the
first derivative. The metric and the installed map are fixed throughout.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff

namespace CriticalEmbedding.Installation

/-- The first derivative of the centered native position uses the original
differential at the corresponding physical point. -/
theorem fderiv_nativePosition
    {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (c : X) (s : {r : ℝ // 0 < r}) (y : X)
    (hf : DifferentiableAt ℝ f (c + (s : ℝ) • y)) :
    fderiv ℝ (nativePosition f c s) y = fderiv ℝ f (c + (s : ℝ) • y) := by
  have ha : HasFDerivAt (fun x : X => c + (s : ℝ) • x)
      ((s : ℝ) • ContinuousLinearMap.id ℝ X) y :=
    ((hasFDerivAt_id y).const_smul (s : ℝ)).const_add c
  have h := (((hf.hasFDerivAt.comp y ha).sub_const (f c)).const_smul (s : ℝ)⁻¹).fderiv
  change fderiv ℝ (nativePosition f c s) y = _ at h
  rw [h]
  ext v
  simp [smul_smul, ne_of_gt s.property]

/-- The Gram of the native chart derivative is the original manifold Gram on
both inverse-chart tangent vectors. This identity holds in any Euclidean
target dimension and does not require prescribing a metric. -/
theorem native_inducedMetric_apply
    {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M]
    (F : M → E N)
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (y : E n)
    (hy : c + (s : ℝ) • y ∈ e.target) (v w : E n) :
    let z := c + (s : ℝ) • y
    let D := (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
    let DF := fderiv ℝ (nativePosition (F ∘ (e.symm : E n → M)) c s) y
    inner ℝ (DF v) (DF w) =
      GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) F (e.symm z) (D v) (D w) := by
  let z := c + (s : ℝ) • y
  let D := (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) z).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
  have hInv := (contMDiffAt_symm_of_mem_maximalAtlas he hy).mdifferentiableAt (by simp)
  have hMap := (hF (e.symm z)).mdifferentiableAt (by simp)
  have hChart : DifferentiableAt ℝ (F ∘ (e.symm : E n → M)) z :=
    mdifferentiableAt_iff_differentiableAt.mp (hMap.comp z hInv)
  have hDeriv (a : E n) :
      fderiv ℝ (nativePosition (F ∘ (e.symm : E n → M)) c s) y a =
        mvfderiv 𝓘(ℝ, E n) F (e.symm z) (D a) := by
    rw [fderiv_nativePosition _ _ _ _ hChart]
    have h := mvfderiv_comp_apply z hMap hInv ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm a)
    rw [mvfderiv_eq_fderiv] at h
    exact h
  change inner ℝ _ _ =
    inner ℝ (mvfderiv 𝓘(ℝ, E n) F (e.symm z) (D v))
      (mvfderiv 𝓘(ℝ, E n) F (e.symm z) (D w))
  rw [hDeriv v, hDeriv w]

/-- At an actual chart point the native derivative pulls the original metric
residual back along the inverse chart. Both tangent arguments use the same
inverse-chart differential. Scaling of the defect by the independent slope
can be applied to this equality afterwards. -/
theorem native_originalResidual_apply
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ, E n) : M → Type _))
    (F : M → E (criticalDim n))
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (y : E n)
    (hy : c + (s : ℝ) • y ∈ e.target) (v w : E n) :
    let z := c + (s : ℝ) • y
    let D := (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
    let DF := fderiv ℝ (nativePosition (F ∘ (e.symm : E n → M)) c s) y
    g.inner (e.symm z) (D v) (D w) - inner ℝ (DF v) (DF w) =
      originalResidual g F (e.symm z) (D v) (D w) := by
  let z := c + (s : ℝ) • y
  let D := (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) z).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
  exact congrArg (fun r : ℝ => g.inner (e.symm z) (D v) (D w) - r)
    (native_inducedMetric_apply F hF e he c s y hy v w)

end CriticalEmbedding.Installation

#print axioms CriticalEmbedding.Installation.fderiv_nativePosition
#print axioms CriticalEmbedding.Installation.native_inducedMetric_apply
#print axioms CriticalEmbedding.Installation.native_originalResidual_apply
