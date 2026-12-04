import CriticalEmbedding.Foundations.Phase1.ProjectionGeometry
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The imaginary Hessian at a real marked covector

TeX 1939 transports the phase in material coordinates. Its Hessian acquires
the real marked covector applied to the second derivative of the chart. Thus
the imaginary bilinear form changes by congruence, including under
non-isometric chart transitions. All derivatives below are derivatives of
the actual complex-valued phase as a function on a real coordinate domain.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace CriticalEmbedding.Phase1

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The entire complex Hessian with its real, generally nonzero chart correction. -/
theorem complexPhaseHessian_chart (p : E → ℂ) (φ : V → E) (x : V)
    (hp : ContDiffAt ℝ 2 p (φ x)) (hφ : ContDiffAt ℝ 2 φ x)
    (ξ : StrongDual ℝ E) (hgrad : fderiv ℝ p (φ x) = Complex.ofRealCLM.comp ξ) (k v : V) :
    fderiv ℝ (fderiv ℝ (p ∘ φ)) x k v =
      fderiv ℝ (fderiv ℝ p) (φ x) (fderiv ℝ φ x k) (fderiv ℝ φ x v) +
        (ξ (fderiv ℝ (fderiv ℝ φ) x k v) : ℂ) := by
  rw [phase_hessian_change_of_coordinates p φ x hp hφ k v, hgrad] <;> rfl

/-- In the imaginary part the chart correction drops out, on all pairs of
real tangent vectors. -/
theorem complexPhaseHessian_im_chart (p : E → ℂ) (φ : V → E) (x : V)
    (hp : ContDiffAt ℝ 2 p (φ x)) (hφ : ContDiffAt ℝ 2 φ x)
    (ξ : StrongDual ℝ E) (hgrad : fderiv ℝ p (φ x) = Complex.ofRealCLM.comp ξ) (k v : V) :
    (fderiv ℝ (fderiv ℝ (p ∘ φ)) x k v).im =
      (fderiv ℝ (fderiv ℝ p) (φ x) (fderiv ℝ φ x k) (fderiv ℝ φ x v)).im := by
  rw [complexPhaseHessian_chart p φ x hp hφ ξ hgrad, Complex.add_im, Complex.ofReal_im, add_zero]

/-- The transformed phase Hessian is symmetric as a complex-valued real
bilinear form. The chart correction has the same symmetry. -/
theorem complexPhaseHessian_chart_symmetric (p : E → ℂ) (φ : V → E) (x : V)
    (hp : ContDiffAt ℝ 2 p (φ x)) (hφ : ContDiffAt ℝ 2 φ x) (ξ : StrongDual ℝ E) (k v : V) :
    fderiv ℝ (fderiv ℝ (p ∘ φ)) x k v = fderiv ℝ (fderiv ℝ (p ∘ φ)) x v k ∧
      ξ (fderiv ℝ (fderiv ℝ φ) x k v) = ξ (fderiv ℝ (fderiv ℝ φ) x v k) :=
  ⟨((hp.comp x hφ).isSymmSndFDerivAt (by norm_num)).eq k v,
    congrArg ξ ((hφ.isSymmSndFDerivAt (by norm_num)).eq k v)⟩

private theorem phaseChart_jacobian_leftInverse (e : OpenPartialHomeomorph V E) (x : V)
    (hx : x ∈ e.source) (he : DifferentiableAt ℝ e x) (hi : DifferentiableAt ℝ e.symm (e x)) :
    Function.LeftInverse (fderiv ℝ e.symm (e x)) (fderiv ℝ e x) := by
  have hgerm : (⇑e.symm ∘ ⇑e) =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  have h : (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ V := by
    rw [← fderiv_comp x hi he, hgerm.fderiv_eq, fderiv_id]
  intro v
  exact congrArg (fun L : V →L[ℝ] V ↦ L v) h

/-- Strict positivity of the imaginary Hessian in one material chart is
equivalent to strict positivity in another. Differentiating the two local
inverse identities supplies the required invertible Jacobian. -/
theorem complexPhaseHessian_positive_iff_chart (p : E → ℂ) (e : OpenPartialHomeomorph V E) (x : V)
    (hx : x ∈ e.source) (hp : ContDiffAt ℝ 2 p (e x)) (he : ContDiffAt ℝ 2 (⇑e) x)
    (hi : DifferentiableAt ℝ (⇑e.symm) (e x))
    (ξ : StrongDual ℝ E) (hgrad : fderiv ℝ p (e x) = Complex.ofRealCLM.comp ξ) :
    (∀ u : V, u ≠ 0 → 0 < (fderiv ℝ (fderiv ℝ (p ∘ ⇑e)) x u u).im) ↔
      ∀ v : E, v ≠ 0 → 0 < (fderiv ℝ (fderiv ℝ p) (e x) v v).im := by
  have hd : DifferentiableAt ℝ (⇑e) x := he.differentiableAt (by norm_num)
  have hleft := phaseChart_jacobian_leftInverse e x hx hd hi
  have hd' : DifferentiableAt ℝ (⇑e.symm.symm) (e.symm (e x)) := by
    simpa only [OpenPartialHomeomorph.symm_symm, e.left_inv hx] using hd
  have hright : Function.LeftInverse (fderiv ℝ (⇑e) x) (fderiv ℝ (⇑e.symm) (e x)) := by
    simpa only [OpenPartialHomeomorph.symm_symm, e.left_inv hx] using
      phaseChart_jacobian_leftInverse e.symm (e x) (e.map_source hx) hi hd'
  constructor
  · intro h v hv
    obtain ⟨u, rfl⟩ := hright.surjective v
    have hu : u ≠ 0 := by
      rintro rfl
      exact hv (map_zero _)
    rw [← complexPhaseHessian_im_chart p (⇑e) x hp he ξ hgrad u u]
    exact h u hu
  · intro h u hu
    rw [complexPhaseHessian_im_chart p (⇑e) x hp he ξ hgrad u u]
    apply h
    intro hz
    exact hu (hleft.injective (hz.trans (map_zero _).symm))

end CriticalEmbedding.Phase1
