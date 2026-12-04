import CriticalEmbedding.Installation.TangentLift
import CriticalEmbedding.Installation.DonorGramJets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The real tangent primitive on the old graph

The sine factor and the spatially varying lifted covector are differentiated
on the same graph. Differentiation of the lowered pairing retains the old
coordinate Hessian, including its tangent component.
-/

noncomputable section

open Filter
open scoped Topology ContDiff
open GlobalEmbedding.Paper

namespace CriticalEmbedding.Installation.TangentPrimitive

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The lifted coefficient uses the actual first jet of P at y. -/
def coefficient (P : E → F) (ξ : E → StrongDual ℝ E) (y : E) : F :=
  dualTangentLift (fderiv ℝ P y) (ξ y)

/-- The real sine primitive, before multiplication by the terminal mu squared. -/
def sinePosition (P : E → F) (ξ : E → StrongDual ℝ E) (θ : E → ℝ) (y : E) : F :=
  Real.sin (θ y) • coefficient P ξ y

/-- Lowering the actual lifted coefficient gives the input covector. -/
theorem coefficient_pair (P : E → F) (ξ : E → StrongDual ℝ E) (x w : E)
    (hinj : Function.Injective (fderiv ℝ P x)) :
    inner ℝ (fderiv ℝ P x w) (coefficient P ξ x) = ξ x w := by
  let T := fderiv ℝ P x
  let v := (InnerProductSpace.toDual ℝ E).symm (ξ x)
  have h := congrArg (fun L : E →L[ℝ] E => L v) (freeGramRightInverse_spec T hinj)
  have ht : T.adjoint (coefficient P ξ x) = v := h
  rw [real_inner_comm]
  change inner ℝ (coefficient P ξ x) (T w) = _
  rw [← T.adjoint_inner_left, ht]
  exact InnerProductSpace.toDual_symm_apply

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
private theorem firstJet_diff (P : E → F) (x : E) (hP : ContDiffAt ℝ 2 P x) :
    DifferentiableAt ℝ (fderiv ℝ P) x :=
  (hP.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

/-- Differentiability follows from the smooth joint Gram right inverse on
the open set of injective differentials. -/
theorem coefficient_differentiableAt (P : E → F) (ξ : E → StrongDual ℝ E) (x : E)
    (hP : ContDiffAt ℝ 2 P x) (hξ : DifferentiableAt ℝ ξ x) (hinj : Function.Injective (fderiv ℝ P x)) :
    DifferentiableAt ℝ (coefficient P ξ) x := by
  let O : Set ((E →L[ℝ] F) × StrongDual ℝ E) := {q | Function.Injective q.1}
  have hO : IsOpen O := ContinuousLinearMap.isOpen_injective.preimage continuous_fst
  have hx : (fderiv ℝ P x, ξ x) ∈ O := hinj
  have hc := contDiffOn_dualTangentLift.contDiffAt (hO.mem_nhds hx)
  exact (hc.differentiableAt (by simp)).comp x ((firstJet_diff P x hP).prodMk hξ)

/-- The derivative of the lifted coefficient paired with an old tangent
contains the derivative of the covector and the Hessian connection term. -/
theorem coefficient_derivative_pair (P : E → F) (ξ : E → StrongDual ℝ E) (x v w : E)
    (hP : ContDiffAt ℝ 2 P x) (hξ : DifferentiableAt ℝ ξ x) (hinj : Function.Injective (fderiv ℝ P x)) :
    inner ℝ (fderiv ℝ P x w) (fderiv ℝ (coefficient P ξ) x v) =
      (fderiv ℝ ξ x v) w -
        inner ℝ (fderiv ℝ (fderiv ℝ P) x v w) (coefficient P ξ x) := by
  have hd := firstJet_diff P x hP
  have hc := coefficient_differentiableAt P ξ x hP hξ hinj
  have hi : ∀ᶠ y in 𝓝 x, Function.Injective (fderiv ℝ P y) :=
    hd.continuousAt (ContinuousLinearMap.isOpen_injective.mem_nhds hinj)
  have he : (fun y => inner ℝ (fderiv ℝ P y w) (coefficient P ξ y)) =ᶠ[𝓝 x] fun y => ξ y w := by
    filter_upwards [hi] with y hy
    exact coefficient_pair P ξ y w hy
  have hdw : fderiv ℝ (fun y => fderiv ℝ P y w) x v = fderiv ℝ (fderiv ℝ P) x v w := by
    rw [fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  have hp : fderiv ℝ (fun y => ξ y w) x v = (fderiv ℝ ξ x v) w := by
    rw [fderiv_clm_apply hξ (differentiableAt_const w)]
    simp
  have hh := fderiv_inner_apply ℝ (hd.clm_apply (differentiableAt_const w)) hc v
  rw [he.fderiv_eq, hdw, hp] at hh
  linarith

/-- The velocity is explicitly split into a slow lifted-coefficient derivative
and a fast phase derivative. No inverse frequency occurs. -/
theorem sinePosition_fderiv (P : E → F) (ξ : E → StrongDual ℝ E) (θ : E → ℝ) (x v : E)
    (hP : ContDiffAt ℝ 2 P x) (hξ : DifferentiableAt ℝ ξ x) (hθ : DifferentiableAt ℝ θ x)
    (hinj : Function.Injective (fderiv ℝ P x)) :
    fderiv ℝ (sinePosition P ξ θ) x v =
      Real.sin (θ x) • fderiv ℝ (coefficient P ξ) x v +
      (Real.cos (θ x) * fderiv ℝ θ x v) • coefficient P ξ x := by
  have hc := coefficient_differentiableAt P ξ x hP hξ hinj
  change fderiv ℝ (fun y => Real.sin (θ y) • coefficient P ξ y) x v = _
  rw [fderiv_fun_smul hθ.sin hc, fderiv_sin hθ]
  rfl

/-- Slow strain includes both derivatives of the material covector and the
old second derivative paired with the physical tangent position. -/
def slowStrain (P : E → F) (ξ : E → StrongDual ℝ E) (θ : E → ℝ) (x v w : E) : ℝ :=
  Real.sin (θ x) * ((fderiv ℝ ξ x v) w + (fderiv ℝ ξ x w) v) -
    2 * inner ℝ (fderiv ℝ (fderiv ℝ P) x v w) (sinePosition P ξ θ x)

/-- The modeled symmetric strain is paid in both orders, with the slow
part evaluated on precisely the same map and two tangent vectors. -/
theorem sinePosition_mixed_strain (P : E → F) (ξ : E → StrongDual ℝ E) (θ : E → ℝ) (x v w : E)
    (hP : ContDiffAt ℝ 2 P x) (hξ : DifferentiableAt ℝ ξ x) (hθ : DifferentiableAt ℝ θ x)
    (hinj : Function.Injective (fderiv ℝ P x)) :
    inner ℝ (fderiv ℝ P x v) (fderiv ℝ (sinePosition P ξ θ) x w) +
      inner ℝ (fderiv ℝ (sinePosition P ξ θ) x v) (fderiv ℝ P x w) =
      Real.cos (θ x) * (fderiv ℝ θ x v * ξ x w + fderiv ℝ θ x w * ξ x v) +
        slowStrain P ξ θ x v w := by
  rw [← real_inner_comm (fderiv ℝ (sinePosition P ξ θ) x v) (fderiv ℝ P x w),
    sinePosition_fderiv P ξ θ x w hP hξ hθ hinj, sinePosition_fderiv P ξ θ x v hP hξ hθ hinj]
  simp only [inner_add_right, real_inner_smul_right, coefficient_derivative_pair P ξ x w v hP hξ hinj,
    coefficient_derivative_pair P ξ x v w hP hξ hinj, coefficient_pair P ξ x w hinj,
    coefficient_pair P ξ x v hinj, slowStrain, sinePosition]
  rw [hP.isSymmSndFDerivAt (by norm_num) w v]
  ring

section ChartMetric

open NormalStrain DonorGramJets

variable {n N : ℕ}
local notation "Xn" => EuclideanSpace ℝ (Fin n)
local notation "Yn" => EuclideanSpace ℝ (Fin N)

/-- Finite change in the original induced metric. The coefficient of mu^4
is the full Gram of the true sine position, including its slow velocity. -/
theorem actual_metric_increment (P : Xn → Yn) (ξ : Xn → StrongDual ℝ Xn) (θ : Xn → ℝ)
    (μ : ℝ) (x v w : Xn) (hP : ContDiffAt ℝ 2 P x) (hξ : DifferentiableAt ℝ ξ x)
    (hθ : DifferentiableAt ℝ θ x) (hinj : Function.Injective (fderiv ℝ P x)) :
    let Y := sinePosition P ξ θ
    coordinateGram (P + μ^2 • Y) x v w - coordinateGram P x v w =
      μ^2 * (Real.cos (θ x) * (fderiv ℝ θ x v * ξ x w + fderiv ℝ θ x w * ξ x v) +
        slowStrain P ξ θ x v w) + μ^4 * coordinateGram Y x v w := by
  intro Y
  have ht : DifferentiableAt ℝ Y x := hθ.sin.smul (coefficient_differentiableAt P ξ x hP hξ hinj)
  have hp : DifferentiableAt ℝ P x := hP.differentiableAt (by norm_num)
  have hscaled : DifferentiableAt ℝ (μ^2 • Y) x := ht.const_smul (μ^2)
  have hg (f : Xn → Yn) : coordinateGram f x v w = inner ℝ (fderiv ℝ f x v) (fderiv ℝ f x w) :=
    (gramOperator_pair f x v w).symm.trans ((fderiv ℝ f x).adjoint_inner_right _ _)
  rw [← sinePosition_mixed_strain P ξ θ x v w hP hξ hθ hinj, hg, hg, hg,
    fderiv_add hp hscaled, fderiv_const_smul ht]
  simp only [add_apply, smul_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  dsimp only [Y]
  ring

end ChartMetric
end CriticalEmbedding.Installation.TangentPrimitive
