import CriticalEmbedding.Installation.TangentPrimitive
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

open scoped ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.TangentPrimitive
open CriticalEmbedding.Installation.NormalStrain

#print axioms TangentPrimitive.coefficient
#print axioms TangentPrimitive.sinePosition
#print axioms TangentPrimitive.coefficient_pair
#print axioms TangentPrimitive.coefficient_differentiableAt
#print axioms TangentPrimitive.coefficient_derivative_pair
#print axioms TangentPrimitive.sinePosition_fderiv
#print axioms TangentPrimitive.slowStrain
#print axioms TangentPrimitive.sinePosition_mixed_strain
#print axioms TangentPrimitive.actual_metric_increment

-- A non-affine graph: at zero its first and second derivatives are one.
-- A constant phase suppresses the fast term, while the true slow strain is -2.
example :
    let ξ := fun _ : ℝ => ContinuousLinearMap.id ℝ ℝ
    let θ := fun _ : ℝ => Real.pi/2
    inner ℝ (fderiv ℝ Real.exp 0 1) (fderiv ℝ (sinePosition Real.exp ξ θ) 0 1) +
      inner ℝ (fderiv ℝ (sinePosition Real.exp ξ θ) 0 1) (fderiv ℝ Real.exp 0 1) = -2 := by
  intro ξ θ
  have hdf (y v : ℝ) : fderiv ℝ Real.exp y v = Real.exp y * v := by
    rw [fderiv_eq_deriv_mul, Real.deriv_exp]
  have hd0 : fderiv ℝ Real.exp 0 1 = 1 := by simp [hdf]
  have hi : Function.Injective (fderiv ℝ Real.exp 0) := by
    intro v w he
    simpa [hdf] using he
  have hP : ContDiffAt ℝ 2 Real.exp 0 := Real.contDiff_exp.contDiffAt
  have hD : DifferentiableAt ℝ (fderiv ℝ Real.exp) 0 :=
    (hP.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfield : (fun y : ℝ => fderiv ℝ Real.exp y (1 : ℝ)) = Real.exp := by
    funext y
    simp [hdf]
  have hj : fderiv ℝ (fun y : ℝ => fderiv ℝ Real.exp y (1 : ℝ)) 0 1 =
      fderiv ℝ (fderiv ℝ Real.exp) 0 1 1 := by
    rw [fderiv_clm_apply hD (differentiableAt_const (1 : ℝ))]
    simp
  have hH : fderiv ℝ (fderiv ℝ Real.exp) 0 1 1 = 1 := by rw [← hj, hfield, hd0]
  have hL : coefficient Real.exp ξ 0 = 1 := by
    have h := coefficient_pair Real.exp ξ 0 1 hi
    simpa [ξ, hd0, Real.inner_apply] using h
  rw [sinePosition_mixed_strain Real.exp ξ θ 0 1 1 hP (differentiableAt_const _) (differentiableAt_const _) hi]
  norm_num [slowStrain, sinePosition, hH, hL, ξ, θ, Real.inner_apply]
  exact hH

local notation "Xn" => EuclideanSpace ℝ (Fin 1)

-- Invoke the actual chart metric on a quadratic, non-affine old chart.
example (e : Xn) (μ : ℝ) (v w : Xn) (ξ : Xn → StrongDual ℝ Xn) (θ : Xn → ℝ)
    (hξ : DifferentiableAt ℝ ξ 0) (hθ : DifferentiableAt ℝ θ 0) :
    let P := fun x : Xn => x + (inner ℝ e x)^2 • e
    let Y := sinePosition P ξ θ
    coordinateGram (P + μ^2 • Y) 0 v w - coordinateGram P 0 v w =
      μ^2 * (Real.cos (θ 0) * (fderiv ℝ θ 0 v * ξ 0 w + fderiv ℝ θ 0 w * ξ 0 v) +
        slowStrain P ξ θ 0 v w) + μ^4 * coordinateGram Y 0 v w := by
  intro P Y
  have hP : ContDiffAt ℝ 2 P 0 := contDiffAt_id.add
    (((innerSL ℝ e).contDiff.contDiffAt.pow 2).smul contDiffAt_const)
  have hs : HasFDerivAt (fun x : Xn => (inner ℝ e x)^2) (0 : Xn →L[ℝ] ℝ) 0 := by
    simpa using ((innerSL ℝ e).hasFDerivAt (x := (0 : Xn))).pow 2
  have h0 : fderiv ℝ P 0 = ContinuousLinearMap.id ℝ Xn := by
    simpa [P, Pi.add_def] using ((hasFDerivAt_id (0 : Xn)).add (hs.smul_const e)).fderiv
  have hi : Function.Injective (fderiv ℝ P 0) := by rw [h0]; exact Function.injective_id
  exact actual_metric_increment P ξ θ μ 0 v w hP hξ hθ hi
