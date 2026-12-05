import CriticalEmbedding.Installation.CompactIntegralJets
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Set MeasureTheory
open scoped ContDiff
open CriticalEmbedding.Installation.CompactIntegralJets

namespace InstallationIntegralConsumer

theorem nonlinear_actual_derivative :
    HasFDerivAt (fun x : ℝ => ∫ t in (0:ℝ)..1, x^2*t)
      (∫ t in (0:ℝ)..1, materialDerivative (fun q : ℝ × ℝ => q.1^2*q.2) (1,t)) 1 := by
  exact integral_hasFDerivAt (fun q : ℝ × ℝ => q.1^2*q.2) univ isOpen_univ
    (by fun_prop) (1:ℝ) (mem_univ 1)

theorem nonlinear_average_value (x : ℝ) :
    (∫ t in (0:ℝ)..1, x^2*t) = x^2/2 := by
  rw [intervalIntegral.integral_const_mul,integral_id]
  norm_num
  ring

theorem first_tensor_bound :
    ∀ x : ℝ, ‖iteratedFDeriv ℝ 1 (fun y : ℝ => ∫ t in (0:ℝ)..1, y*t) x‖ ≤ 1 := by
  have h := integral_material_jet_bound 1 (fun q : ℝ × ℝ => q.1*q.2)
    univ isOpen_univ (by fun_prop) 1 (by
      intro x _ t ht
      rw [norm_iteratedFDeriv_one]
      change ‖fderiv ℝ (fun y : ℝ => id y*t) x‖ ≤ 1
      rw [((hasDerivAt_id x).mul_const t).hasFDerivAt.fderiv]
      simpa only [one_mul,ContinuousLinearMap.norm_toSpanSingleton,
        Real.norm_of_nonneg ht.1] using ht.2)
  intro x
  exact h x (mem_univ x)

#print axioms nonlinear_actual_derivative
#print axioms nonlinear_average_value
#print axioms first_tensor_bound

end InstallationIntegralConsumer
