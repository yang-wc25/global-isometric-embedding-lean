import CriticalEmbedding.Installation.PeriodicJointJets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open Set
open scoped ContDiff Topology
open CriticalEmbedding.Installation.PeriodicJointJets

namespace PeriodicJointJetsConsumer

def actual (z : ℝ × ℝ) : ℝ := (1+z.1^2)*Real.sin z.2

private theorem actual_smooth : ContDiff ℝ ∞ actual := by
  unfold actual
  fun_prop

private theorem actual_periodic (u : ℝ) :
    Function.Periodic (fun θ => actual (u,θ)) (2*Real.pi) := by
  intro θ
  simp only [actual,Real.sin_add_two_pi]

theorem nonzero_material_derivative : deriv (fun u : ℝ => actual (u,Real.pi/2)) 1 = 2 := by
  simp [actual]

theorem all_orders_all_angles (J : ℕ) : ∃ C > (0:ℝ),
    ∀ u ∈ Icc (-1:ℝ) 1, ∀ angle : ℝ, ∀ j ≤ J,
      ‖iteratedFDeriv ℝ j actual (u,angle)‖ ≤ C :=
  exists_compact_cylinder_bound actual actual_smooth (2*Real.pi) (by positivity)
    actual_periodic (Icc (-1:ℝ) 1) isCompact_Icc J

theorem actual_reading_any_offset : ∃ H > (0:ℝ), ∀ offset x : ℝ,
    x ∈ Ioo (-1:ℝ) 1 →
      ‖iteratedFDeriv ℝ 0 (fun y : ℝ => actual (y,offset+y)) x‖ ≤ H := by
  obtain ⟨H,hH,hbound⟩ := exists_actual_reading_bound actual actual_smooth
    (2*Real.pi) (by positivity) actual_periodic (Icc (-1:ℝ) 1) isCompact_Icc 0 1 le_rfl
  refine ⟨H,hH,?_⟩
  intro offset x hx
  have hs : ContDiffOn ℝ 0 (fun y : ℝ => (y,offset+y)) (Ioo (-1) 1) := by
    fun_prop
  exact hbound ℝ (Ioo (-1) 1) isOpen_Ioo id (fun y => offset+y) hs
    (fun y hy => ⟨hy.1.le,hy.2.le⟩) x hx (by intro i hi hj; omega) 0 le_rfl

#print axioms nonzero_material_derivative
#print axioms all_orders_all_angles
#print axioms actual_reading_any_offset

end PeriodicJointJetsConsumer
