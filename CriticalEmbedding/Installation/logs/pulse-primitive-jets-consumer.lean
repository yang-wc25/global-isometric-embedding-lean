import CriticalEmbedding.Installation.PulsePrimitiveJets
import CriticalEmbedding.Installation.PeriodicJointJets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open Set
open scoped ContDiff
open CriticalEmbedding.Installation
open PulsePrimitive PulsePrimitiveJets

namespace InstallationPrimitiveJetsConsumer

def movingRow (x : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (1+x^2) • ContinuousLinearMap.fst ℝ ℝ ℝ

def acceleration (ε A : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (ε*Real.cos q.2,A*Real.sin q.2)

def smallRowBase (q : ℝ × ℝ) : ℝ := (1+q.1^2)*Real.cos q.2

/-- The second acceleration component is arbitrarily large, yet the actual
moving row keeps its factor |ε| in every joint derivative after integration. -/
theorem moving_row_small_factor (J : ℕ) :
    ∃ C > (0:ℝ), ∀ ε A : ℝ, ∀ q ∈ Ioo (-1:ℝ) 1 ×ˢ univ, ∀ j ≤ J,
      ‖iteratedFDeriv ℝ j (fun z : ℝ × ℝ =>
        movingRow z.1 (twicePrimitive (2*Real.pi) (fun θ => acceleration ε A (z.1,θ)) z.2)) q‖
        ≤ |2*Real.pi|^2*(|ε| * C) := by
  have hbase : ContDiff ℝ ∞ smallRowBase := by unfold smallRowBase; fun_prop
  have hperiod : ∀ x : ℝ, Function.Periodic (fun θ => smallRowBase (x,θ)) (2*Real.pi) := by
    intro x θ
    simp only [smallRowBase,Real.cos_add_two_pi]
  obtain ⟨C,hC,hbudget⟩ := PeriodicJointJets.exists_compact_cylinder_bound smallRowBase
    hbase (2*Real.pi) (by positivity) hperiod (Icc (-1:ℝ) 1) isCompact_Icc J
  refine ⟨C,hC,?_⟩
  intro ε A q hq j hj
  have hr : ContDiffOn ℝ ∞ movingRow (Ioo (-1:ℝ) 1) := by unfold movingRow; fun_prop
  have hk : ContDiffOn ℝ ∞ (acceleration ε A) (Ioo (-1:ℝ) 1 ×ˢ univ) := by
    unfold acceleration
    fun_prop
  have hp : ∀ x ∈ Ioo (-1:ℝ) 1,
      Function.Periodic (fun θ => acceleration ε A (x,θ)) (2*Real.pi) := by
    intro x _ θ
    simp only [acceleration,Real.cos_add_two_pi,Real.sin_add_two_pi]
  have he : (fun z : ℝ × ℝ => movingRow z.1 (acceleration ε A z)) =
      (fun z => ε • smallRowBase z) := by
    funext z
    change (1+z.1^2)*(ε*Real.cos z.2) = ε*((1+z.1^2)*Real.cos z.2)
    ring
  apply contracted_twicePrimitive_joint_jet_bound j (2*Real.pi) (by positivity)
    movingRow (acceleration ε A) (Ioo (-1:ℝ) 1) isOpen_Ioo hr hk hp
    (|ε| * C) (mul_nonneg (abs_nonneg ε) hC.le) ?_ q hq
  intro x hx θ
  rw [he,iteratedFDeriv_const_smul_apply' (hbase.contDiffAt.of_le (by simp)),norm_smul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hbudget x ⟨hx.1.le,hx.2.le⟩ θ j hj) (abs_nonneg ε)

#print axioms moving_row_small_factor
#print axioms PulsePrimitiveJets.periodicPrimitive_joint_jet_bound
#print axioms PulsePrimitiveJets.contracted_twicePrimitive_joint_jet_bound

end InstallationPrimitiveJetsConsumer
