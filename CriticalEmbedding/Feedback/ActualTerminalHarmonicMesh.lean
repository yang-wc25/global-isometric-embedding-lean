import CriticalEmbedding.Feedback.ActualTerminalHarmonicGate
import CriticalEmbedding.Convergence.PhysicalFeedbackWindows

/-! The widest harmonic lives at the first-harmonic width. Its extra
factor of two in squared length must be paid before choosing a site. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Convergence Convergence.Smoothing GlobalEmbedding.Paper GlobalEmbedding.Offline

variable {n stage : ℕ}
local notation "Pos" => {s : ℝ // 0 < s}

theorem registered_terminal_harmonic_mesh (par : PhysicalFeedbackParameters n stage) :
    let cut := fixedSourceThreshold 2 (2*par.β) 1
    0 < cut ∧ ∀ h : ℝ, ∀ hp : 0 < h, h ≤ cut →
    let d : Pos := ⟨Real.sqrt (h^(blockExponent stage+2*par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let mesh := Real.sqrt (h^blockExponent stage)
    (registeredPrimaryWidth d:ℝ) ≤ mesh ∧
    ∀ (u : Pos) (k : ℤ), 1 ≤ k → k ≤ 4 →
    (k:ℝ)*(u:ℝ)^2 = 2*(d:ℝ)^2 → (u:ℝ) ≤ mesh := by
  intro cut
  have spec := fixedSourceThreshold_spec (by norm_num : (0:ℝ) ≤ 2)
    (mul_pos (by norm_num : (0:ℝ)<2) par.beta_pos) one_pos
  refine ⟨spec.1,?_⟩
  intro h hp entered d mesh
  have paid : h^(2*par.β)*2 ≤ 1 := by
    simpa only [one_mul,pow_one] using spec.2.2 h 1 hp entered one_pos le_rfl 1 le_rfl
      2 (by norm_num) le_rfl
  have unit : (d:ℝ)^2 = h^(blockExponent stage+2*par.β) :=
    Real.sq_sqrt (Real.rpow_nonneg hp.le _)
  have length : mesh^2 = h^blockExponent stage := Real.sq_sqrt (Real.rpow_nonneg hp.le _)
  have sq : (registeredPrimaryWidth d:ℝ)^2 ≤ mesh^2 := by
    rw [registeredPrimaryWidth_sq,unit,length,Real.rpow_add hp]
    rw [mul_comm 2, mul_assoc]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hp.le _) paid
  have fits : (registeredPrimaryWidth d:ℝ) ≤ mesh :=
    le_of_sq_le_sq sq (Real.sqrt_nonneg _)
  exact ⟨fits,fun u k lo hi pulse =>
    (registered_terminal_harmonic_widths d u k lo hi pulse).1.trans fits⟩

#print axioms registered_terminal_harmonic_mesh

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
