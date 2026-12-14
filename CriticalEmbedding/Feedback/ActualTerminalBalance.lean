import CriticalEmbedding.Feedback.FineTerminalReadings
import CriticalEmbedding.Feedback.ActualTerminalDrive
import CriticalEmbedding.Feedback.ActualTerminalClock

/-! Read the actual last balance, with no unit-norm hypothesis on
the two selected kernel tests. The real and imaginary section prices
cost one each when the complex terminal jet is reconstructed. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Convergence
open scoped Classical BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n k L : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}

private theorem terminal_component_norm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℂ →L[ℝ] ℝ) (bound : ∀ z, |f z| ≤ ‖z‖) :
    ‖(ContinuousLinearMap.compL ℝ V ℂ ℝ) f‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro q
  change ‖f (v q)‖ ≤ ‖v‖*‖q‖
  rw [Real.norm_eq_abs]
  exact (bound _).trans (v.le_opNorm _)

/-- Only the two section readings are used. A bound on the norm of a
test vector is unnecessary, even when the kernel depends on the cell. -/
theorem RegisteredFineReading.terminal_balance
    {grid : ℕ → ℕ → Finset (ℕ × ℕ)} {N G J : ℕ} (grade : J ≤ G)
    {tests : Fin 2 → V} {F : SchwartzMap X (V →L[ℝ] ℂ)} {value : ℝ}
    (read : RegisteredFineReading
      (registeredPrimaryRectangles grid N G (L+1) (Fin.last (L+1))) tests F value)
    (c : X) (d : Pos) :
    ForcingJet J d univ univ (fun x => F ((d:ℝ)⁻¹ • (x-c))) (2*value) := by
  have re := terminal_component_norm V Complex.reCLM Complex.abs_re_le_norm
  have im := terminal_component_norm V Complex.imCLM Complex.abs_im_le_norm
  have unit := registered_fine_terminal_unit grid N G L F value
    (read.2.2.1.trans (mul_le_of_le_one_left read.1 re))
    (read.2.2.2.trans (mul_le_of_le_one_left read.1 im))
  have jet := registered_fine_terminal_shift unit c d
  exact ⟨jet.smooth,jet.smooth.of_le (by simp),jet.budget.2.1,
    fun i hi z hz => jet.budget.2.2 i (hi.trans grade) z hz⟩

/-- The two coefficients used at the exit are fixed before the mesh:
twice the scalar iteration for the driven balance, and the two direct
source charges. The latter are not iterated through a fictitious step. -/
theorem registered_terminal_balance_price (par : PhysicalFeedbackParameters n k)
    (cost feed : Fin (L+1) → ℝ) (nc : ∀ i, 0 ≤ cost i) (nf : ∀ i, 0 ≤ feed i)
    (grid : ℕ → ℕ → Finset (ℕ × ℕ)) (N G J : ℕ) (grade : J ≤ G) :
    let gain := 7*(blockExponent k/5120)
    let rate := registeredTerminalDriveExponent par
    let unit := registeredTerminalDrive cost feed
    let A := 2*unit (L+1)
    let γ := registeredTerminalLateExponent par L
    let atEnd := Fin.last (L+1)
    let rect := registeredPrimaryRectangles grid N G (L+1)
    0 ≤ A ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ (values : Fin (L+1+1) → ℝ) (injected : Fin (L+1) → ℝ),
      values 0 = 0 →
      (∀ i, injected i ≤ feed i*h^(rate i.val)) →
      (∀ i : Fin (L+1), values i.succ ≤ cost i*h^(-par.η)*h^gain*(values i.castSucc+injected i)) →
      (∀ i : Fin (L+1), h^(-par.η)*(values i.castSucc+injected i) ≤
        (unit i.val+feed i)*h^(-3*par.η)) ∧
      ∀ (tests : Fin 2 → V) (balance : Fin (L+1+1) → SchwartzMap X (V →L[ℝ] ℂ)),
        RegisteredFineReading (rect atEnd) tests (balance atEnd) (values atEnd) →
        ∀ (c : X) (d : Pos), ForcingJet J d univ univ
          (fun z => balance atEnd ((d:ℝ)⁻¹ • (z-c))) (A*h^γ) := by
  intro gain rate unit A γ atEnd rect
  have drive := registered_terminal_driven_balance par cost feed nc nf
  refine ⟨mul_nonneg (by norm_num) (drive.1 _),?_⟩
  intro h hp small values injected start source step
  have paid := drive.2 h hp small values injected start source step
  refine ⟨paid.2.1,?_⟩
  intro tests balance reading c d
  have final : values atEnd ≤ unit (L+1)*h^γ := paid.2.2
  have jet := RegisteredFineReading.terminal_balance (grid:=grid) (N:=N) (L:=L)
    grade reading c d
  apply jet.increase
  unfold A
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left final (by norm_num)

#print axioms RegisteredFineReading.terminal_balance
#print axioms registered_terminal_balance_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
