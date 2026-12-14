import CriticalEmbedding.Feedback.ActualTerminalBand
import CriticalEmbedding.Feedback.ActualTerminalDrive
import CriticalEmbedding.Feedback.PurchasedDraw

/-! The higher order is used only on live early profiles. The late
charges retain a common positive power of the amplitude. The normal
row at the start is billed separately even if its profile is zero. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence
open scoped Classical BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n stage depth : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Edges" => Fin (depth+1)

private theorem terminal_band_early_power (par : PhysicalFeedbackParameters n stage) (i : ℕ) :
    -(4*par.η) ≤ registeredTerminalDriveExponent par i-par.η := by
  have margin : par.η ≤ physicalFeedbackMargin stage/4 :=
    (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg n)) par.beta_pos.le)).trans
      par.determinant_loss
  have gain : par.η ≤ 7*(blockExponent stage/5120) := by
    unfold physicalFeedbackMargin at margin
    linarith only [margin,blockExponent_pos stage]
  have gap : (i:ℝ) ≤ ((i-2:ℕ):ℝ)+2 := by
    exact_mod_cast (show i ≤ (i-2)+2 by omega)
  unfold registeredTerminalDriveExponent
  linarith only [mul_le_mul_of_nonneg_right gap par.eta_pos.le,
    mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg (α:=ℝ) (i-2)),par.eta_pos]

private theorem terminal_empty_profile (J w : ℕ) :
    RegisteredProfileCosts (n:=n) J w 0 0 0 0 0 := by
  simp [RegisteredProfileCosts]

/-- Keep each live edge at its purchased order, and allow arbitrary
orders on the identically zero extensions. The charges vanish exactly
on those extensions. Their order cannot force an extra source purchase. -/
theorem registered_terminal_band_prices (par : PhysicalFeedbackParameters n stage)
    (stop high low : ℕ) (order : Edges → ℕ) (cap : Edges → ℝ) (nc : ∀ i, 0 ≤ cap i)
    (γ : ℝ) (early : ∀ i : Edges, i.val ≤ stop → high+3 ≤ order i)
    (late : ∀ i : Edges, stop < i.val → low+3 ≤ order i)
    (power : ∀ i : Edges, stop < i.val → γ ≤ registeredTerminalDriveExponent par i.val-par.η)
    {h : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (A B : Edges → SchwartzMap X ℂ) (a b : Edges → SchwartzMap X (StrongDual ℝ X))
    (paid : ∀ i, ∀ k ≤ order i, RegisteredProfileCosts (order i) k (A i) (B i) (a i) (b i)
      (cap i*h^(registeredTerminalDriveExponent par i.val-par.η))) :
    ∀ tail : Bool,
    let grade := if tail then low else high
    let scale := if tail then h^γ else 1
    let amount := fun i => registeredTerminalBand stop tail cap i * scale
    let request := fun i => max (grade+3) (order i)
    (∀ i, 0 ≤ amount i) ∧ (∀ i, grade+2+2 ≤ request i+1) ∧
      ∀ i, ∀ k ≤ request i, RegisteredProfileCosts (request i) k
        (registeredTerminalBand stop tail A i) (registeredTerminalBand stop tail B i)
        (registeredTerminalBand stop tail a i) (registeredTerminalBand stop tail b i)
        (amount i*h^(-(4*par.η))) := by
  intro tail grade scale amount request
  have nn (i : Edges) : 0 ≤ amount i := by
    have nn₀ := nc i
    cases tail <;> by_cases he : i.val ≤ stop <;>
      simp only [amount,scale,registeredTerminalBand,he,Bool.false_eq_true,if_false,if_true] <;>
      positivity
  refine ⟨nn,fun i => Nat.succ_le_succ (le_max_left _ _),?_⟩
  intro i k hk
  by_cases he : i.val ≤ stop
  · cases tail
    · have eq : request i = order i := max_eq_right (early i he)
      rw [eq] at hk ⊢
      simp only [amount,scale,registeredTerminalBand,if_pos he,Bool.false_eq_true,if_false,mul_one]
      exact (paid i k hk).mono (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hp small (terminal_band_early_power par i.val)) (nc i))
    · simp only [amount,scale,registeredTerminalBand,if_pos he,if_true,zero_mul]
      exact terminal_empty_profile _ _
  · cases tail
    · simp only [amount,scale,registeredTerminalBand,if_neg he,Bool.false_eq_true,if_false,zero_mul]
      exact terminal_empty_profile _ _
    · have past := Nat.lt_of_not_ge he
      have eq : request i = order i := max_eq_right (late i past)
      rw [eq] at hk ⊢
      simp only [amount,scale,registeredTerminalBand,if_neg he,if_true]
      apply (paid i k hk).mono
      rw [mul_assoc,← Real.rpow_add hp]
      apply mul_le_mul_of_nonneg_left _ (nc i)
      exact Real.rpow_le_rpow_of_exponent_ge hp small
        (by linarith only [power i past,par.eta_pos])

#print axioms registered_terminal_band_prices

/-- Put the same scale on the entire profile vector and its first
particular row. This is an identity also when the whole bill vanishes. -/
theorem registered_terminal_band_fee (stop : ℕ) (tail : Bool)
    (cap : Edges → ℝ) (nc : ∀ i, 0 ≤ cap i) (row scale : ℝ)
    (nr : 0 ≤ row) (ns : 0 ≤ scale) (unit : ℝ≥0) :
    let live := registeredTerminalBand stop tail cap
    let base := ((∑ i, live i)+row).toNNReal
    let paid := ((∑ i, live i*scale)+row*scale).toNNReal
    ((paid*unit:ℝ≥0):ℝ) = ((base*unit:ℝ≥0):ℝ)*scale := by
  intro live base paid
  have pos (i : Edges) : 0 ≤ live i := by
    cases tail <;> by_cases he : i.val ≤ stop <;>
      simp only [live,registeredTerminalBand,he,Bool.false_eq_true,if_false,if_true] <;>
      first | exact nc i | exact le_rfl
  have nn : 0 ≤ (∑ i, live i)+row := add_nonneg (Finset.sum_nonneg fun i _ => pos i) nr
  unfold paid base
  rw [← Finset.sum_mul,← add_mul,NNReal.coe_mul,NNReal.coe_mul,
    Real.coe_toNNReal _ (mul_nonneg nn ns),Real.coe_toNNReal _ nn]
  exact mul_right_comm _ _ _

#print axioms registered_terminal_band_fee

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
