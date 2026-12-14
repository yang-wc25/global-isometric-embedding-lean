import CriticalEmbedding.Feedback.GroundCarrier

/-! The same annulus works for every positive harmonic in the book.
Use the original first-harmonic width for moments and the solving width
for the inverse. No cutoff or physical centre is changed. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter
open scoped Classical Topology
variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

theorem registered_terminal_harmonic_widths (d u : Pos) (k : ℤ)
    (lo : 1 ≤ k) (hi : k ≤ 4) (pulse : (k:ℝ)*(u:ℝ)^2 = 2*(d:ℝ)^2) :
    let d₂ := registeredPrimaryWidth d
    (u:ℝ) ≤ d₂ ∧ (d₂:ℝ) ≤ 2*(u:ℝ) ∧ (u:ℝ) ≤ 2*(d:ℝ) := by
  intro d₂
  have eq : (d₂:ℝ)^2 = 2*(d:ℝ)^2 := registeredPrimaryWidth_sq d
  have lower : (1:ℝ) ≤ k := by exact_mod_cast lo
  have upper : (k:ℝ) ≤ 4 := by exact_mod_cast hi
  have short : (u:ℝ)^2 ≤ (d₂:ℝ)^2 := by
    linarith only [pulse,eq,mul_le_mul_of_nonneg_right lower (sq_nonneg (u:ℝ))]
  have long : (d₂:ℝ)^2 ≤ 4*(u:ℝ)^2 := by
    linarith only [pulse,eq,mul_le_mul_of_nonneg_right upper (sq_nonneg (u:ℝ))]
  exact ⟨by nlinarith only [short,d₂.property,u.property],
    by nlinarith only [long,d₂.property,u.property],
    by nlinarith only [short,eq,u.property,d.property]⟩

/-- The same physical annular fraction from the first-harmonic family
is valid without loss at every narrower solving width. -/
theorem registered_terminal_harmonic_gate (d u : Pos) (k : ℤ)
    (lo : 1 ≤ k) (hi : k ≤ 4) (pulse : (k:ℝ)*(u:ℝ)^2 = 2*(d:ℝ)^2)
    (c : X) (Ω : Set X) (gate : X → ℝ) (cut : ℝ) :
    let d₂ := registeredPrimaryWidth d
    let z := fun y : X => c + (d₂:ℝ) • y
    let x := fun y : X => c + (u:ℝ) • y
    (c ∉ Ω → ∀ y, z y ∈ tsupport gate → cut ≤ ‖y‖) →
    (∀ y, z y ∈ tsupport gate → ‖y‖ < cut → gate =ᶠ[𝓝 (z y)] fun _ => 1) →
    (c ∉ Ω → ∀ y, x y ∈ tsupport gate → cut ≤ ‖y‖) ∧
    (∀ y, x y ∈ tsupport gate → ‖y‖ < cut → gate =ᶠ[𝓝 (x y)] fun _ => 1) := by
  intro d₂ z x far flat
  let ratio := (u:ℝ)/(d₂:ℝ)
  have low : 0 ≤ ratio := div_nonneg u.property.le d₂.property.le
  have small : ratio ≤ 1 := (div_le_one d₂.property).mpr
    (registered_terminal_harmonic_widths d u k lo hi pulse).1
  have same (y : X) : z (ratio • y) = x y := by
    unfold z x ratio
    rw [smul_smul,mul_div_cancel₀ _ d₂.property.ne']
  have narrow (y : X) : ‖ratio • y‖ ≤ ‖y‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg low]
    exact mul_le_of_le_one_left (norm_nonneg _) small
  constructor
  · intro outside y hit
    exact (far outside (ratio • y) (by rwa [same])).trans (narrow y)
  · intro y hit close
    rw [← same y] at hit ⊢
    exact flat _ hit ((narrow y).trans_lt close)

#print axioms registered_terminal_harmonic_widths
#print axioms registered_terminal_harmonic_gate

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
