import CriticalEmbedding.Installation.NativeResidualNorm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Diagonal projection of a quadratic repair in the central plateau

The point lies on a single ray with unit frequency and nonzero second
right polarization. At a sine maximum the tangential bend contributes
a term with no packet width. The remaining price uses the derivative
of the reference field at the test point, the chirp and the mask bend.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open scoped InnerProductSpace

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem interior_roll_direction (ξ r : StrongDual ℝ X) (nz : ξ ≠ 0) (rn : r ≠ 0) :
    ∃ u, ξ u = 1 ∧ r u ≠ 0 := by
  have hit (p : StrongDual ℝ X) (np : p ≠ 0) : ∃ u, p u ≠ 0 := by
    by_contra! vanish
    exact np (ContinuousLinearMap.ext fun x => vanish x)
  have usePoint (x : X) (hx : ξ x ≠ 0) (hr : r x ≠ 0) : ∃ u, ξ u = 1 ∧ r u ≠ 0 := by
    refine ⟨(ξ x)⁻¹ • x,?_,?_⟩
    · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hx]
    · rw [map_smul,smul_eq_mul]
      exact mul_ne_zero (inv_ne_zero hx) hr
  obtain ⟨x,hx⟩ := hit ξ nz
  obtain ⟨y,hy⟩ := hit r rn
  by_cases rx : r x = 0
  · by_cases iy : ξ y = 0
    · exact usePoint (x+y) (by rw [map_add,iy,add_zero]; exact hx)
        (by rw [map_add,rx,zero_add]; exact hy)
    · exact usePoint y iy hy
  · exact usePoint x hx rx

/-- Read the bend directly from the Gram right inverse identity, on
the plateau where the scaled bump is one. -/
theorem interior_bend_pairing
    (ξ : StrongDual ℝ X) (u : X) (unit : ξ u = 1)
    (J : X →L[ℝ] V) (H : X →L[ℝ] X →L[ℝ] V)
    (b C h : V) (σ τ r : ℝ)
    (paired : σ⁻¹ * inner ℝ (H u u) b = r)
    (bend : inner ℝ (H (τ • u) (τ • u)) (-(ξ u • b)) +
      inner ℝ (J u) ((0 : V) - C) = 0)
    (form : h = (-1/2:ℝ) • C) :
    σ⁻¹ * inner ℝ (J u) h = τ^2*r/2 := by
  rw [unit,one_smul,zero_sub,inner_neg_right,inner_neg_right,map_smul,
    ContinuousLinearMap.smul_apply,map_smul,real_inner_smul_left,real_inner_smul_left] at bend
  rw [form,real_inner_smul_right,← paired]
  linear_combination (σ⁻¹ / 2) * bend

/-- The actual sine component is evaluated along the same ray and at
the same test point as the reference derivative. The scalar `dμ` is
the directional derivative of the real multiplier of the second
polarization. No size bound on that derivative is used. -/
theorem interior_roll_projection
    (j jx a b h e velocity cosinePart : V) (σ d τ r μ c dμ dφ angle : ℝ)
    (normalA : inner ℝ j a = 0) (normalB : inner ℝ j b = 0)
    (bend : σ⁻¹ * inner ℝ j h = τ^2*r/2)
    (hc : Real.cos angle = 0) (hs : Real.sin angle = 1) :
    let slow := μ • a + (c • h + d • e)
    let speed := 1+d*dφ
    let fast := d • (dμ • b) + speed • slow
    velocity = Real.cos angle • cosinePart - Real.sin angle • fast →
    let projection := σ⁻¹ * (inner ℝ jx velocity + inner ℝ jx velocity)
    let error := d*dφ*c*τ^2*r + 2*σ⁻¹*speed*d*inner ℝ j e +
      2*σ⁻¹*inner ℝ (jx-j) fast
    projection + error = -(c*τ^2*r) ∧
      ∀ L M : ℝ, 0 ≤ L → L ≤ c → 0 ≤ M → M ≤ τ →
      L*M^2*|r| ≤ |projection| + |error| := by
  intro slow speed fast actual projection error
  rw [hc,hs,zero_smul,one_smul,zero_sub] at actual
  have price : inner ℝ j fast = speed * (c * inner ℝ j h + d * inner ℝ j e) := by
    simp only [fast,slow,inner_add_right,real_inner_smul_right,normalA,normalB,
      mul_zero,zero_add]
  have split : projection + error = -(c*τ^2*r) := by
    dsimp only [projection,error]
    rw [actual,inner_neg_right,inner_sub_left,price]
    dsimp only [speed]
    linear_combination (-2*c*(1+d*dφ)) * bend
  refine ⟨split,?_⟩
  intro L M hL low hM below
  calc
    _ ≤ c*τ^2*|r| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul low (pow_le_pow_left₀ hM below 2) (sq_nonneg _) (hL.trans low))
        (abs_nonneg _)
    _ = |projection + error| := by
      rw [split,abs_neg,abs_mul,abs_of_nonneg (mul_nonneg (hL.trans low) (sq_nonneg τ))]
    _ ≤ _ := abs_add_le _ _

/-- The roll coefficient keeps an explicit positive fraction of the
old Gaussian level once the actual cross term has been paid. -/
theorem interior_roll_mix_floor (mass level d cross height : ℝ)
    (positive : 0 < mass) (live : 0 < level) (size : 0 ≤ height)
    (small : d*cross ≤ mass*level) :
    let lower := 2*mass*level/(4*mass+height)
    0 < lower ∧ lower ≤ (4*mass*level-2*d*cross)/(4*mass+height) := by
  intro lower
  have den : 0 < 4*mass+height := by positivity
  exact ⟨div_pos (by positivity) den,div_le_div_of_nonneg_right
    (by linarith only [small]) den.le⟩

#print axioms interior_roll_direction
#print axioms interior_bend_pairing
#print axioms interior_roll_projection
#print axioms interior_roll_mix_floor
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
