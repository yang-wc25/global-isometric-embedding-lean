import CriticalEmbedding.Installation.NativeResidualNorm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A projection test outside the corrected core

The two independent right covectors give two tests at one point,
without a phase choice. The price keeps the actual first-order Taylor
errors of both normalized reference pairings and the two derivatives
of the scalar envelopes.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open scoped InnerProductSpace

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem dual_unit (p : StrongDual ℝ X) (hp : p ≠ 0) : ∃ x, p x = 1 := by
  have hit : ∃ x, p x ≠ 0 := by
    by_contra! vanish
    exact hp (ContinuousLinearMap.ext fun x => vanish x)
  obtain ⟨x,hx⟩ := hit
  exact ⟨(p x)⁻¹ • x,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hx]⟩

private theorem dual_second (p q : StrongDual ℝ X)
    (ind : ∀ a b : ℝ, a • p + b • q = 0 → a = 0 ∧ b = 0) :
    ∃ x, p x = 0 ∧ q x = 1 := by
  obtain ⟨a,ha⟩ := dual_unit p (by
    intro h
    exact one_ne_zero (ind 1 0 (by rw [one_smul,zero_smul,add_zero,h])).1)
  obtain ⟨c,hc⟩ := dual_unit ((-(q a)) • p + (1:ℝ) • q)
    (fun h => one_ne_zero (ind _ _ h).2)
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at hc
  refine ⟨c - p c • a,?_,?_⟩
  · rw [map_sub,map_smul,smul_eq_mul,ha,mul_one,sub_self]
  · rw [map_sub,map_smul,smul_eq_mul]
    linear_combination hc

/-- The real ground Hessian pairs with the two selected polarizations
by the symmetric product of the frequency and the right covectors.
The shift and both tests are fixed before choosing the observation point. -/
theorem exterior_projection_directions
    (ξ p q : StrongDual ℝ X) (nz : ξ ≠ 0)
    (ind : ∀ a b : ℝ, a • p + b • q = 0 → a = 0 ∧ b = 0) :
    ∃ u v w : X, ξ u = 1 ∧
      let paired := fun (b : StrongDual ℝ X) (y : X) =>
        (1/2:ℝ)*(ξ u * b y + ξ y * b u)
      paired p v + ξ v * paired p u = 1 ∧ paired q v + ξ v * paired q u = 0 ∧
      paired p w + ξ w * paired p u = 0 ∧ paired q w + ξ w * paired q u = 1 := by
  obtain ⟨u,hu⟩ := dual_unit ξ nz
  obtain ⟨a,ha,ha'⟩ := dual_second p q ind
  obtain ⟨b,hb,hb'⟩ := dual_second q p (fun x y eq => by
    have hit := ind y x ((add_comm _ _).trans eq)
    exact ⟨hit.2,hit.1⟩)
  let v := fun x => (2:ℝ) • x - ((3/2:ℝ)*ξ x) • u
  refine ⟨u,v b,v a,hu,?_⟩
  intro paired
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [paired,v,map_sub,map_smul,smul_eq_mul,hu,ha,ha',hb,hb'] <;> ring

private theorem linear_projection_test
    (k t s c p r R₀ R₁ H₀ H₁ Q₀ Q₁ : ℝ)
    (hs : |s| ≤ 1) (hc : |c| ≤ 1)
    (eq : p = r-k*(s*R₀+c*R₁)) (eq₀ : Q₀ = R₀-t*H₀) (eq₁ : Q₁ = R₁-t*H₁) :
    |k*t*(s*H₀+c*H₁)| ≤ |p| + |r| + |k|*(|Q₀|+|Q₁|) := by
  have split : k*t*(s*H₀+c*H₁) = -p+r+(-(k*(s*Q₀+c*Q₁))) := by
    rw [eq,eq₀,eq₁]
    ring
  rw [split]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  rw [abs_neg,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg k)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hs
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hc

/-- A lower bound for the two real projection measurements on the same
outer point. Here J and D are the actual derivatives at that point.
The Hessian pairings H and K are evaluated at the packet center. -/
theorem exterior_projection_floor
    (ξ : StrongDual ℝ X) (u v w : X) (unit : ξ u = 1)
    (H K : X → ℝ) (hv : H v + ξ v * H u = 1) (kv : K v + ξ v * K u = 0)
    (hw : H w + ξ w * H u = 0) (kw : K w + ξ w * K u = 1)
    (σ t k θ : ℝ) (a b : V) (ref field : X →L[ℝ] V) (f g : X → ℝ)
    (wave : ∀ y, field y = (f y-k*ξ y*Real.sin θ) • a + (g y-k*ξ y*Real.cos θ) • b) :
    let A := fun y => σ⁻¹ * inner ℝ (ref y) a
    let B := fun y => σ⁻¹ * inner ℝ (ref y) b
    let remA := fun y => A y - t*H y
    let remB := fun y => B y - t*K y
    let err := fun y => f y*A u + f u*A y + g y*B u + g u*B y
    let projection := fun y => σ⁻¹ *
      (inner ℝ (ref u) (field y) + inner ℝ (ref y) (field u))
    let fee := fun y => |projection y| + |err y| +
      |k|*(|remA y+ξ y*remA u|+|remB y+ξ y*remB u|)
    |k*t| ≤ fee v + fee w := by
  intro A B remA remB err projection fee
  have test (y : X) :
      |k*t*(Real.sin θ*(H y+ξ y*H u)+Real.cos θ*(K y+ξ y*K u))| ≤ fee y := by
    refine linear_projection_test k t (Real.sin θ) (Real.cos θ) (projection y) (err y)
      (A y+ξ y*A u) (B y+ξ y*B u) _ _ _ _
      (Real.abs_sin_le_one θ) (Real.abs_cos_le_one θ) ?_ ?_ ?_
    · simp only [projection,err,A,B,wave y,wave u,unit,inner_add_right,real_inner_smul_right]
      ring
    · dsimp only [remA]
      ring
    · dsimp only [remB]
      ring
  have vtest := test v
  have wtest := test w
  rw [hv,kv,mul_one,mul_zero,add_zero,abs_mul] at vtest
  rw [hw,kw,mul_zero,mul_one,zero_add,abs_mul] at wtest
  have angle : 1 ≤ |Real.sin θ| + |Real.cos θ| := by
    have s := mul_le_of_le_one_left (abs_nonneg (Real.sin θ)) (Real.abs_sin_le_one θ)
    have c := mul_le_of_le_one_left (abs_nonneg (Real.cos θ)) (Real.abs_cos_le_one θ)
    rw [← sq,sq_abs] at s c
    exact (Real.sin_sq_add_cos_sq θ).symm.trans_le (add_le_add s c)
  exact (le_mul_of_one_le_right (abs_nonneg (k*t)) angle).trans
    ((mul_add _ _ _).trans_le (add_le_add vtest wtest))

#print axioms exterior_projection_directions
#print axioms exterior_projection_floor
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
