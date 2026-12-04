import CriticalEmbedding.Installation.TangentPrimitive
import CriticalEmbedding.Installation.TangentGramJets

/-!
# Tangent primitive strain and the full native metric increment

In TeX 2098–2106 and 2134–2141 the dual lift is built from the actual old
map. Its slow linear strain retains the tangential coordinate Hessian. The
fast strain and the entire quadratic remainder below use this same lift,
including both ordered cross terms with an additional native position.
-/

set_option autoImplicit false
noncomputable section

open GlobalEmbedding.Paper
open scoped ContDiff

namespace CriticalEmbedding.Installation.InitialTangentBounds

open TangentPrimitive TangentGramJets FirstJetClass DonorGramJets NormalStrain

variable {n N : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

/-- The tangent projection is taken onto the range of the old physical jet.
The formula keeps both covector derivatives and the connection term. -/
theorem slowStrain_eq_tangentHessian (P : X → V) (ξ : X → StrongDual ℝ X) (θ : X → ℝ)
    (x v w : X) :
    let T := LinearMap.range (fderiv ℝ P x).toLinearMap
    slowStrain P ξ θ x v w =
      Real.sin (θ x) * ((fderiv ℝ ξ x v) w + (fderiv ℝ ξ x w) v) -
        2 * inner ℝ (T.starProjection (fderiv ℝ (fderiv ℝ P) x v w)) (sinePosition P ξ θ x) := by
  intro T
  have hY : sinePosition P ξ θ x ∈ T :=
    T.smul_mem _ (dualTangentLift_mem_range (fderiv ℝ P x) (ξ x))
  have hz := T.starProjection_inner_eq_zero (fderiv ℝ (fderiv ℝ P) x v w) _ hY
  rw [inner_sub_left, sub_eq_zero] at hz
  unfold slowStrain
  rw [hz]

private theorem norm_pair_le_unit {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (D : A →L[ℝ] B →L[ℝ] C) (v : A) (w : B) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖D v w‖ ≤ ‖D‖ := by
  calc
    _ ≤ ‖D v‖ * ‖w‖ := (D v).le_opNorm w
    _ ≤ ‖D v‖ * 1 := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    _ ≤ ‖D‖ * 1 := mul_le_mul_of_nonneg_right
      ((D.le_opNorm v).trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hv (norm_nonneg D))) zero_le_one
    _ = _ := mul_one _

/-- A pointwise price for the slow linear error on two arbitrary unit slots.
The lower singular-value floor controls the actual tangent lift. The
Hessian price is required only for its tangent part in the slots tested. -/
theorem slowStrain_unit_bound (P : X → V) (ξ : X → StrongDual ℝ X) (θ : X → ℝ)
    {B a : ℝ} (ha : 0 < a) (x v w : X) (hjet : fderiv ℝ P x ∈ firstJets B a)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    let T := LinearMap.range (fderiv ℝ P x).toLinearMap
    |slowStrain P ξ θ x v w| ≤ 2 * (‖fderiv ℝ ξ x‖ +
      ‖T.starProjection (fderiv ℝ (fderiv ℝ P) x v w)‖ * (‖ξ x‖ / a)) := by
  intro T
  have hY : ‖sinePosition P ξ θ x‖ ≤ ‖ξ x‖ / a := by
    rw [sinePosition, norm_smul, Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _)).trans
    change 1 * ‖dualTangentLift (fderiv ℝ P x) (ξ x)‖ ≤ _
    rw [one_mul]
    exact norm_dualTangentLift_le hjet ha (ξ x)
  have hvw : |(fderiv ℝ ξ x v) w| ≤ ‖fderiv ℝ ξ x‖ :=
    norm_pair_le_unit (fderiv ℝ ξ x) v w hv hw
  have hwv : |(fderiv ℝ ξ x w) v| ≤ ‖fderiv ℝ ξ x‖ :=
    norm_pair_le_unit (fderiv ℝ ξ x) w v hw hv
  have hsum := (abs_add_le ((fderiv ℝ ξ x v) w) ((fderiv ℝ ξ x w) v)).trans (add_le_add hvw hwv)
  have hcov := mul_le_mul (Real.abs_sin_le_one (θ x)) hsum (abs_nonneg _) zero_le_one
  let H := T.starProjection (fderiv ℝ (fderiv ℝ P) x v w)
  have hH := (abs_real_inner_le_norm H (sinePosition P ξ θ x)).trans
    (mul_le_mul_of_nonneg_left hY (norm_nonneg _))
  rw [slowStrain_eq_tangentHessian]
  have hab (p q : ℝ) : |p-q| ≤ |p| + |q| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le p q
  apply (hab _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  change _ + 2 * |inner ℝ H (sinePosition P ξ θ x)| ≤ _
  linarith

private theorem gram_pair_eq (P : X → V) (x v w : X) :
    coordinateGram P x v w = inner ℝ (fderiv ℝ P x v) (fderiv ℝ P x w) :=
  (gramOperator_pair P x v w).symm.trans ((fderiv ℝ P x).adjoint_inner_right _ _)

/-- One exact identity on the full graph: the old map sees the fast strain
and its connection; the accumulated main position sees the two cross terms
with the tangent velocity and its remaining self-Gram. -/
theorem full_divided_metric_increment (P Z : X → V) (ξ : X → StrongDual ℝ X)
    (θ : X → ℝ) {μ : ℝ} (hμ : 0 < μ) (x v w : X)
    (hP : ContDiffAt ℝ 2 P x) (hZ : DifferentiableAt ℝ Z x)
    (hξ : DifferentiableAt ℝ ξ x) (hθ : DifferentiableAt ℝ θ x)
    (hinj : Function.Injective (fderiv ℝ P x)) :
    let Y := sinePosition P ξ θ
    (coordinateGram ((P + μ • Z) + μ^2 • Y) x v w - coordinateGram (P + μ • Z) x v w) / μ^2 =
      Real.cos (θ x) * (fderiv ℝ θ x v * ξ x w + fderiv ℝ θ x w * ξ x v) +
        slowStrain P ξ θ x v w + inner ℝ v (dividedChange Z Y μ x w) := by
  intro Y
  have hdP : DifferentiableAt ℝ P x := hP.differentiableAt (by norm_num)
  have hdZ := hZ.const_smul μ
  have hdY : DifferentiableAt ℝ Y x := hθ.sin.smul (coefficient_differentiableAt P ξ x hP hξ hinj)
  have hdS := hdY.const_smul (μ^2)
  rw [← sinePosition_mixed_strain P ξ θ x v w hP hξ hθ hinj, dividedChange_pair]
  simp only [gram_pair_eq, fderiv_add (hdP.add hdZ) hdS, fderiv_add hdP hdZ,
    fderiv_add hdZ hdS, fderiv_const_smul hZ, fderiv_const_smul hdY, add_apply,
    smul_apply, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  dsimp only [Y]
  field_simp
  ring

private theorem orderedGram_pair_bound (P W : X → V) (x v w : X)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |inner ℝ v (orderedGram P W x w)| ≤ ‖fderiv ℝ P x‖ * ‖fderiv ℝ W x‖ := by
  change |inner ℝ v ((fderiv ℝ P x).adjoint (fderiv ℝ W x w))| ≤ _
  rw [ContinuousLinearMap.adjoint_inner_right]
  apply (abs_real_inner_le_norm _ _).trans
  have hu (L : X →L[ℝ] V) (z : X) (hz : ‖z‖ ≤ 1) : ‖L z‖ ≤ ‖L‖ := by
    calc
      _ ≤ ‖L‖ * ‖z‖ := L.le_opNorm z
      _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      _ = _ := mul_one _
  exact mul_le_mul (hu _ _ hv) (hu _ _ hw) (norm_nonneg _) (norm_nonneg _)

/-- The full remainder after removing the modeled fast payment, for every
positive slope. The two ordered products contribute at order mu and the
entire self-Gram at order mu squared in the divided metric. -/
theorem full_divided_remainder_unit_bound (P Z : X → V) (ξ : X → StrongDual ℝ X)
    (θ : X → ℝ) {μ B a : ℝ} (hμ : 0 < μ) (ha : 0 < a) (x v w : X)
    (hP : ContDiffAt ℝ 2 P x) (hZ : DifferentiableAt ℝ Z x)
    (hξ : DifferentiableAt ℝ ξ x) (hθ : DifferentiableAt ℝ θ x)
    (hjet : fderiv ℝ P x ∈ firstJets B a) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    let Y := sinePosition P ξ θ
    let T := LinearMap.range (fderiv ℝ P x).toLinearMap
    |(coordinateGram ((P + μ • Z) + μ^2 • Y) x v w - coordinateGram (P + μ • Z) x v w) / μ^2 -
      Real.cos (θ x) * (fderiv ℝ θ x v * ξ x w + fderiv ℝ θ x w * ξ x v)| ≤
      2 * (‖fderiv ℝ ξ x‖ + ‖T.starProjection (fderiv ℝ (fderiv ℝ P) x v w)‖ * (‖ξ x‖ / a)) +
      μ * (2 * ‖fderiv ℝ Z x‖ * ‖fderiv ℝ Y x‖) + μ^2 * ‖fderiv ℝ Y x‖^2 := by
  intro Y T
  have hi := UniformPolar.injective_of_lower (fderiv ℝ P x) a ha hjet.2
  have hdY : DifferentiableAt ℝ Y x := hθ.sin.smul (coefficient_differentiableAt P ξ x hP hξ hi)
  rw [full_divided_metric_increment P Z ξ θ hμ x v w hP hZ hξ hθ hi]
  rw [show ∀ p q z : ℝ, p + q + z - p = q + z by intros; ring]
  apply (abs_add_le _ _).trans
  have hslow := slowStrain_unit_bound P ξ θ ha x v w hjet hv hw
  have hp := orderedGram_pair_bound Z Y x v w hv hw
  have hq := orderedGram_pair_bound Y Z x v w hv hw
  have ht := orderedGram_pair_bound Y Y x v w hv hw
  rw [dividedChange_eq Z Y hμ.ne' x hZ hdY]
  simp only [add_apply, smul_apply, inner_add_right,
    real_inner_smul_right]
  apply (add_le_add hslow (abs_add_le _ _)).trans
  rw [abs_mul, abs_mul, abs_of_pos hμ, abs_of_nonneg (sq_nonneg μ)]
  apply (add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hp hq)) hμ.le)
    (mul_le_mul_of_nonneg_left ht (sq_nonneg μ)))).trans_eq
  ring


/-- Numerical prices are fixed before the old graph, phases, and slope. Actual
profile jet bounds on the same observation set control both Gram velocities.
A supplied small factor on the old tangential Hessian and the covector
derivative prices the slow linear strain independently of the slope. -/
theorem full_divided_remainder_of_profile_bounds (a Q L H U V₁ : ℝ)
    (ha : 0 < a)
    {B : ℝ} (P Z : X → V) (ξ : X → StrongDual ℝ X) (θ : X → ℝ)
    (S : Set X) (J : ℕ)
    (hZjets : WeightedJetBound (J+1) nativeScale S Z U)
    (hYjets : WeightedJetBound (J+1) nativeScale S (sinePosition P ξ θ) V₁)
    {μ d : ℝ} (hμ : 0 < μ)
    (x v w : X) (hx : x ∈ S) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hP : ContDiffAt ℝ 2 P x) (hZ : DifferentiableAt ℝ Z x)
    (hξ : DifferentiableAt ℝ ξ x) (hθ : DifferentiableAt ℝ θ x)
    (hjet : fderiv ℝ P x ∈ firstJets B a)
    (hp : ‖ξ x‖ ≤ Q) (hdp : ‖fderiv ℝ ξ x‖ ≤ d*L)
    (hconn : ‖(LinearMap.range (fderiv ℝ P x).toLinearMap).starProjection
      (fderiv ℝ (fderiv ℝ P) x v w)‖ ≤ d*H) :
    let Y := sinePosition P ξ θ
    |(coordinateGram ((P + μ • Z) + μ^2 • Y) x v w - coordinateGram (P + μ • Z) x v w) / μ^2 -
      Real.cos (θ x) * (fderiv ℝ θ x v * ξ x w + fderiv ℝ θ x w * ξ x v)| ≤
      d * (2 * (L + H * (Q / a))) + μ * (2 * U * V₁) + μ^2 * V₁^2 := by
  intro Y
  have hzu : ‖fderiv ℝ Z x‖ ≤ U := by
    simpa [nativeScale, norm_iteratedFDeriv_one] using hZjets.2 1 (by omega) x hx
  have hyu : ‖fderiv ℝ Y x‖ ≤ V₁ := by
    simpa [Y, nativeScale, norm_iteratedFDeriv_one] using hYjets.2 1 (by omega) x hx
  have hslow := add_le_add hdp (mul_le_mul hconn (div_le_div_of_nonneg_right hp ha.le)
    (div_nonneg (norm_nonneg _) ha.le) ((norm_nonneg _).trans hconn))
  have hm := mul_le_mul (mul_le_mul_of_nonneg_left hzu (by norm_num : (0:ℝ) ≤ 2))
    hyu (norm_nonneg _) (mul_nonneg (by norm_num) hZjets.1)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hyu 2
  apply (full_divided_remainder_unit_bound P Z ξ θ hμ ha x v w hP hZ hξ hθ hjet hv hw).trans
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hslow (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hm hμ.le)) (mul_le_mul_of_nonneg_left hs (sq_nonneg μ))).trans_eq
  ring

#print axioms full_divided_remainder_of_profile_bounds
#print axioms slowStrain_eq_tangentHessian
#print axioms slowStrain_unit_bound
#print axioms full_divided_metric_increment
#print axioms full_divided_remainder_unit_bound

end CriticalEmbedding.Installation.InitialTangentBounds
