import CriticalEmbedding.Correction.Phase1.InterfaceChecks

/-! Actual first derivative and complete metric strain of the four-term
position in manuscript lines 3103–3108 and 3252–3275. -/

noncomputable section
set_option autoImplicit false
open Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff RealInnerProductSpace

namespace CriticalEmbedding.Correction.Phase1

universe uE uH uM
variable {E : Type uE} {H : Type uH} {M : Type uM}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {N : ℕ}

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

local notation "Ambient" => EuclideanSpace ℝ (Fin N)

/-- The native position in line 3105, with B = Y + P and C = Z + R. -/
def quarticPosition (t : ℝ) (A B C D : M → Ambient) : M → Ambient :=
  t • A + t^2 • B + t^3 • C + t^4 • D

/-- Actual derivative expressed in the fixed ambient vector space. -/
abbrev actualVelocity (F : M → Ambient) (x : M) : TangentSpace I x →L[ℝ] Ambient :=
  (tangentSpaceCastModel 𝓘(ℝ, Ambient) (F x)).toContinuousLinearMap.comp
    (mfderiv I 𝓘(ℝ, Ambient) F x)

/-- Pull the actual differential back along the supplied coordinate-direction map.
A material chart supplies this map from the derivative of its inverse. -/
abbrev modelVelocity (F : M → Ambient) (x : M) (ξ : Z →L[ℝ] TangentSpace I x) : Z →L[ℝ] Ambient :=
  (actualVelocity (I := I) F x).comp ξ

/-- All four first derivatives are taken on the same position. -/
theorem quarticPosition_velocity (t : ℝ) (A B C D : M → Ambient)
    (hA : ContMDiff I 𝓘(ℝ, Ambient) ∞ A) (hB : ContMDiff I 𝓘(ℝ, Ambient) ∞ B)
    (hC : ContMDiff I 𝓘(ℝ, Ambient) ∞ C) (hD : ContMDiff I 𝓘(ℝ, Ambient) ∞ D) (x : M) :
    actualVelocity (I := I) (quarticPosition t A B C D) x =
      t • actualVelocity (I := I) A x + t^2 • actualVelocity (I := I) B x +
      t^3 • actualVelocity (I := I) C x + t^4 • actualVelocity (I := I) D x := by
  have h₁ := contMDiff_const_rescale A hA t
  have h₂ := contMDiff_const_rescale B hB (t^2)
  have h₃ := contMDiff_const_rescale C hC (t^3)
  have h₄ := contMDiff_const_rescale D hD (t^4)
  unfold actualVelocity quarticPosition
  rw [ambientDerivative_add _ _ ((h₁.add h₂).add h₃) h₄,
    ambientDerivative_add _ _ (h₁.add h₂) h₃, ambientDerivative_add _ _ h₁ h₂,
    ambientDerivative_const_rescale A hA, ambientDerivative_const_rescale B hB,
    ambientDerivative_const_rescale C hC, ambientDerivative_const_rescale D hD]

private theorem norm_weighted_four_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (t : ℝ) (a b c d : Y) :
    ‖t • a + t^2 • b + t^3 • c + t^4 • d‖ ≤
      |t| * ‖a‖ + |t|^2*‖b‖ + |t|^3*‖c‖ + |t|^4*‖d‖ := by
  calc
    _ ≤ ‖t • a‖ + ‖t^2 • b‖ + ‖t^3 • c‖ + ‖t^4 • d‖ :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ = _ := by simp only [norm_smul, Real.norm_eq_abs, abs_pow]

omit [TopologicalSpace M] in
/-- The placement bound uses the same four fields as the velocity and metric. -/
theorem norm_quarticPosition_le (t : ℝ) (A B C D : M → Ambient) (x : M) :
    ‖quarticPosition t A B C D x‖ ≤
      |t| * ‖A x‖ + |t|^2*‖B x‖ + |t|^3*‖C x‖ + |t|^4*‖D x‖ :=
  norm_weighted_four_le t (A x) (B x) (C x) (D x)

/-- The first derivative bound retains the cost of each velocity coefficient. -/
theorem norm_quarticPosition_velocity_le (t : ℝ) (A B C D : M → Ambient)
    (hA : ContMDiff I 𝓘(ℝ, Ambient) ∞ A) (hB : ContMDiff I 𝓘(ℝ, Ambient) ∞ B)
    (hC : ContMDiff I 𝓘(ℝ, Ambient) ∞ C) (hD : ContMDiff I 𝓘(ℝ, Ambient) ∞ D) (x : M) (ξ : Z →L[ℝ] TangentSpace I x) :
    ‖modelVelocity (I := I) (quarticPosition t A B C D) x ξ‖ ≤
      |t| * ‖modelVelocity (I := I) A x ξ‖ + |t|^2 * ‖modelVelocity (I := I) B x ξ‖ +
      |t|^3 * ‖modelVelocity (I := I) C x ξ‖ + |t|^4 * ‖modelVelocity (I := I) D x ξ‖ := by
  simp only [modelVelocity, quarticPosition_velocity t A B C D hA hB hC hD,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp]
  exact norm_weighted_four_le t _ _ _ _

/-- All coefficients of strain through weight four. -/
def quarticLowStrain (t μ : ℝ) (F A B C D : M → Ambient) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  t • linearStrain (I := I) μ F A x +
  t^2 • (linearStrain (I := I) μ F B x + inducedMetric (I := I) A x) +
  t^3 • (linearStrain (I := I) μ F C x + metricCrossTerm (I := I) A B x) +
  t^4 • (linearStrain (I := I) μ F D x + metricCrossTerm (I := I) A C x +
    inducedMetric (I := I) B x)

/-- Actual pairings of weights five through eight. -/
def quarticRemainder (t : ℝ) (A B C D : M → Ambient) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  t^5 • (metricCrossTerm (I := I) A D x + metricCrossTerm (I := I) B C x) +
  t^6 • (metricCrossTerm (I := I) B D x + inducedMetric (I := I) C x) +
  t^7 • metricCrossTerm (I := I) C D x + t^8 • inducedMetric (I := I) D x

private theorem actual_cross_apply (A B : M → Ambient) (x : M) (u v : TangentSpace I x) :
    metricCrossTerm (I := I) A B x u v =
      ⟪actualVelocity (I := I) A x u, actualVelocity (I := I) B x v⟫ +
      ⟪actualVelocity (I := I) B x u, actualVelocity (I := I) A x v⟫ := rfl

private theorem actual_gram_apply (A : M → Ambient) (x : M) (u v : TangentSpace I x) :
    inducedMetric (I := I) A x u v =
      ⟪actualVelocity (I := I) A x u, actualVelocity (I := I) A x v⟫ := rfl

/-- Exact full strain, as an equality of tangent bilinear forms. -/
theorem actual_quartic_strain_expansion (t μ : ℝ) (F A B C D : M → Ambient)
    (hA : ContMDiff I 𝓘(ℝ, Ambient) ∞ A) (hB : ContMDiff I 𝓘(ℝ, Ambient) ∞ B)
    (hC : ContMDiff I 𝓘(ℝ, Ambient) ∞ C) (hD : ContMDiff I 𝓘(ℝ, Ambient) ∞ D) (x : M) :
    linearStrain (I := I) μ F (quarticPosition t A B C D) x +
      inducedMetric (I := I) (quarticPosition t A B C D) x =
      quarticLowStrain (I := I) t μ F A B C D x + quarticRemainder (I := I) t A B C D x := by
  ext u v
  simp only [quarticLowStrain, quarticRemainder, linearStrain,
    LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, actual_cross_apply, actual_gram_apply,
    quarticPosition_velocity t A B C D hA hB hC hD, add_apply,
    smul_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  ring

/-- Residual for the same position and the original symmetric forcing. -/
theorem comparisonResidual_quarticPosition (h t μ : ℝ) (F A B C D : M → Ambient)
    (T : SymmetricTensorSection (I := I) (M := M))
    (hA : ContMDiff I 𝓘(ℝ, Ambient) ∞ A) (hB : ContMDiff I 𝓘(ℝ, Ambient) ∞ B)
    (hC : ContMDiff I 𝓘(ℝ, Ambient) ∞ C) (hD : ContMDiff I 𝓘(ℝ, Ambient) ∞ D) (x : M) :
    comparisonResidual (I := I) h μ T F (quarticPosition t A B C D) x =
      h • T.val x - quarticLowStrain (I := I) t μ F A B C D x -
        quarticRemainder (I := I) t A B C D x := by
  ext u v
  have he := DFunLike.congr_fun (DFunLike.congr_fun
    (actual_quartic_strain_expansion t μ F A B C D hA hB hC hD x) u) v
  change (h • T.val x - linearStrain (I := I) μ F (quarticPosition t A B C D) x -
    inducedMetric (I := I) (quarticPosition t A B C D) x) u v = _
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at he ⊢
  linarith only [he]

private theorem abs_inner_velocity_le (A B : M → Ambient) (x : M) (ξ : Z →L[ℝ] TangentSpace I x) (u v : Z) :
    |⟪actualVelocity (I := I) A x (ξ u), actualVelocity (I := I) B x (ξ v)⟫| ≤
      ‖modelVelocity (I := I) A x ξ‖ * ‖modelVelocity (I := I) B x ξ‖ * (‖u‖ * ‖v‖) := by
  calc
    _ ≤ _ := abs_real_inner_le_norm _ _
    _ ≤ (‖modelVelocity (I := I) A x ξ‖ * ‖u‖) * (‖modelVelocity (I := I) B x ξ‖ * ‖v‖) :=
      mul_le_mul ((modelVelocity (I := I) A x ξ).le_opNorm u)
        ((modelVelocity (I := I) B x ξ).le_opNorm v) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Cauchy–Schwarz bound on the full symmetrized cross tensor in two tangent directions. -/
theorem abs_metricCrossTerm_apply_le (A B : M → Ambient) (x : M) (ξ : Z →L[ℝ] TangentSpace I x) (u v : Z) :
    |metricCrossTerm (I := I) A B x (ξ u) (ξ v)| ≤
      2 * ‖modelVelocity (I := I) A x ξ‖ * ‖modelVelocity (I := I) B x ξ‖ * (‖u‖ * ‖v‖) := by
  rw [actual_cross_apply]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add (abs_inner_velocity_le A B x ξ u v) (abs_inner_velocity_le B A x ξ u v)
    _ = _ := by ring

private theorem weighted_four_abs_le (t : ℝ) {a b c d A B C D : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hd : |d| ≤ D) :
    |t^5*a + t^6*b + t^7*c + t^8*d| ≤ |t|^5*A + |t|^6*B + |t|^7*C + |t|^8*D := by
  calc
    _ ≤ |t^5*a| + |t^6*b| + |t^7*c| + |t^8*d| := by
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by
      simp only [abs_mul, abs_pow]
      gcongr

/-- The precise speed products for the high-order residual on this same position.
The bounds apply at every tangent pair, including unit tangent vectors. -/
theorem abs_quarticRemainder_apply_le (t : ℝ) (A B C D : M → Ambient) (x : M)
    (ξ : Z →L[ℝ] TangentSpace I x) (u v : Z) :
    let a := ‖modelVelocity (I := I) A x ξ‖
    let b := ‖modelVelocity (I := I) B x ξ‖
    let c := ‖modelVelocity (I := I) C x ξ‖
    let d := ‖modelVelocity (I := I) D x ξ‖
    |quarticRemainder (I := I) t A B C D x (ξ u) (ξ v)| ≤
      (|t|^5 * (2*a*d + 2*b*c) + |t|^6 * (2*b*d + c^2) +
       |t|^7 * (2*c*d) + |t|^8 * d^2) * (‖u‖ * ‖v‖) := by
  dsimp only
  simp only [quarticRemainder, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
  have h₅ := (abs_add_le _ _).trans (add_le_add
    (abs_metricCrossTerm_apply_le A D x ξ u v) (abs_metricCrossTerm_apply_le B C x ξ u v))
  have h₆ := (abs_add_le _ _).trans (add_le_add
    (abs_metricCrossTerm_apply_le B D x ξ u v) (abs_inner_velocity_le C C x ξ u v))
  have h₇ := abs_metricCrossTerm_apply_le C D x ξ u v
  have h₈ := abs_inner_velocity_le D D x ξ u v
  calc
    _ ≤ _ := weighted_four_abs_le t h₅ h₆ h₇ h₈
    _ = _ := by ring

#print axioms quarticPosition_velocity
#print axioms norm_quarticPosition_le
#print axioms norm_quarticPosition_velocity_le
#print axioms actual_quartic_strain_expansion
#print axioms comparisonResidual_quarticPosition
#print axioms abs_metricCrossTerm_apply_le
#print axioms abs_quarticRemainder_apply_le

end CriticalEmbedding.Correction.Phase1
