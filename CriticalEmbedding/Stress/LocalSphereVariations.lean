import CriticalEmbedding.Stress.SpherePaths
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Smooth supported variations of the actual slow coefficient field

In a slow bundle chart use a single, fixed displacement H from the nominated
fiber. At all other slow points subtract its radial component for the current
coefficient before multiplying by a smooth cutoff. All energy pairings use
the same four orthonormal input coordinates, including across zero cutoff.
-/

namespace CriticalEmbedding.Stress

open scoped BigOperators InnerProductSpace
noncomputable section

variable {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Extend one fixed chart displacement to a tangent along the given field. -/
def supportedCoefficientTangent (R χ : X → ℝ)
    (A : X → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] V)
    (H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] V) (x : X) :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] V :=
  χ x • (H - (coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A x) H / (R x)^2) • A x)

/-- The same operator is used for every input direction at the given slow point. -/
def supportedCoefficientPath (R χ : X → ℝ)
    (A : X → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] V)
    (H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] V) (t : ℝ) (x : X) :=
  coefficientSpherePath (R x) (A x) (supportedCoefficientTangent R χ A H x) t

variable (R χ : X → ℝ) (A : X → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] V)
  (H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] V)

theorem supportedCoefficientTangent_radial (x : X) (hR : 0 < R x)
    (hA : (∑ i : Fin 4, ‖A x (EuclideanSpace.single i 1)‖ ^ 2) = (R x)^2) :
    coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A x)
      (supportedCoefficientTangent R χ A H x) = 0 := by
  let L := coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A x)
  have hself : L (A x) = (R x)^2 := by
    change (∑ i, ⟪A x (EuclideanSpace.basisFun (Fin 4) ℝ i),
                   A x (EuclideanSpace.basisFun (Fin 4) ℝ i)⟫_ℝ) = (R x)^2
    simpa only [EuclideanSpace.basisFun_apply, real_inner_self_eq_norm_sq] using hA
  change L (χ x • (H - (L H / (R x)^2) • A x)) = 0
  simp only [map_smul, map_sub, hself, smul_eq_mul,
    div_mul_cancel₀ _ (pow_ne_zero 2 hR.ne'), sub_self, mul_zero]

theorem supportedCoefficientPath_energy (x : X) (hR : 0 < R x)
    (hA : (∑ i : Fin 4, ‖A x (EuclideanSpace.single i 1)‖ ^ 2) = (R x)^2) (t : ℝ) :
    (∑ i : Fin 4, ‖supportedCoefficientPath R χ A H t x (EuclideanSpace.single i 1)‖ ^ 2)
      = (R x)^2 :=
  coefficientSpherePath_energy hR _ _ hA (supportedCoefficientTangent_radial R χ A H x hR hA) t

theorem supportedCoefficientPath_initial (x : X) (hR : 0 < R x) :
    supportedCoefficientPath R χ A H 0 x = A x :=
  coefficientSpherePath_zero hR _ _

theorem supportedCoefficientPath_eq_of_cutoff_zero (x : X) (hR : 0 < R x)
    (hχ : χ x = 0) (t : ℝ) : supportedCoefficientPath R χ A H t x = A x := by
  simp [supportedCoefficientPath, supportedCoefficientTangent, hχ, coefficientSpherePath,
    columnEnergy, energyRadiusFactor, Real.sqrt_sq hR.le, hR.ne']

theorem supportedCoefficientPath_changed_subset (hR : ∀ x, 0 < R x) (t : ℝ) :
    {x | supportedCoefficientPath R χ A H t x ≠ A x} ⊆ Function.support χ := by
  intro x h
  change χ x ≠ 0
  intro hχ
  exact h (supportedCoefficientPath_eq_of_cutoff_zero R χ A H x (hR x) hχ t)

theorem supportedCoefficientPath_center_derivative (x₀ : X) (hR : 0 < R x₀)
    (hχ : χ x₀ = 1)
    (htan : coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A x₀) H = 0)
    (r : EuclideanSpace ℝ (Fin 4)) :
    HasDerivAt (fun t => supportedCoefficientPath R χ A H t x₀ r) (H r) 0 := by
  have he : supportedCoefficientTangent R χ A H x₀ = H := by
    simp [supportedCoefficientTangent, hχ, htan]
  simpa only [supportedCoefficientPath, he] using
    coefficientSpherePath_hasDerivAt hR (A x₀) (supportedCoefficientTangent R χ A H x₀) r

section Smooth

variable [NormedAddCommGroup X] [NormedSpace ℝ X] (n : WithTop ℕ∞)

theorem supportedCoefficientTangent_contDiff (hR : ∀ x, 0 < R x)
    (hRs : ContDiff ℝ n R) (hχ : ContDiff ℝ n χ)
    (hA : ∀ u, ContDiff ℝ n (fun x => A x u)) (u : EuclideanSpace ℝ (Fin 4)) :
    ContDiff ℝ n (fun x => supportedCoefficientTangent R χ A H x u) := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have hg : ContDiff ℝ n (fun x => coefficientRadial e (A x) H) := by
    change ContDiff ℝ n (fun x => ∑ i, ⟪A x (e i), H (e i)⟫_ℝ)
    exact ContDiff.sum fun i _ => (hA (e i)).inner ℝ contDiff_const
  have hd := hg.div (hRs.pow 2) fun x => pow_ne_zero 2 (hR x).ne'
  exact hχ.smul (contDiff_const.sub (hd.smul (hA u)))

/-- Joint smoothness in time and the slow chart on every input of the original operator. -/
theorem supportedCoefficientPath_contDiff (hR : ∀ x, 0 < R x)
    (hRs : ContDiff ℝ n R) (hχ : ContDiff ℝ n χ)
    (hA : ∀ u, ContDiff ℝ n (fun x => A x u)) (u : EuclideanSpace ℝ (Fin 4)) :
    ContDiff ℝ n (fun z : ℝ × X => supportedCoefficientPath R χ A H z.1 z.2 u) := by
  let T := supportedCoefficientTangent R χ A H
  let q := fun x => columnEnergy (fun i : Fin 4 => T x (EuclideanSpace.single i 1))
  have ht (v) : ContDiff ℝ n (fun x => T x v) :=
    supportedCoefficientTangent_contDiff R χ A H n hR hRs hχ hA v
  have hq : ContDiff ℝ n q :=
    ContDiff.sum fun i _ => (ht (EuclideanSpace.single i 1)).norm_sq ℝ
  have hrad : ContDiff ℝ n (fun z : ℝ × X => (R z.2)^2 + z.1^2 * q z.2) :=
    ((hRs.comp contDiff_snd).pow 2).add ((contDiff_fst.pow 2).mul (hq.comp contDiff_snd))
  have hp (z : ℝ × X) : 0 < (R z.2)^2 + z.1^2 * q z.2 :=
    add_pos_of_pos_of_nonneg (pow_pos (hR z.2) 2)
      (mul_nonneg (sq_nonneg _) (columnEnergy_nonneg _))
  have hf := (hRs.comp (contDiff_snd (E := ℝ))).div
    (hrad.sqrt fun z => (hp z).ne') fun z => (Real.sqrt_pos.2 (hp z)).ne'
  exact hf.smul (((hA u).comp contDiff_snd).add (contDiff_fst.smul ((ht u).comp contDiff_snd)))

/-- Joint smoothness of the complete four-column tuple. -/
theorem supportedCoefficientPath_columns_contDiff (hR : ∀ x, 0 < R x)
    (hRs : ContDiff ℝ n R) (hχ : ContDiff ℝ n χ)
    (hA : ∀ u, ContDiff ℝ n (fun x => A x u)) :
    ContDiff ℝ n (fun z : ℝ × X => fun i : Fin 4 =>
      supportedCoefficientPath R χ A H z.1 z.2 (EuclideanSpace.single i 1)) :=
  contDiff_pi.mpr fun i =>
    supportedCoefficientPath_contDiff R χ A H n hR hRs hχ hA (EuclideanSpace.single i 1)

end Smooth

section Ball

open scoped ContDiff

/-- A genuine bump in any prescribed chart ball yields a smooth calibrated
variation. The chosen center tangent H is the only displacement input. -/
theorem exists_ball_supported_coefficient_path {B : Type*}
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] (x₀ : B) (ρ : ℝ) (hρ : 0 < ρ)
    (R : B → ℝ) (A : B → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] V)
    (H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] V)
    (hR : ∀ x, 0 < R x) (hRs : ContDiff ℝ ∞ R)
    (hAs : ∀ u, ContDiff ℝ ∞ (fun x => A x u))
    (hA : ∀ x, (∑ i : Fin 4, ‖A x (EuclideanSpace.single i 1)‖ ^ 2) = (R x)^2)
    (hH : coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A x₀) H = 0) :
    ∃ P : ℝ → B → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] V,
      (∀ x, P 0 x = A x) ∧
      (∀ t x, ρ ≤ dist x x₀ → P t x = A x) ∧
      (∀ t x, (∑ i : Fin 4, ‖P t x (EuclideanSpace.single i 1)‖ ^ 2) = (R x)^2) ∧
      (∀ u, ContDiff ℝ ∞ (fun z : ℝ × B => P z.1 z.2 u)) ∧
      ∀ u, HasDerivAt (fun t => P t x₀ u) (H u) 0 := by
  let χ : ContDiffBump x₀ := ⟨ρ/2, ρ, half_pos hρ, half_lt_self hρ⟩
  refine ⟨supportedCoefficientPath R χ A H, fun x => supportedCoefficientPath_initial _ _ _ _ _ (hR x),
    ?_, fun t x => supportedCoefficientPath_energy _ _ _ _ x (hR x) (hA x) t, ?_, ?_⟩
  · intro t x hx
    exact supportedCoefficientPath_eq_of_cutoff_zero R χ A H x (hR x) (χ.zero_of_le_dist hx) t
  · intro u
    exact supportedCoefficientPath_contDiff R χ A H ∞ hR hRs χ.contDiff hAs u
  · intro u
    have hχ : χ x₀ = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)
    exact supportedCoefficientPath_center_derivative R χ A H x₀ (hR x₀) hχ hH u

end Ball

#print axioms exists_ball_supported_coefficient_path
#print axioms supportedCoefficientTangent_radial
#print axioms supportedCoefficientPath_energy
#print axioms supportedCoefficientPath_initial
#print axioms supportedCoefficientPath_eq_of_cutoff_zero
#print axioms supportedCoefficientPath_changed_subset
#print axioms supportedCoefficientPath_center_derivative
#print axioms supportedCoefficientTangent_contDiff
#print axioms supportedCoefficientPath_contDiff
#print axioms supportedCoefficientPath_columns_contDiff

end
end CriticalEmbedding.Stress
