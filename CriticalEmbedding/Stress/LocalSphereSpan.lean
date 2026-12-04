import CriticalEmbedding.Stress.LocalSphereVariations
import Mathlib.LinearAlgebra.Dimension.Free

/-! # One finite coefficient library throughout a slow chart

On the plateau of a cutoff, radial projection fixes each current tangent.
Apply the same projection to a fixed basis of whole coefficient operators.
The resulting finite slow fields therefore span at every point of the plateau.
The parameter family consists of actual normalized operators, and a parameter
direction is chosen before evaluating its operator at any marked input.
-/

noncomputable section
namespace CriticalEmbedding.Stress

open scoped BigOperators InnerProductSpace
local notation "D₄" => EuclideanSpace ℝ (Fin 4)

variable {X V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (R χ : X → ℝ) (A : X → D₄ →ₗ[ℝ] V)

/-- At each slow point the supported extension is linear in the *fixed*
displacement used to generate it. -/
def chartTangentProjection (x : X) : (D₄ →ₗ[ℝ] V) →ₗ[ℝ] (D₄ →ₗ[ℝ] V) :=
  χ x • (LinearMap.id -
    ((R x)^2)⁻¹ • (coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A x)).smulRight (A x))

theorem chartTangentProjection_apply (x : X) (H : D₄ →ₗ[ℝ] V) :
    chartTangentProjection R χ A x H = supportedCoefficientTangent R χ A H x := by
  change χ x • (H - ((R x)^2)⁻¹ •
    (coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A x) H • A x)) = _
  simp only [supportedCoefficientTangent, smul_smul, div_eq_inv_mul]

theorem chartTangentProjection_fixes (x : X) (hx : χ x = 1) (K : D₄ →ₗ[ℝ] V)
    (hK : coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A x) K = 0) :
    chartTangentProjection R χ A x K = K := by
  simp [chartTangentProjection_apply, supportedCoefficientTangent, hx, hK]

variable [Fintype I] (b : Module.Basis I ℝ (D₄ →ₗ[ℝ] V))

/-- One linear map of finite parameters shared by all readings in this chart. -/
def chartParameterTangent (x : X) : (I → ℝ) →ₗ[ℝ] (D₄ →ₗ[ℝ] V) :=
  (Pi.basisFun ℝ I).constr ℝ (fun i => supportedCoefficientTangent R χ A (b i) x)

theorem chartParameterTangent_apply (x : X) (a : I → ℝ) :
    chartParameterTangent R χ A b x a = ∑ i, a i • supportedCoefficientTangent R χ A (b i) x := by
  classical
  have h := congrArg (chartParameterTangent R χ A b x) ((Pi.basisFun ℝ I).sum_repr a)
  simpa only [map_sum, map_smul, chartParameterTangent, Module.Basis.constr_basis,
    Pi.basisFun_repr] using h.symm

theorem chartParameterTangent_radial (x : X) (a : I → ℝ) (hR : 0 < R x)
    (hA : (∑ i : Fin 4, ‖A x (EuclideanSpace.single i 1)‖^2) = (R x)^2) :
    coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A x)
      (chartParameterTangent R χ A b x a) = 0 := by
  simp only [chartParameterTangent_apply, map_sum, map_smul,
    supportedCoefficientTangent_radial R χ A _ x hR hA, smul_zero, Finset.sum_const_zero]

/-- At every plateau point, coordinates of the requested tangent in b already
give the desired parameter direction. No basis choice varies with the mark. -/
theorem chartParameterTangent_realizes (x : X) (hx : χ x = 1) (K : D₄ →ₗ[ℝ] V)
    (hK : coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A x) K = 0) :
    chartParameterTangent R χ A b x (fun i => b.repr K i) = K := by
  rw [chartParameterTangent_apply]
  have he := congrArg (chartTangentProjection R χ A x) (b.sum_repr K)
  simpa only [map_sum, map_smul, chartTangentProjection_apply,
    supportedCoefficientTangent, hx, hK, zero_div, zero_smul, sub_zero, one_smul] using he

/-- A finite-parameter family of actual operators, with joint slow/parameter dependence. -/
def chartSphereSpray (a : I → ℝ) (x : X) : D₄ →ₗ[ℝ] V :=
  coefficientSpherePath (R x) (A x) (chartParameterTangent R χ A b x a) 1

theorem chartSphereSpray_energy (x : X) (a : I → ℝ) (hR : 0 < R x)
    (hA : (∑ i : Fin 4, ‖A x (EuclideanSpace.single i 1)‖^2) = (R x)^2) :
    (∑ i : Fin 4, ‖chartSphereSpray R χ A b a x (EuclideanSpace.single i 1)‖^2) = (R x)^2 :=
  coefficientSpherePath_energy hR _ _ hA (chartParameterTangent_radial R χ A b x a hR hA) 1

/-- The same parameter line gives precisely the one-parameter energy sphere path. -/
theorem chartSphereSpray_line (x : X) (a : I → ℝ) (s : ℝ) :
    chartSphereSpray R χ A b (s • a) x =
      coefficientSpherePath (R x) (A x) (chartParameterTangent R χ A b x a) s := by
  unfold chartSphereSpray
  rw [map_smul]
  let H := chartParameterTangent R χ A b x a
  have he : columnEnergy (fun i : Fin 4 => (s • H) (EuclideanSpace.single i 1)) =
      s^2 * columnEnergy (fun i : Fin 4 => H (EuclideanSpace.single i 1)) :=
    columnEnergy_smul s _
  change coefficientSpherePath (R x) (A x) (s • H) 1 = coefficientSpherePath (R x) (A x) H s
  simp only [coefficientSpherePath, he, energyRadiusFactor, one_pow, one_mul, one_smul]

theorem chartSphereSpray_initial (x : X) (hR : 0 < R x) :
    chartSphereSpray R χ A b 0 x = A x := by
  simpa only [zero_smul, coefficientSpherePath_zero hR] using
    chartSphereSpray_line R χ A b x (0 : I → ℝ) 0

theorem chartSphereSpray_eq_of_cutoff_zero (x : X) (a : I → ℝ) (hR : 0 < R x)
    (hχ : χ x = 0) : chartSphereSpray R χ A b a x = A x := by
  simp [chartSphereSpray, chartParameterTangent_apply, supportedCoefficientTangent, hχ,
    coefficientSpherePath, columnEnergy, energyRadiusFactor, Real.sqrt_sq hR.le, hR.ne']

/-- The direction a is the same for every marked reading u. -/
theorem chartSphereSpray_realizes_all_readings (x : X) (hR : 0 < R x) (hx : χ x = 1)
    (K : D₄ →ₗ[ℝ] V)
    (hK : coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A x) K = 0) :
    ∃ a : I → ℝ, ∀ u : D₄, HasDerivAt (fun s : ℝ => chartSphereSpray R χ A b (s • a) x u)
      (K u) 0 := by
  let a := fun i => b.repr K i
  have hta : chartParameterTangent R χ A b x a = K :=
    chartParameterTangent_realizes R χ A b x hx K hK
  refine ⟨a, fun u => ?_⟩
  simpa only [chartSphereSpray_line, hta] using
    (coefficientSpherePath_hasDerivAt hR (A x) K u)

/-- Joint smoothness in the full finite parameter and slow chart point. -/
theorem chartSphereSpray_contDiff [NormedAddCommGroup X] [NormedSpace ℝ X]
    (n : WithTop ℕ∞) (hR : ∀ x, 0 < R x) (hRs : ContDiff ℝ n R) (hχ : ContDiff ℝ n χ)
    (hA : ∀ u, ContDiff ℝ n (fun x => A x u)) (u : D₄) :
    ContDiff ℝ n (fun z : (I → ℝ) × X => chartSphereSpray R χ A b z.1 z.2 u) := by
  let T := fun z : (I → ℝ) × X => chartParameterTangent R χ A b z.2 z.1
  have hT (v : D₄) : ContDiff ℝ n (fun z => T z v) := by
    simp only [T, chartParameterTangent_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    exact ContDiff.sum fun i _ => ((contDiff_apply ℝ (fun _ : I => ℝ) i).comp contDiff_fst).smul
      ((supportedCoefficientTangent_contDiff R χ A (b i) n hR hRs hχ hA v).comp contDiff_snd)
  let q := fun z : (I → ℝ) × X => columnEnergy (fun i : Fin 4 => T z (EuclideanSpace.single i 1))
  have hq : ContDiff ℝ n q := ContDiff.sum fun i _ => (hT (EuclideanSpace.single i 1)).norm_sq ℝ
  have hrad : ContDiff ℝ n (fun z : (I → ℝ) × X => (R z.2)^2 + q z) :=
    ((hRs.comp contDiff_snd).pow 2).add hq
  have hp (z : (I → ℝ) × X) : 0 < (R z.2)^2 + q z :=
    add_pos_of_pos_of_nonneg (pow_pos (hR z.2) 2) (columnEnergy_nonneg _)
  have hf := (hRs.comp (contDiff_snd (E := I → ℝ))).div
    (hrad.sqrt fun z => (hp z).ne') fun z => (Real.sqrt_pos.2 (hp z)).ne'
  simp only [chartSphereSpray, coefficientSpherePath, energyRadiusFactor, one_pow, one_mul,
    one_smul, LinearMap.smul_apply, LinearMap.add_apply]
  exact hf.smul (((hA u).comp contDiff_snd).add (hT u))

section FiniteBall

open scoped ContDiff

/-- A finite library for every slow point in the inner half-ball and every
marked input there, using an actual smooth bump and an actual finite basis. -/
theorem exists_finite_ball_sphere_spray {B : Type*}
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ V]
    (x₀ : B) (ρ : ℝ) (hρ : 0 < ρ) (R : B → ℝ) (A : B → D₄ →ₗ[ℝ] V)
    (hR : ∀ x, 0 < R x) (hRs : ContDiff ℝ ∞ R) (hAs : ∀ u, ContDiff ℝ ∞ (fun x => A x u))
    (hA : ∀ x, (∑ i : Fin 4, ‖A x (EuclideanSpace.single i 1)‖ ^ 2) = (R x)^2) :
    ∃ m : ℕ, ∃ P : (Fin m → ℝ) → B → D₄ →ₗ[ℝ] V,
      (∀ x, P 0 x = A x) ∧
      (∀ a x, ρ ≤ dist x x₀ → P a x = A x) ∧
      (∀ a x, (∑ i : Fin 4, ‖P a x (EuclideanSpace.single i 1)‖ ^ 2) = (R x)^2) ∧
      (∀ u, ContDiff ℝ ∞ (fun z : (Fin m → ℝ) × B => P z.1 z.2 u)) ∧
      ∀ x, dist x x₀ ≤ ρ/2 → ∀ K : D₄ →ₗ[ℝ] V,
        coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A x) K = 0 →
        ∃ a : Fin m → ℝ, ∀ u, HasDerivAt (fun s : ℝ => P (s • a) x u) (K u) 0 := by
  let χ : ContDiffBump x₀ := ⟨ρ/2, ρ, half_pos hρ, half_lt_self hρ⟩
  let b := Module.finBasis ℝ (D₄ →ₗ[ℝ] V)
  refine ⟨Module.finrank ℝ (D₄ →ₗ[ℝ] V), chartSphereSpray R χ A b,
    fun x => chartSphereSpray_initial R χ A b x (hR x), ?_,
    fun a x => chartSphereSpray_energy R χ A b x a (hR x) (hA x),
    fun u => chartSphereSpray_contDiff R χ A b ∞ hR hRs χ.contDiff hAs u, ?_⟩
  · intro a x hx
    exact chartSphereSpray_eq_of_cutoff_zero R χ A b x a (hR x) (χ.zero_of_le_dist hx)
  · intro x hx K hK
    exact chartSphereSpray_realizes_all_readings R χ A b x (hR x)
      (χ.one_of_mem_closedBall hx) K hK

end FiniteBall

#print axioms exists_finite_ball_sphere_spray
#print axioms chartTangentProjection_apply
#print axioms chartTangentProjection_fixes
#print axioms chartParameterTangent_apply
#print axioms chartParameterTangent_radial
#print axioms chartParameterTangent_realizes
#print axioms chartSphereSpray_energy
#print axioms chartSphereSpray_line
#print axioms chartSphereSpray_initial
#print axioms chartSphereSpray_eq_of_cutoff_zero
#print axioms chartSphereSpray_realizes_all_readings
#print axioms chartSphereSpray_contDiff

end CriticalEmbedding.Stress
