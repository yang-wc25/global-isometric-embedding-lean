import CriticalEmbedding.SignedPencils.P02.HardyToeplitz
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Orthogonality of the Hardy monomials on the complex sphere

The polar surface measure is invariant under real linear isometries. A
rotation in a coordinate where the exponents differ then separates the
characters of the two monomials (TeX 1680–1682).
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Metric MeasureTheory Set
open scoped ENNReal Pointwise

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

def sphereRotation (e : E ≃ₗᵢ[ℝ] E) : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
  e.toHomeomorph.subtype (p := fun x => x ∈ sphere (0 : E) 1)
    (q := fun x => x ∈ sphere (0 : E) 1) (fun x => by
      change x ∈ sphere (0 : E) 1 ↔ e x ∈ sphere (0 : E) 1
      simp only [mem_sphere_zero_iff_norm,e.norm_map])

private theorem preimage_radial_cone (e : E ≃ₗᵢ[ℝ] E) (s : Set (sphere (0 : E) 1)) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereRotation e ⁻¹' s)) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨z,hz,rfl⟩, rfl⟩
    exact ⟨r, hr, e z.val, ⟨sphereRotation e z, hz, rfl⟩, (e.map_smul r z.val).symm⟩
  · rintro ⟨r, hr, _, ⟨z,hz,rfl⟩, he⟩
    refine ⟨r, hr, e.symm z.val, ⟨(sphereRotation e).symm z, ?_, rfl⟩, ?_⟩
    · change sphereRotation e ((sphereRotation e).symm z) ∈ s
      simpa using hz
    · apply e.injective
      simpa using he

/-- The scale factor of the Haar change of variables is one, since an
isometry preserves the unit ball, whose Haar measure is positive and finite. -/
theorem sphereRotation_measurePreserving (ν : Measure E) [ν.IsAddHaarMeasure]
    (e : E ≃ₗᵢ[ℝ] E) : MeasurePreserving (sphereRotation e) ν.toSphere ν.toSphere := by
  let d := ENNReal.ofReal |LinearMap.det (e.toLinearEquiv.symm : E →ₗ[ℝ] E)|
  have hball : e ⁻¹' ball (0 : E) 1 = ball (0 : E) 1 := by
    ext x
    simp [mem_ball, dist_zero_right]
  have hscale := Measure.addHaar_preimage_linearEquiv ν e.toLinearEquiv (ball (0 : E) 1)
  change ν (e ⁻¹' ball (0 : E) 1) = d * ν (ball (0 : E) 1) at hscale
  rw [hball] at hscale
  have hd : d = 1 := (ENNReal.mul_eq_right (measure_ball_pos ν 0 zero_lt_one).ne'
    measure_ball_lt_top.ne).mp hscale.symm
  have hν (t : Set E) : ν (e ⁻¹' t) = ν t := by
    change ν (e.toLinearEquiv ⁻¹' t) = ν t
    rw [Measure.addHaar_preimage_linearEquiv]
    change d * ν t = ν t
    rw [hd,one_mul]
  refine ⟨(sphereRotation e).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphereRotation e).continuous.measurable hs,
    ν.toSphere_apply' ((sphereRotation e).continuous.measurable hs), ν.toSphere_apply' hs,
    preimage_radial_cone, hν]

end Surface

private def diagonalRotation {m : ℕ} (w : Fin m → ℂ) (hw : ∀ j, ‖w j‖ = 1) :
    EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin m) where
  toFun x := WithLp.toLp 2 (fun j => w j * x j)
  invFun x := WithLp.toLp 2 (fun j => (w j)⁻¹ * x j)
  left_inv x := by
    apply (WithLp.ext_iff 2).mpr
    funext j
    change (w j)⁻¹ * (w j * x j) = x j
    rw [← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mp (by simp [hw])), one_mul]
  right_inv x := by
    apply (WithLp.ext_iff 2).mpr
    funext j
    change w j * ((w j)⁻¹ * x j) = x j
    rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mp (by simp [hw])), one_mul]
  map_add' x y := by
    apply (WithLp.ext_iff 2).mpr
    funext j
    exact mul_add _ _ _
  map_smul' r x := by
    apply (WithLp.ext_iff 2).mpr
    funext j
    change w j * (r • x j) = r • (w j * x j)
    rw [Complex.real_smul,Complex.real_smul]
    ring
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    change ‖w j * x j‖^2 = ‖x j‖^2
    rw [norm_mul, hw, one_mul]

def sphereMonomial {m : ℕ} (a : Fin m → ℕ) : C(HardySphere m, ℂ) :=
  ∏ j, (hardySphereCoordinate m j)^a j

theorem sphereMonomial_mem_polynomials {m : ℕ} (a : Fin m → ℕ) :
    sphereMonomial a ∈ sphereHolomorphicPolynomials m :=
  (sphereHolomorphicPolynomials m).prod_mem (fun j _ =>
    (sphereHolomorphicPolynomials m).pow_mem
      (Algebra.subset_adjoin (show hardySphereCoordinate m j ∈ Set.range (hardySphereCoordinate m) from ⟨j,rfl⟩)) (a j))

private theorem sphereMonomial_rotate {m : ℕ} (w : Fin m → ℂ) (hw : ∀ j, ‖w j‖ = 1)
    (a : Fin m → ℕ) (x : HardySphere m) :
    sphereMonomial a (sphereRotation (diagonalRotation w hw) x) =
      (∏ j, w j ^ a j) * sphereMonomial a x := by
  simp only [sphereMonomial, ContinuousMap.prod_apply, ContinuousMap.pow_apply]
  change (∏ j, (w j * x.val j)^a j) = (∏ j, w j ^ a j) * ∏ j, (x.val j)^a j
  simp only [mul_pow, Finset.prod_mul_distrib]

/-- Any two distinct multi-indices give orthogonal classes in the actual
`L²` space of the surface measure used to define `sphereHardySpace`. -/
theorem sphereMonomial_orthogonal {m : ℕ} {a b : Fin m → ℕ} (hab : a ≠ b) :
    let μ := (Measure.addHaar : Measure (EuclideanSpace ℂ (Fin m))).toSphere
    inner ℂ (ContinuousMap.toLp 2 μ ℂ (sphereMonomial a))
      (ContinuousMap.toLp 2 μ ℂ (sphereMonomial b)) = 0 := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, a j ≠ b j := by
    by_contra! h
    exact hab (funext h)
  let k := a j + b j + 1
  have hk : k ≠ 0 := Nat.succ_ne_zero _
  let ζ := Complex.exp (2 * Real.pi * Complex.I / k)
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k hk
  let w (i : Fin m) : ℂ := if i = j then ζ else 1
  have hw (i : Fin m) : ‖w i‖ = 1 := by
    by_cases hi : i = j <;> simp [w, hi, hζ.norm'_eq_one hk]
  have hχ (c : Fin m → ℕ) : (∏ i, w i ^ c i) = ζ ^ c j := by
    rw [Finset.prod_eq_single j]
    · simp [w]
    · intro i _ hi
      simp [w,hi]
    · simp
  let e := diagonalRotation w hw
  let ν : Measure (EuclideanSpace ℂ (Fin m)) := Measure.addHaar
  let μ := ν.toSphere
  let F (x : HardySphere m) := inner ℂ (sphereMonomial a x) (sphereMonomial b x)
  let t := star (ζ ^ a j) * ζ ^ b j
  have hF (x : HardySphere m) : F (sphereRotation e x) = t * F x := by
    dsimp only [F,e,t]
    rw [sphereMonomial_rotate, sphereMonomial_rotate, hχ, hχ]
    simp only [RCLike.inner_apply', map_mul,starRingEnd_apply]
    ring
  have hI : t * (∫ x, F x ∂μ) = ∫ x, F x ∂μ := by
    rw [← integral_const_mul]
    simp_rw [← hF]
    exact (sphereRotation_measurePreserving ν e).integral_comp
      (sphereRotation e).toMeasurableEquiv.measurableEmbedding F
  have ht : t ≠ 1 := by
    intro ht
    have hu : star (ζ ^ a j) * ζ ^ a j = 1 := by
      change (starRingEnd ℂ) (ζ ^ a j) * ζ ^ a j = 1
      rw [← RCLike.inner_apply', inner_self_eq_norm_sq_to_K, norm_pow, hζ.norm'_eq_one hk]
      simp
    have hn : ζ ^ a j ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mp (by simp [hζ.norm'_eq_one hk]))
    have hpow : ζ ^ b j = ζ ^ a j := mul_left_cancel₀ (star_ne_zero.mpr hn) (ht.trans hu.symm)
    exact hj (hζ.pow_inj (by dsimp [k]; omega) (by dsimp [k]; omega) hpow.symm)
  have hz : ∫ x, F x ∂μ = 0 := by
    by_contra hn
    exact ht (mul_right_cancel₀ hn (hI.trans (one_mul _).symm))
  change inner ℂ (ContinuousMap.toLp 2 μ ℂ (sphereMonomial a))
    (ContinuousMap.toLp 2 μ ℂ (sphereMonomial b)) = 0
  rw [L2.inner_def, ← hz]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (sphereMonomial a),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (sphereMonomial b)] with x ha hb
  rw [ha,hb]

end CriticalEmbedding.SignedPencils.P02
