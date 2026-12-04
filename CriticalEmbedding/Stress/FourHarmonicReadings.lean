import CriticalEmbedding.Stress.SpherePaths
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The first two real Fourier harmonics in the same four coordinates as the
coefficient operator. Both independence tests persist under any invertible
linear change of energy coordinates. -/

noncomputable section

namespace CriticalEmbedding.Stress

def fourHarmonicColumn (θ : Real.Angle) : EuclideanSpace ℝ (Fin 4) :=
  !₂[θ.cos, θ.sin, ((2 : ℕ) • θ).cos, ((2 : ℕ) • θ).sin]

def fourHarmonicVelocity (θ : Real.Angle) : EuclideanSpace ℝ (Fin 4) :=
  !₂[-θ.sin, θ.cos, -(2 * ((2 : ℕ) • θ).sin), 2 * ((2 : ℕ) • θ).cos]

theorem fourHarmonicColumn_ne_zero (θ : Real.Angle) : fourHarmonicColumn θ ≠ 0 := by
  intro h
  have hc : θ.cos = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have hs : θ.sin = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  have hh := θ.cos_sq_add_sin_sq
  simp [hc, hs] at hh

/-- The displayed velocity is the actual derivative in an angular lift. -/
theorem fourHarmonicColumn_hasDerivAt (t : ℝ) :
    HasDerivAt (fun x : ℝ => fourHarmonicColumn (x : Real.Angle)) (fourHarmonicVelocity t) t := by
  let f := fun x : ℝ => ![Real.cos x, Real.sin x, Real.cos (2*x), Real.sin (2*x)]
  let v := ![-Real.sin t, Real.cos t, -(2 * Real.sin (2*t)), 2 * Real.cos (2*t)]
  have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  have hf : HasDerivAt f v t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact Real.hasDerivAt_cos t
    · exact Real.hasDerivAt_sin t
    · simpa [f, v, mul_comm, Function.comp_def] using (Real.hasDerivAt_cos (2*t)).comp t h2
    · simpa [f, v, mul_comm, Function.comp_def] using (Real.hasDerivAt_sin (2*t)).comp t h2
  have hh : HasDerivAt (fun x => WithLp.toLp 2 (f x) : ℝ → EuclideanSpace ℝ (Fin 4))
      (WithLp.toLp 2 v) t :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf
  have hdouble (x : ℝ) : (2 : ℕ) • (x : Real.Angle) = ((2*x : ℝ) : Real.Angle) := by
    rw [← Real.Angle.coe_nsmul, two_nsmul, two_mul]
  simpa only [fourHarmonicColumn, fourHarmonicVelocity, hdouble, Real.Angle.cos_coe, Real.Angle.sin_coe,
    f, v] using hh

theorem fourHarmonicColumn_velocity_independent (θ : Real.Angle) :
    LinearIndependent ℝ ![fourHarmonicColumn θ, fourHarmonicVelocity θ] := by
  apply (LinearIndependent.pair_iff' (fourHarmonicColumn_ne_zero θ)).mpr
  intro c h
  have hc : c * θ.cos = -θ.sin := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have hs : c * θ.sin = θ.cos := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  have hzero : θ.cos^2 + θ.sin^2 = 0 := by
    calc
      _ = θ.cos * (c * θ.sin) - θ.sin * (c * θ.cos) := by rw [hc, hs]; ring
      _ = 0 := by ring
  exact one_ne_zero (θ.cos_sq_add_sin_sq.symm.trans hzero)

private theorem angle_of_cos_sin {θ φ : Real.Angle}
    (hc : θ.cos = φ.cos) (hs : θ.sin = φ.sin) : θ = φ := by
  induction θ using Real.Angle.induction_on
  induction φ using Real.Angle.induction_on
  exact Real.Angle.cos_sin_inj hc hs

/-- Distinct angles give nonproportional energy readings. In the antipodal
case the second harmonic is unchanged and cannot equal its own negative. -/
theorem fourHarmonicColumn_distinct_independent (θ φ : Real.Angle) (hθ : θ ≠ φ) :
    LinearIndependent ℝ ![fourHarmonicColumn θ, fourHarmonicColumn φ] := by
  apply (LinearIndependent.pair_iff' (fourHarmonicColumn_ne_zero θ)).mpr
  intro c h
  have hc : c * θ.cos = φ.cos := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have hs : c * θ.sin = φ.sin := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  have hc2 : c * ((2 : ℕ) • θ).cos = ((2 : ℕ) • φ).cos :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  have hs2 : c * ((2 : ℕ) • θ).sin = ((2 : ℕ) • φ).sin :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  have hcunit := φ.cos_sq_add_sin_sq
  rw [← hc, ← hs, mul_pow, mul_pow, ← mul_add, θ.cos_sq_add_sin_sq, mul_one] at hcunit
  rcases sq_eq_one_iff.mp hcunit with hpos | hneg
  · subst c
    exact hθ (angle_of_cos_sin (by simpa using hc) (by simpa using hs))
  · subst c
    have ha : θ + (Real.pi : Real.Angle) = φ :=
      angle_of_cos_sin (by simpa only [Real.Angle.cos_add_pi, neg_one_mul] using hc)
        (by simpa only [Real.Angle.sin_add_pi, neg_one_mul] using hs)
    have hd : (2 : ℕ) • θ = (2 : ℕ) • φ := by rw [← ha, nsmul_add, Real.Angle.two_nsmul_coe_pi, add_zero]
    rw [← hd] at hc2 hs2
    have hc0 : ((2 : ℕ) • θ).cos = 0 := by linarith
    have hs0 : ((2 : ℕ) • θ).sin = 0 := by linarith
    have hh := ((2 : ℕ) • θ).cos_sq_add_sin_sq
    simp [hc0, hs0] at hh

/-- The actual column, angular derivative, and both independence tests in
any nominated invertible energy coordinates. The same coordinate map is
used at the two marked angles of a fixed label. -/
theorem fourHarmonic_energy_coordinates
    (T : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    (∀ θ, T (fourHarmonicColumn θ) ≠ 0) ∧
    (∀ t : ℝ, HasDerivAt (fun x : ℝ => T (fourHarmonicColumn (x : Real.Angle)))
      (T (fourHarmonicVelocity t)) t) ∧
    (∀ θ, LinearIndependent ℝ ![T (fourHarmonicColumn θ), T (fourHarmonicVelocity θ)]) ∧
    ∀ θ φ, θ ≠ φ → LinearIndependent ℝ ![T (fourHarmonicColumn θ), T (fourHarmonicColumn φ)] := by
  have transport (x y : EuclideanSpace ℝ (Fin 4)) (h : LinearIndependent ℝ ![x,y]) :
      LinearIndependent ℝ ![T x,T y] := by
    have he : T.toLinearMap ∘ ![x,y] = ![T x,T y] := funext fun i => by fin_cases i <;> rfl
    rw [← he]
    exact h.map' T.toLinearMap (LinearMap.ker_eq_bot.mpr T.injective)
  refine ⟨fun θ h => fourHarmonicColumn_ne_zero θ (T.injective (h.trans (map_zero T).symm)),
    fun t => T.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (fourHarmonicColumn_hasDerivAt t),
    fun θ => transport _ _ (fourHarmonicColumn_velocity_independent θ),
    fun θ φ h => transport _ _ (fourHarmonicColumn_distinct_independent θ φ h)⟩

#print axioms fourHarmonicColumn_ne_zero
#print axioms fourHarmonicColumn_hasDerivAt
#print axioms fourHarmonicColumn_velocity_independent
#print axioms fourHarmonicColumn_distinct_independent
#print axioms fourHarmonic_energy_coordinates

end CriticalEmbedding.Stress
