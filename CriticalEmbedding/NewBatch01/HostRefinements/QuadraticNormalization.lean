import CriticalEmbedding.NewBatch01.HostJetFloor

/-! Recover all genuine quadratic germs from normalized directional tests
on the same host, using the fixed homogeneous coefficient norm. -/

noncomputable section

namespace CriticalEmbedding.NewBatch01

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The coefficient norm detects zero on original, unnormalized quadratics. -/
theorem homogeneousCoefficientNorm_eq_zero_iff (Q : QuadraticForm ℝ (ℝ × E)) :
    homogeneousCoefficientNorm Q = 0 ↔ Q = 0 := by
  let χ := homogeneousCoordinateEquiv E
  let C := quadraticCoefficientLinearMap (Module.finrank ℝ (ℝ × E))
  let q := Q.comp χ.symm.toLinearEquiv.toLinearMap
  constructor
  · intro h
    have hC : C q = 0 := norm_eq_zero.mp h
    have hq : q = 0 :=
      quadraticCoefficientFunctional_injective _ (hC.trans C.map_zero.symm)
    ext w
    simpa [q] using congrArg (fun g : QuadraticForm ℝ (Fin (Module.finrank ℝ (ℝ × E)) → ℝ) =>
      g (χ w)) hq
  · rintro rfl
    change ‖C 0‖ = 0
    rw [map_zero, norm_zero]

/-- Scaling the same form scales its coefficient norm by the absolute scalar norm. -/
theorem homogeneousCoefficientNorm_smul (a : ℝ) (Q : QuadraticForm ℝ (ℝ × E)) :
    homogeneousCoefficientNorm (a • Q) = ‖a‖ * homogeneousCoefficientNorm Q := by
  let χ := homogeneousCoordinateEquiv E
  let C := quadraticCoefficientLinearMap (Module.finrank ℝ (ℝ × E))
  let q := Q.comp χ.symm.toLinearEquiv.toLinearMap
  change ‖C (a • q)‖ = ‖a‖ * ‖C q‖
  rw [map_smul, norm_smul]

/-- A nonzero directional jet for each normalized form at this mark rules out
a zero germ for any original nonzero form there, including when the jet order is zero. -/
theorem original_quadratic_germ_of_unit_directional_jets
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (σ : Z → E) (x : Z)
    (hjets : ∀ (Q : QuadraticForm ℝ (ℝ × E)), homogeneousCoefficientNorm Q = 1 →
      ∃ (n : ℕ) (v : Z), iteratedFDeriv ℝ n (fun y => Q (1, σ y)) x (fun _ => v) ≠ 0)
    (Q : QuadraticForm ℝ (ℝ × E)) (hQ : Q ≠ 0) :
    ¬ (fun y => Q (1, σ y)) =ᶠ[𝓝 x] 0 := by
  have hn : homogeneousCoefficientNorm Q ≠ 0 := fun h => hQ ((homogeneousCoefficientNorm_eq_zero_iff Q).mp h)
  have hp : 0 < homogeneousCoefficientNorm Q := lt_of_le_of_ne (norm_nonneg _) hn.symm
  let a := (homogeneousCoefficientNorm Q)⁻¹
  have hunit : homogeneousCoefficientNorm (a • Q) = 1 := by
    rw [homogeneousCoefficientNorm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hn]
  obtain ⟨n, v, hv⟩ := hjets (a • Q) hunit
  intro hzero
  have hscaled : (fun y => (a • Q) (1, σ y)) =ᶠ[𝓝 x] (0 : Z → ℝ) := by
    filter_upwards [hzero] with y hy
    change Q (1, σ y) = 0 at hy
    change a * Q (1, σ y) = 0
    rw [hy, mul_zero]
  apply hv
  rw [(hscaled.iteratedFDeriv ℝ n).eq_of_nhds]
  simp

end CriticalEmbedding.NewBatch01
