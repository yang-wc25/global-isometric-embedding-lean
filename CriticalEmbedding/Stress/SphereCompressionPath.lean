import CriticalEmbedding.Stress.SpherePaths

/-! # Exact fixed-energy realization of a compression variation at a mark -/

namespace CriticalEmbedding.Stress
open scoped InnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A family of actual fixed-energy operator paths realizes a given compression
derivative on the nominated stress fiber. The same paths realize the prescribed
second readings and start at the supplied coefficient field. -/
theorem exists_fixedEnergy_compression_path {W I : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype I]
    (row : I → W →ₗ[ℝ] ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hfloor : ∀ w, κ * ‖w‖ ^ 2 ≤ ∑ i, (row i w) ^ 2)
    (A : I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (R : I → ℝ) (hR : ∀ i, 0 < R i)
    (hA : ∀ i, (∑ a : Fin 4, ‖A i (EuclideanSpace.single a 1)‖ ^ 2) = (R i) ^ 2)
    (r : I → Fin 2 → EuclideanSpace ℝ (Fin 4))
    (hlin : ∀ i, LinearIndependent ℝ (r i)) (hr : ∀ i, 3 ≤ Module.finrank ℝ (A i).range)
    (δC : W →ₗ[ℝ] E) (second : I → E) :
    ∃ P : I → ℝ → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E,
      (∀ i, P i 0 = A i) ∧
      (∀ i s, (∑ a : Fin 4, ‖P i s (EuclideanSpace.single a 1)‖ ^ 2) = (R i) ^ 2) ∧
      (∀ i u (n : WithTop ℕ∞), ContDiff ℝ n (fun s => P i s u)) ∧
      (∀ w, HasDerivAt (fun s => ∑ i, row i w • P i s (r i 0)) (δC w) 0) ∧
      ∀ i, HasDerivAt (fun s => P i s (r i 1)) (second i) 0 := by
  obtain ⟨H, htan, hfirst, hsecond⟩ :=
    exists_compression_tangent_of_gram_floor row κ hκ hfloor A r hlin hr δC second
  let P := fun i => coefficientSpherePath (R i) (A i) (H i)
  refine ⟨P, fun i => coefficientSpherePath_zero (hR i) _ _, ?_,
    fun i u n => coefficientSpherePath_contDiff_apply (hR i) _ _ u n, ?_, ?_⟩
  · intro i s
    refine coefficientSpherePath_energy (hR i) _ _ (hA i) ?_ s
    change (∑ a, ⟪A i (EuclideanSpace.basisFun (Fin 4) ℝ a),
                    H i (EuclideanSpace.basisFun (Fin 4) ℝ a)⟫_ℝ) = 0
    simpa only [EuclideanSpace.basisFun_apply] using htan i
  · intro w
    rw [← hfirst w]
    exact HasDerivAt.fun_sum fun i _ =>
      (coefficientSpherePath_hasDerivAt (hR i) (A i) (H i) (r i 0)).const_smul (row i w)
  · intro i
    rw [← hsecond i]
    exact coefficientSpherePath_hasDerivAt (hR i) (A i) (H i) (r i 1)

#print axioms exists_fixedEnergy_compression_path

end CriticalEmbedding.Stress

