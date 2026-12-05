import CriticalEmbedding.SignedPencils.P02.SingularGap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace CriticalEmbedding.SignedPencils.P02

open Module
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]

private noncomputable abbrev singularBasis (T : E →ₗ[ℝ] F) {n : ℕ} (hn : finrank ℝ E = n) :=
  T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn

/-- Expansion in right singular vectors, with multiplicity and without a
simplicity assumption on the singular values. -/
private theorem singular_energy (T : E →ₗ[ℝ] F) {n : ℕ} (hn : finrank ℝ E = n) (v : E) :
    ‖T v‖ ^ 2 = ∑ i : Fin n, T.singularValues i ^ 2 * ⟪singularBasis T hn i, v⟫ ^ 2 := by
  let H := T.adjoint ∘ₗ T
  calc
    ‖T v‖ ^ 2 = ⟪v, H v⟫ := by
      change ‖T v‖ ^ 2 = ⟪v, T.adjoint (T v)⟫
      rw [T.adjoint_inner_right, real_inner_self_eq_norm_sq]
    _ = _ := by
      rw [← (singularBasis T hn).sum_inner_mul_inner v (H v)]
      apply Finset.sum_congr rfl
      intro i _
      have hi := T.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply hn v i
      change (singularBasis T hn).repr (H v) i = _ at hi
      simp only [OrthonormalBasis.repr_apply_apply, ← T.sq_singularValues_fin hn i] at hi
      rw [hi, real_inner_comm v]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      ring

/-- Two orthonormal bases admit a common nonzero vector supported on the first
`k+1` coordinates of one and the last `n-k` coordinates of the other. -/
private theorem exists_common_vector {n : ℕ} (hn : finrank ℝ E = n)
    (b b' : OrthonormalBasis (Fin n) ℝ E) (k : Fin n) :
    ∃ v : E, v ≠ 0 ∧ (∀ i, k < i → ⟪b i, v⟫ = 0) ∧
      ∀ i, i < k → ⟪b' i, v⟫ = 0 := by
  classical
  let coordMap : E →ₗ[ℝ] ({i : Fin n // i ≠ k} → ℝ) :=
    LinearMap.pi fun i => if k < i.val then b.toBasis.coord i.val else b'.toBasis.coord i.val
  have hdim : finrank ℝ ({i : Fin n // i ≠ k} → ℝ) < finrank ℝ E := by
    rw [finrank_pi, hn, Fintype.card_subtype_compl (fun i => i = k)]
    simp
    have := k.isLt
    omega
  obtain ⟨v, hv, hv0⟩ := coordMap.ker.ne_bot_iff.mp (LinearMap.ker_ne_bot_of_finrank_lt
    (f := coordMap) hdim)
  have hcoords := LinearMap.mem_ker.mp hv
  refine ⟨v, hv0, ?_, ?_⟩
  · intro i hi
    have hh := congrFun hcoords ⟨i, ne_of_gt hi⟩
    simpa [coordMap, hi, OrthonormalBasis.repr_apply_apply] using hh
  · intro i hi
    have hh := congrFun hcoords ⟨i, ne_of_lt hi⟩
    simpa [coordMap, not_lt_of_gt hi, OrthonormalBasis.repr_apply_apply] using hh

private theorem norm_lower_on_head (T : E →ₗ[ℝ] F) {n : ℕ} (hn : finrank ℝ E = n)
    (k : Fin n) (v : E) (hv : ∀ i, k < i → ⟪singularBasis T hn i, v⟫ = 0) :
    T.singularValues k * ‖v‖ ≤ ‖T v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, ← (singularBasis T hn).sum_sq_inner_right v, Finset.mul_sum, singular_energy T hn]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ≤ k
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (T.singularValues_nonneg _) (T.singularValues_antitone hi) 2) (sq_nonneg _)
  · simp [hv i (lt_of_not_ge hi)]

private theorem norm_upper_on_tail (T : E →ₗ[ℝ] F) {n : ℕ} (hn : finrank ℝ E = n)
    (k : Fin n) (v : E) (hv : ∀ i, i < k → ⟪singularBasis T hn i, v⟫ = 0) :
    ‖T v‖ ≤ T.singularValues k * ‖v‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (T.singularValues_nonneg _) (norm_nonneg _))
  rw [mul_pow, ← (singularBasis T hn).sum_sq_inner_right v, Finset.mul_sum, singular_energy T hn]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : k ≤ i
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (T.singularValues_nonneg _) (T.singularValues_antitone hi) 2) (sq_nonneg _)
  · simp [hv i (lt_of_not_ge hi)]

private theorem singularValue_le_add (S T : E →L[ℝ] F) (i : ℕ) :
    S.toLinearMap.singularValues i ≤ T.toLinearMap.singularValues i + ‖S - T‖ := by
  by_cases hi : i < finrank ℝ E
  · let k : Fin (finrank ℝ E) := ⟨i, hi⟩
    obtain ⟨v, hv, hhead, htail⟩ := exists_common_vector rfl
      (singularBasis S.toLinearMap rfl) (singularBasis T.toLinearMap rfl) k
    have hlo := norm_lower_on_head S.toLinearMap rfl k v hhead
    have hup := norm_upper_on_tail T.toLinearMap rfl k v htail
    have htri : ‖S v‖ ≤ ‖T v‖ + ‖(S - T) v‖ := by
      simpa [sub_apply] using norm_add_le (T v) (S v - T v)
    have hbound := (S - T).le_opNorm v
    change S.toLinearMap.singularValues i * ‖v‖ ≤ ‖S v‖ at hlo
    change ‖T v‖ ≤ T.toLinearMap.singularValues i * ‖v‖ at hup
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv)
    rw [add_mul]
    linarith
  · rw [S.toLinearMap.singularValues_of_finrank_le (le_of_not_gt hi),
      T.toLinearMap.singularValues_of_finrank_le (le_of_not_gt hi), zero_add]
    exact norm_nonneg _

/-- Each ordered singular value is 1-Lipschitz for the operator norm, even at
repeated or zero singular values and beyond the dimension of the source. -/
theorem lipschitz_singularValue (i : ℕ) :
    LipschitzWith 1 (fun T : E →L[ℝ] F => T.toLinearMap.singularValues i) := by
  apply LipschitzWith.of_dist_le_mul
  intro S T
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  apply abs_le.mpr
  have hST := singularValue_le_add S T i
  have hTS := singularValue_le_add T S i
  rw [norm_sub_rev] at hTS
  exact ⟨by linarith, by linarith⟩

theorem continuous_singularValue (i : ℕ) :
    Continuous (fun T : E →L[ℝ] F => T.toLinearMap.singularValues i) :=
  (lipschitz_singularValue i).continuous

#print axioms lipschitz_singularValue
#print axioms continuous_singularValue

end CriticalEmbedding.SignedPencils.P02
