import CriticalEmbedding.SignedPencils.P02.GramSpectralProjector
import CriticalEmbedding.SignedPencils.P02.SingularAdjoint

namespace CriticalEmbedding.SignedPencils.P02

open Module
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The right small Gram projector is orthogonal. Its kernel therefore
is the orthogonal complement of the small subspace. -/
theorem gramSmallProjector_orthogonal_range {n : ℕ} (hn : finrank ℝ E = n) (k : Fin n)
    (T : E →L[ℝ] F) (hg : T.toLinearMap.singularValues k < T.toLinearMap.singularValues (k.val - 1)) :
    let P := (gramSmallProjector k T).toLinearMap
    P.rangeᗮ = P.ker := by
  let P := (gramSmallProjector k T).toLinearMap
  let b := T.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  have hP : P = P.adjoint := by
    apply (LinearMap.eq_adjoint_iff_basis b.toBasis b.toBasis P P).mpr
    intro i j
    have hbi := gramSmallProjector_apply_basis hn k T hg i
    have hbj := gramSmallProjector_apply_basis hn k T hg j
    change P (b i) = if i < k then 0 else b i at hbi
    change P (b j) = if j < k then 0 else b j at hbj
    change ⟪P (b i), b j⟫ = ⟪b i, P (b j)⟫
    rw [hbi, hbj]
    by_cases hij : i = j
    · subst j
      by_cases hi : i < k <;> simp [hi]
    · have hz : ⟪b i, b j⟫ = 0 := by simp [b.inner_eq_ite, hij]
      by_cases hi : i < k <;> by_cases hj : j < k <;> simp [hi, hj, hz]
  exact P.orthogonal_range.trans (congrArg LinearMap.ker hP.symm)

noncomputable def pencilAdjoint (T : E →L[ℝ] F) : F →L[ℝ] E :=
  T.toLinearMap.adjoint.toContinuousLinearMap

theorem pencilAdjoint_singularValues {n : ℕ} (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)
    (T : E →L[ℝ] F) : (pencilAdjoint T).toLinearMap.singularValues = T.toLinearMap.singularValues :=
  singularValues_adjoint_of_finrank_eq _ (hE.trans hF.symm)

theorem gramSmallProjector_intertwines {n : ℕ} (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)
    (k : Fin n) (T : E →L[ℝ] F)
    (hg : T.toLinearMap.singularValues k < T.toLinearMap.singularValues (k.val - 1)) :
    T.toLinearMap.comp (gramSmallProjector k T).toLinearMap =
      (gramSmallProjector k (pencilAdjoint T)).toLinearMap.comp T.toLinearMap := by
  let b := gramBasis T hE
  have hs := pencilAdjoint_singularValues hE hF T
  have hg' : (pencilAdjoint T).toLinearMap.singularValues k <
      (pencilAdjoint T).toLinearMap.singularValues (k.val - 1) := by rwa [hs]
  apply b.ext
  intro i
  have hv : pencilGram (pencilAdjoint T) (T (b i)) =
      (pencilAdjoint T).toLinearMap.singularValues i ^ 2 • T (b i) := by
    rw [hs]
    change T.toLinearMap.adjoint.adjoint (T.toLinearMap.adjoint (T (b i))) = _
    rw [LinearMap.adjoint_adjoint]
    change T (pencilGram T (b i)) = _
    rw [gram_apply_basis, map_smul]
  have hL := gramSmallProjector_apply_eigenvector hF k (pencilAdjoint T) hg' i (T (b i)) hv
  change T (gramSmallProjector k T (b i)) = gramSmallProjector k (pencilAdjoint T) (T (b i))
  rw [hL, gramSmallProjector_apply_basis hE k T hg]
  split_ifs <;> simp [b]

/-- The right Gram operator becomes invertible after adding the small
spectral projection, because each high singular value is strictly positive. -/
theorem gram_add_small_isUnit {n : ℕ} (hn : finrank ℝ E = n) (k : Fin n)
    (T : E →L[ℝ] F) (hg : T.toLinearMap.singularValues k < T.toLinearMap.singularValues (k.val - 1)) :
    IsUnit (pencilGram T + gramSmallProjector k T) := by
  let w (i : Fin n) := T.toLinearMap.singularValues i ^ 2 + if i < k then 0 else 1
  apply unit_of_diagonal_ne_zero (gramBasis T hn) _ w
  · intro i
    simp only [add_apply, gram_apply_basis, gramSmallProjector_apply_basis hn k T hg, w, add_smul]
    split_ifs <;> simp
  · intro i
    by_cases hi : i < k
    · have hi' : i.val ≤ k.val - 1 := by omega
      have hpos := ((T.toLinearMap.singularValues_nonneg k).trans_lt hg).trans_le
        (T.toLinearMap.singularValues_antitone hi')
      simp [w, hi, hpos.ne']
    · simp only [w, ite_eq_right hi]
      positivity

/-- On a gap the pencil itself restricts to a bijection of the orthogonal
complements of the two genuine small spectral spaces. -/
theorem gramComplementEquiv {n : ℕ} (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)
    (k : Fin n) (T : E →L[ℝ] F)
    (hg : T.toLinearMap.singularValues k < T.toLinearMap.singularValues (k.val - 1)) :
    let P := (gramSmallProjector k T).toLinearMap
    let Q := (gramSmallProjector k (pencilAdjoint T)).toLinearMap
    ∃ e : P.rangeᗮ ≃ₗ[ℝ] Q.rangeᗮ, ∀ v, (e v : F) = T v.val := by
  let := FiniteDimensional.complete ℝ E
  let P := (gramSmallProjector k T).toLinearMap
  let Q := (gramSmallProjector k (pencilAdjoint T)).toLinearMap
  have hs := pencilAdjoint_singularValues hE hF T
  have hg' : (pencilAdjoint T).toLinearMap.singularValues k <
      (pencilAdjoint T).toLinearMap.singularValues (k.val - 1) := by rwa [hs]
  change ∃ e : P.rangeᗮ ≃ₗ[ℝ] Q.rangeᗮ, ∀ v, (e v : F) = T v.val
  rw [gramSmallProjector_orthogonal_range hE k T hg,
    gramSmallProjector_orthogonal_range hF k (pencilAdjoint T) hg']
  have hin := gramSmallProjector_intertwines hE hF k T hg
  let f : P.ker →ₗ[ℝ] Q.ker := T.toLinearMap.restrict (by
    intro v hv
    change Q (T v) = 0
    change P v = 0 at hv
    have h := congrArg (fun g : E →ₗ[ℝ] F => g v) hin
    change T (P v) = Q (T v) at h
    rw [← h, hv, map_zero])
  have hu := ContinuousLinearMap.isUnit_iff_bijective.mp (gram_add_small_isUnit hE k T hg)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro v hv
    apply Subtype.ext
    apply hu.1
    have hT : T v.val = 0 := congrArg Subtype.val hv
    change pencilGram T v.val + P v.val = _
    rw [show pencilGram T v.val = 0 by change T.toLinearMap.adjoint (T v.val) = 0; rw [hT, map_zero],
      (show P v.val = 0 from v.property), add_zero, Submodule.coe_zero, map_zero]
  have hp := P.finrank_range_add_finrank_ker
  have hq := Q.finrank_range_add_finrank_ker
  have hp' := (gramSmallProjector_rank hE k T hg).2
  have hq' := (gramSmallProjector_rank hF k (pencilAdjoint T) hg').2
  change finrank ℝ P.range = n - k.val at hp'
  change finrank ℝ Q.range = n - k.val at hq'
  have hd : finrank ℝ P.ker = finrank ℝ Q.ker := by omega
  exact ⟨f.linearEquivOfInjective hf hd, fun _ => rfl⟩

#print axioms gramSmallProjector_orthogonal_range
#print axioms gramComplementEquiv

end CriticalEmbedding.SignedPencils.P02
