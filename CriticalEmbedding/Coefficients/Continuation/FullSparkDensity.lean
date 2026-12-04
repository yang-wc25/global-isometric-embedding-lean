module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Real row directions and simultaneous nonvanishing of the named maximal
minors, manuscript lines 1140–1148 and 1158–1162. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Set

variable {J : Type*} {p : ℕ}

theorem isOpenNonzeroRowMinor (e : Fin p ↪ J) :
    IsOpen {A : Matrix J (Fin p) ℝ | (A.submatrix e id).det ≠ 0} :=
  isOpen_ne_fun (continuous_id.matrix_submatrix (e : Fin p → J) id).matrix_det continuous_const

/-- A scalar perturbation in the selected coordinate rows has a monic
characteristic polynomial as its determinant. Its finitely many real roots
cannot fill any open neighborhood of the unperturbed matrix. -/
theorem denseNonzeroRowMinor (e : Fin p ↪ J) :
    Dense {A : Matrix J (Fin p) ℝ | (A.submatrix e id).det ≠ 0} := by
  classical
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨A, hA⟩
  let D : Matrix J (Fin p) ℝ := fun i j => if i = e j then 1 else 0
  let f : ℝ → Matrix J (Fin p) ℝ := fun t => A + t • D
  let C : Matrix (Fin p) (Fin p) ℝ := -(A.submatrix e id)
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hdet (t : ℝ) : (f t).submatrix e id = Matrix.scalar (Fin p) t - C := by
    ext i j
    change A (e i) j + t * (if e i = e j then (1 : ℝ) else 0) =
      Matrix.scalar (Fin p) t i j - -A (e i) j
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply, e.injective.eq_iff]
    by_cases h : i = j <;> simp [h, add_comm]
  have hfinite : Set.Finite {t : ℝ | C.charpoly.IsRoot t} :=
    Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic C).ne_zero
  have hdense : Dense ({t : ℝ | C.charpoly.IsRoot t}ᶜ : Set ℝ) := by
    rw [Set.compl_eq_univ_sdiff]
    exact dense_univ.sdiff_finite hfinite
  have hzero : (0 : ℝ) ∈ f ⁻¹' U := by
    change f 0 ∈ U
    simpa [f] using hA
  obtain ⟨t, htU, ht⟩ := hdense.inter_open_nonempty (f ⁻¹' U) (hU.preimage hf) ⟨0, hzero⟩
  refine ⟨f t, htU, ?_⟩
  change ((f t).submatrix e id).det ≠ 0
  rw [hdet, ← Matrix.eval_charpoly]
  exact ht

/-- The full-spark real row arrays are an open dense set. The indices of the
rows can be any finite type, and the column count can be zero. -/
theorem fullSparkRowsOpenDense [Fintype J] :
    IsOpen {A : Matrix J (Fin p) ℝ | ∀ e : Fin p ↪ J, (A.submatrix e id).det ≠ 0} ∧
    Dense {A : Matrix J (Fin p) ℝ | ∀ e : Fin p ↪ J, (A.submatrix e id).det ≠ 0} := by
  classical
  let S (e : Fin p ↪ J) := {A : Matrix J (Fin p) ℝ | (A.submatrix e id).det ≠ 0}
  have heq : {A : Matrix J (Fin p) ℝ | ∀ e : Fin p ↪ J, (A.submatrix e id).det ≠ 0} =
      ⋂ e, S e := by ext A; simp [S]
  rw [heq]
  refine ⟨isOpen_iInter_of_finite (fun e => isOpenNonzeroRowMinor e), ?_⟩
  rw [← Set.sInter_range]
  exact (Set.finite_range S).dense_sInter
    (Set.forall_mem_range.mpr fun e => isOpenNonzeroRowMinor e)
    (Set.forall_mem_range.mpr fun e => denseNonzeroRowMinor e)

#print axioms isOpenNonzeroRowMinor
#print axioms denseNonzeroRowMinor
#print axioms fullSparkRowsOpenDense

end CriticalEmbedding.Coefficients.Continuation
