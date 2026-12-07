import CriticalEmbedding.Coefficients.SymmetricStressCharts
import CriticalEmbedding.SignedPencils.P04.MaximalRankExtraction
import CriticalEmbedding.ThirdBatch06.ContractionCoordinates

/-! # Actual small-rank charts in the second marked cubic election

The symmetric chart restores the affine scale of a symmetric principal
pivot. In the alternating chart a nonzero entry is the two-by-two pivot.
All remaining entries follow from the vanishing bordered three-by-three
determinants. The charts use the dimensions of the original 96 row labels.
-/
noncomputable section
open Module Matrix CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open scoped Classical ContDiff Matrix.Norms.Elementwise

namespace CriticalEmbedding.SignedPencils.P04

abbrev CubicRankMatrix := Matrix (Fin 96) (Fin 96) ℝ
abbrev CubicPairPivot := (Fin 2 ⊕ Fin 94) ≃ Fin 96
abbrev CubicPairParameters := ℝ × (Fin 94 → ℝ) × (Fin 94 → ℝ)

/-- A scaled symmetric graph chart for an affine rank stratum. -/
def cubicSymmetricRankChart {r : ℕ} (e : (Fin r ⊕ Fin (96-r)) ≃ Fin 96) (i : Sym2 (Fin r))
    (w : ℝ × StressRankParameters i (96-r)) : CubicRankMatrix :=
  w.1 • stressRankChart e i w.2

theorem cubicSymmetricRankChart_smooth {r : ℕ} (e : (Fin r ⊕ Fin (96-r)) ≃ Fin 96) (i : Sym2 (Fin r)) :
    ContDiff ℝ ∞ (cubicSymmetricRankChart e i) := by
  apply contDiff_pi.mpr
  intro a
  apply contDiff_pi.mpr
  intro b
  exact contDiff_fst.mul (((contDiff_pi.mp (contDiff_pi.mp (contDiff_stressRankChart e i) a) b)).comp contDiff_snd)

/-- Every symmetric matrix of rank at most eight, including zero, has
one of the affine principal-pivot parametrizations. -/
theorem cubicSymmetricRankChart_covers (A : CubicRankMatrix) (hs : A.IsSymm) (hr : A.rank ≤ 8) :
    ∃ r : Fin 9, ∃ e : (Fin r.val ⊕ Fin (96-r.val)) ≃ Fin 96, ∃ i : Sym2 (Fin r.val),
      ∃ w : ℝ × StressRankParameters i (96-r.val), cubicSymmetricRankChart e i w = A := by
  by_cases hz : A = 0
  · subst A
    refine ⟨(⟨1,by decide⟩ : Fin 9),finSumFinEquiv,Sym2.mk (0 : Fin 1) (0 : Fin 1),(0,0),?_⟩
    exact zero_smul ℝ _
  obtain ⟨e,i,v,c,hc,he⟩ := exists_stressRankChart A hs hz
  refine ⟨⟨A.rank,by omega⟩,e,i,(c⁻¹,v),?_⟩
  change c⁻¹ • stressRankChart e i v = A
  rw [he,smul_smul,inv_mul_cancel₀ hc,one_smul]

theorem cubicSymmetricRankChart_dimension {r : ℕ} (hr : r ≤ 8) (i : Sym2 (Fin r)) :
    finrank ℝ (ℝ × StressRankParameters i (96-r)) + 3916 ≤ 4656 := by
  rw [Module.finrank_prod,Module.finrank_self,stressRankParameters_finrank]
  clear i
  interval_cases r <;> decide

private def pivotRow (i : Fin 2) (v : Fin 94 → ℝ) : Fin 2 ⊕ Fin 94 → ℝ :=
  Sum.elim (Pi.single i 1) v

/-- The chart scale is the actual nonzero pivot, and its remaining
variables are the other 94 coordinates of each of the two pivot rows. -/
def cubicAlternatingRankChart (e : CubicPairPivot) (p : CubicPairParameters) : CubicRankMatrix :=
  let V := fun k => pivotRow 0 p.2.1 (e.symm k)
  let W := fun k => pivotRow 1 p.2.2 (e.symm k)
  fun a b => p.1 * (V a * W b - W a * V b)

theorem cubicAlternatingRankChart_smooth (e : CubicPairPivot) : ContDiff ℝ ∞ (cubicAlternatingRankChart e) := by
  have hv (k : Fin 96) : ContDiff ℝ ∞ (fun p : CubicPairParameters => pivotRow 0 p.2.1 (e.symm k)) := by
    cases h : e.symm k with
    | inl j => exact contDiff_const
    | inr j => exact (contDiff_apply ℝ (fun _ : Fin 94 => ℝ) j).comp contDiff_snd.fst
  have hw (k : Fin 96) : ContDiff ℝ ∞ (fun p : CubicPairParameters => pivotRow 1 p.2.2 (e.symm k)) := by
    cases h : e.symm k with
    | inl j => exact contDiff_const
    | inr j => exact (contDiff_apply ℝ (fun _ : Fin 94 => ℝ) j).comp contDiff_snd.snd
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  exact contDiff_fst.mul (((hv i).mul (hw j)).sub ((hw i).mul (hv j)))

theorem cubicAlternatingRankChart_transpose (e : CubicPairPivot) (p : CubicPairParameters) :
    (cubicAlternatingRankChart e p).transpose = -(cubicAlternatingRankChart e p) := by
  ext i j
  change cubicAlternatingRankChart e p j i = -(cubicAlternatingRankChart e p i j)
  unfold cubicAlternatingRankChart
  ring

private theorem skew_rows_pivot_relation (A : CubicRankMatrix) (hs : A.transpose = -A) (hr : A.rank ≤ 2)
    (i j : Fin 96) (hd : A i j ≠ 0) (a b : Fin 96) :
    A i j * A a b = A a j * A i b - A a i * A j b := by
  have hsk (u v : Fin 96) : A v u = -(A u v) := congrFun (congrFun hs u) v
  have hdiag (k : Fin 96) : A k k = 0 := by linarith [hsk k k]
  let M := A.submatrix ![i,j,a] ![i,j,b]
  have hzero : M.det = 0 := by
    by_contra hn
    have hdim : M.rank = 3 := Matrix.rank_of_det_ne_zero hn
    have hle := (A.rank_submatrix_le ![i,j,a] ![i,j,b]).trans hr
    change M.rank ≤ 2 at hle
    omega
  have hexp : A i j * (A i j * A a b - (A a j * A i b - A a i * A j b)) = 0 := by
    rw [Matrix.det_fin_three] at hzero
    change A i i * A j j * A a b - A i i * A j b * A a j - A i j * A j i * A a b +
      A i j * A j b * A a i + A i b * A j i * A a j - A i b * A j j * A a i = 0 at hzero
    rw [hdiag i,hdiag j,hsk i j] at hzero
    linear_combination hzero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hexp).resolve_left hd)

theorem cubicAlternatingRankChart_covers (A : CubicRankMatrix) (hs : A.transpose = -A) (hr : A.rank ≤ 2) :
    ∃ e : CubicPairPivot, ∃ p : CubicPairParameters, cubicAlternatingRankChart e p = A := by
  classical
  by_cases hz : A = 0
  · subst A
    exact ⟨finSumFinEquiv,0,by ext i j; change (0:ℝ)*_ = 0; exact zero_mul _⟩
  have hne : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    exact hz (Matrix.ext fun i j => h i j)
  obtain ⟨i,j,hd⟩ := hne
  have hsk (u v : Fin 96) : A v u = -(A u v) := congrFun (congrFun hs u) v
  have hdiag (v : Fin 96) : A v v = 0 := by linarith [hsk v v]
  have hij : i ≠ j := by rintro rfl; exact hd (hdiag _)
  let ij : Fin 2 → Fin 96 := ![i,j]
  have hinj : Function.Injective ij := by
    intro x y he
    fin_cases x <;> fin_cases y
    · rfl
    · exact False.elim (hij he)
    · exact False.elim (hij he.symm)
    · rfl
  obtain ⟨e,he⟩ := completeFirstPivot (⟨ij,hinj⟩ : Fin 2 ↪ Fin 96)
  have he0 : e (.inl 0) = i := he 0
  have he1 : e (.inl 1) = j := he 1
  let v := fun k : Fin 94 => A (e (.inr k)) j / A i j
  let w := fun k : Fin 94 => A i (e (.inr k)) / A i j
  have hv (k : Fin 96) : pivotRow 0 v (e.symm k) = A k j / A i j := by
    obtain ⟨k,rfl⟩ := e.surjective k
    rw [e.symm_apply_apply]
    cases k with
    | inl k => fin_cases k <;> simp [pivotRow,he0,he1,hdiag,hd]
    | inr k => rfl
  have hw (k : Fin 96) : pivotRow 1 w (e.symm k) = A i k / A i j := by
    obtain ⟨k,rfl⟩ := e.surjective k
    rw [e.symm_apply_apply]
    cases k with
    | inl k => fin_cases k <;> simp [pivotRow,he0,he1,hdiag,hd]
    | inr k => rfl
  refine ⟨e,(A i j,v,w),?_⟩
  apply Matrix.ext
  intro a b
  change A i j * (pivotRow 0 v (e.symm a) * pivotRow 1 w (e.symm b) -
    pivotRow 1 w (e.symm a) * pivotRow 0 v (e.symm b)) = A a b
  rw [hv,hw,hv,hw,hsk a i,hsk j b]
  have hrel := skew_rows_pivot_relation A hs hr i j hd a b
  calc
    _ = (A a j * A i b - A a i * A j b) / A i j := by field_simp [hd] <;> ring
    _ = A a b := (div_eq_iff hd).mpr (hrel.symm.trans (mul_comm _ _))

theorem cubicAlternatingRankChart_dimension :
    finrank ℝ CubicPairParameters = 189 := by
  simp [CubicPairParameters,Module.finrank_prod,Module.finrank_pi]

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.cubicSymmetricRankChart_covers
#print axioms CriticalEmbedding.SignedPencils.P04.cubicAlternatingRankChart_covers
