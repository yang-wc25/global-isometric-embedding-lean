import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Max

/-! Phase-one check of the principal pivot and completion argument at lines 925–944. -/

namespace CriticalEmbedding.Coefficients.Phase1Check

variable {K : Type*} [Field K]

private theorem factorColumns {u v r : ℕ} (D : Matrix (Fin u) (Fin v) K)
    (U : Matrix (Fin u) (Fin r) K)
    (hspan : Submodule.span K (Set.range D.col) ≤ Submodule.span K (Set.range U.col)) :
    ∃ X : Matrix (Fin r) (Fin v) K, D = U * X := by
  classical
  have hc (j : Fin v) : ∃ x, U.mulVecLin x = D.col j := by
    apply LinearMap.mem_range.mp
    rw [Matrix.range_mulVecLin]
    exact hspan (Submodule.subset_span (Set.mem_range_self j))
  refine ⟨fun k j => (hc j).choose k, ?_⟩
  ext k j
  exact congrFun (hc j).choose_spec.symm k

theorem existsPrincipalPivot {v : ℕ} (D : Matrix (Fin v) (Fin v) K) (hD : D.IsSymm) :
    ∃ i : Fin D.rank ↪ Fin v, (D.submatrix i i).det ≠ 0 := by
  classical
  have basisCols := Submodule.exists_fun_fin_finrank_span_eq K (Set.range D.col)
  rw [← D.rank_eq_finrank_span_cols] at basisCols
  obtain ⟨f, hmem, hspan, hind⟩ := basisCols
  let idx (k : Fin D.rank) : Fin v := (hmem k).choose
  have hidx (k : Fin D.rank) : D.col (idx k) = f k := (hmem k).choose_spec
  let i : Fin D.rank ↪ Fin v :=
    ⟨idx, fun {k l} h =>
      hind.injective ((hidx k).symm.trans ((congrArg D.col h).trans (hidx l)))⟩
  let U := D.submatrix id i
  let R := D.submatrix i id
  let A := D.submatrix i i
  have hcols : U.col = f := funext hidx
  have hsp : Submodule.span K (Set.range U.col) = Submodule.span K (Set.range D.col) := by
    rw [hcols, hspan]
  have hU : U.rank = D.rank := by
    rw [U.rank_eq_finrank_span_cols, hsp, ← D.rank_eq_finrank_span_cols]
  obtain ⟨X, hDX⟩ := factorColumns D U hsp.ge
  have hRU : R = U.transpose := by
    ext k j
    exact hD.apply j (i k)
  have hRX : R = A * X := by
    ext k j
    exact congrFun (congrFun hDX (i k)) j
  have hA : A.rank = D.rank := by
    refine le_antisymm A.rank_le_width ?_
    calc
      D.rank = U.rank := hU.symm
      _ = U.transpose.rank := U.rank_transpose.symm
      _ = R.rank := congrArg Matrix.rank hRU.symm
      _ = (A * X).rank := congrArg Matrix.rank hRX
      _ ≤ A.rank := Matrix.rank_mul_le_left A X
  have hfull : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa only [Fintype.card_fin] using hA)
  exact ⟨i, ((Matrix.isUnit_iff_isUnit_det A).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp hfull)).ne_zero⟩

private theorem reconstructAtPivot {v r : ℕ} (M : Matrix (Fin v) (Fin v) K)
    (i : Fin r ↪ Fin v) (hp : (M.submatrix i i).det ≠ 0) (hr : M.rank ≤ r) :
    M = M.submatrix id i * ((M.submatrix i i)⁻¹ * M.submatrix i id) := by
  classical
  let U := M.submatrix id i
  let A := M.submatrix i i
  let R := M.submatrix i id
  have hA : A.rank = r := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hp
  have hAU : A.rank ≤ U.rank := U.rank_submatrix_le i id
  have hle : Submodule.span K (Set.range U.col) ≤ Submodule.span K (Set.range M.col) :=
    Submodule.span_mono (fun _ ⟨j, hj⟩ => ⟨i j, hj⟩)
  have hsp : Submodule.span K (Set.range U.col) = Submodule.span K (Set.range M.col) := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [← M.rank_eq_finrank_span_cols, ← U.rank_eq_finrank_span_cols]
    calc
      M.rank ≤ r := hr
      _ = A.rank := hA.symm
      _ ≤ U.rank := hAU
  obtain ⟨X, hMX⟩ := factorColumns M U hsp.ge
  have hRX : R = A * X := by
    ext k j
    exact congrFun (congrFun hMX (i k)) j
  have hX : A⁻¹ * R = X := by
    rw [hRX, Matrix.nonsing_inv_mul_cancel_left A X (isUnit_iff_ne_zero.mpr hp)]
  change M = U * (A⁻¹ * R)
  rw [hX]
  exact hMX

theorem eqOfPivotRows {v r : ℕ} (D E : Matrix (Fin v) (Fin v) K)
    (hD : D.IsSymm) (hE : E.IsSymm) (i : Fin r ↪ Fin v)
    (hp : (D.submatrix i i).det ≠ 0) (hd : D.rank ≤ r) (he : E.rank ≤ r)
    (hrows : D.submatrix i id = E.submatrix i id) : D = E := by
  have hblock : D.submatrix i i = E.submatrix i i := by
    ext k l
    exact congrFun (congrFun hrows k) (i l)
  have hcols : D.submatrix id i = E.submatrix id i := by
    ext j k
    exact (hD.apply (i k) j).trans
      ((congrFun (congrFun hrows k) j).trans (hE.apply j (i k)))
  have hpE : (E.submatrix i i).det ≠ 0 := hblock ▸ hp
  calc
    D = _ := reconstructAtPivot D i hp hd
    _ = E.submatrix id i * ((E.submatrix i i)⁻¹ * E.submatrix i id) := by
      rw [hcols, hblock, hrows]
    _ = E := (reconstructAtPivot E i hpE he).symm

theorem sparseFinrankBound {v r Δ : ℕ}
    (star : Fin v → Finset (Fin v)) (L : Submodule K (Matrix (Fin v) (Fin v) K))
    (hdegree : ∀ j, (star j).card ≤ Δ + 1)
    (hL : ∀ D ∈ L, D.IsSymm ∧ D.rank ≤ r ∧ ∀ j k, k ∉ star j → D j k = 0) :
    Module.finrank K L ≤ r * (Δ + 1) := by
  classical
  let ranks := (Finset.range (r + 1)).filter (fun s => ∃ D : L, D.val.rank = s)
  have rankMem (D : L) : D.val.rank ∈ ranks := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hL D.val D.property).2.1), D, rfl⟩
  have hne : ranks.Nonempty := ⟨_, rankMem 0⟩
  obtain ⟨B, hB⟩ := (Finset.mem_filter.mp (ranks.max'_mem hne)).2
  have hmax (D : L) : D.val.rank ≤ B.val.rank := by
    rw [hB]
    exact ranks.le_max' _ (rankMem D)
  obtain ⟨i, hp⟩ := existsPrincipalPivot B.val (hL B.val B.property).1
  let J := (k : Fin B.val.rank) × ↥(star (i k))
  let project : L →ₗ[K] (J → K) :=
    { toFun := fun H t => H.val (i t.1) t.2.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective project := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro H hH
    have hrow (k : Fin B.val.rank) (j : Fin v) : H.val (i k) j = 0 := by
      by_cases hj : j ∈ star (i k)
      · exact congrFun hH (⟨k, ⟨j, hj⟩⟩ : J)
      · exact (hL H.val H.property).2.2 (i k) j hj
    have hrows : B.val.submatrix i id = (B.val + H.val).submatrix i id := by
      ext k j
      change B.val (i k) j = B.val (i k) j + H.val (i k) j
      rw [hrow, add_zero]
    have heq : B.val = B.val + H.val :=
      eqOfPivotRows B.val (B.val + H.val) (hL B.val B.property).1
        (hL _ (L.add_mem B.property H.property)).1 i hp le_rfl (hmax (B + H)) hrows
    apply Subtype.ext
    exact add_left_cancel (heq.symm.trans (add_zero B.val).symm)
  calc
    Module.finrank K L ≤ Module.finrank K (J → K) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    _ = ∑ k : Fin B.val.rank, (star (i k)).card := by
      simp only [Module.finrank_pi, J, Fintype.card_sigma, Fintype.card_coe]
    _ ≤ ∑ _k : Fin B.val.rank, (Δ + 1) := Finset.sum_le_sum fun k _ => hdegree (i k)
    _ = B.val.rank * (Δ + 1) := by simp
    _ ≤ r * (Δ + 1) := Nat.mul_le_mul_right _ (hL B.val B.property).2.1

#print axioms sparseFinrankBound
#print axioms existsPrincipalPivot
#print axioms eqOfPivotRows

end CriticalEmbedding.Coefficients.Phase1Check
