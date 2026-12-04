import CriticalEmbedding.Incidence.AlgebraTargets
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Evaluated symmetric products

Coordinate consequences of the real short-relation factorization in
the pinned manuscript, lines 363–365 and 539–547.
-/

namespace CriticalEmbedding.Incidence.Funded

open Matrix
open scoped MatrixOrder

/-- A nonzero real factor determines its partner uniquely. -/
theorem symProduct_left_injective {ι : Type*} (u : ι → ℝ) (hu : u ≠ 0) :
    Function.Injective (symProduct u) := by
  obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
    by_contra! h
    apply hu
    funext k
    exact h k
  intro v w h
  have entry (i j : ι) := congrArg (fun A : Matrix ι ι ℝ => A i j) h
  have hkk := entry k k
  change (u k * v k + v k * u k) / 2 = (u k * w k + w k * u k) / 2 at hkk
  have hm : u k * (v k - w k) = 0 := by linear_combination hkk
  have he : v k = w k := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hk)
  funext i
  have hki := entry k i
  change (u k * v i + v k * u i) / 2 = (u k * w i + w k * u i) / 2 at hki
  rw [he] at hki
  have hi : u k * (v i - w i) = 0 := by linear_combination 2 * hki
  exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hk)

/-- A real symmetric product vanishes precisely when one factor vanishes. -/
theorem symProduct_eq_zero_iff {ι : Type*} (u v : ι → ℝ) :
    symProduct u v = 0 ↔ u = 0 ∨ v = 0 := by
  constructor
  · intro h
    by_cases hu : u = 0
    · exact Or.inl hu
    right
    apply symProduct_left_injective u hu
    rw [h]
    ext i j
    simp [symProduct]
  · rintro (rfl | rfl) <;> ext i j <;> simp [symProduct]

private theorem symProduct_eq_half_outer {α : Type*} (x y : α → ℝ) :
    symProduct x y = (1 / 2 : ℝ) • (vecMulVec x y + vecMulVec y x) := by
  ext i j
  change (x i * y j + y i * x j) / 2 = (1 / 2) * (x i * y j + y i * x j)
  ring

/-- Substitute the same rectangular array in both factors of the formal
symmetric tensor. No rank or injectivity assumption on that array is used. -/
theorem congruence_symProduct {ι κ : Type*} [Fintype ι] (P : Matrix κ ι ℝ)
    (u v : ι → ℝ) :
    P * symProduct u v * P.transpose = symProduct (P.mulVec u) (P.mulVec v) := by
  simp only [symProduct_eq_half_outer, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

/-- An evaluated factored relation supplies a genuine first-kernel vector. -/
theorem evaluated_symProduct_eq_zero_iff {ι κ : Type*} [Fintype ι]
    (P : Matrix κ ι ℝ) (u v : ι → ℝ) :
    P * symProduct u v * P.transpose = 0 ↔ P.mulVec u = 0 ∨ P.mulVec v = 0 := by
  rw [congruence_symProduct, symProduct_eq_zero_iff]

private theorem right_coord_zero_of_zero_column {ι : Type*}
    (u v : ι → ℝ) (hu : u ≠ 0) (j : ι) (hcol : ∀ i, symProduct u v i j = 0) :
    v j = 0 := by
  by_contra hv
  have hdiag := hcol j
  change (u j * v j + v j * u j) / 2 = 0 at hdiag
  have hmul : u j * v j = 0 := by linear_combination hdiag
  have huj := (mul_eq_zero.mp hmul).resolve_right hv
  apply hu
  funext i
  have he := hcol i
  change (u i * v j + v i * u j) / 2 = 0 at he
  rw [huj, mul_zero, add_zero] at he
  have hi : u i * v j = 0 := by linear_combination 2 * he
  exact (mul_eq_zero.mp hi).resolve_right hv

/-- Both factors of a nonzero product are supported on the nonzero columns
of the formal matrix. The indices need not be finite for this assertion. -/
theorem symProduct_zero_column_iff {ι : Type*} (u v : ι → ℝ) (hu : u ≠ 0)
    (hv : v ≠ 0) (j : ι) :
    (∀ i, symProduct u v i j = 0) ↔ u j = 0 ∧ v j = 0 := by
  constructor
  · intro hc
    have hc' (i : ι) : symProduct v u i j = 0 := by
      change (v i * u j + u i * v j) / 2 = 0
      rw [add_comm]
      exact hc i
    exact ⟨right_coord_zero_of_zero_column v u hv j hc',
      right_coord_zero_of_zero_column u v hu j hc⟩
  · rintro ⟨huj, hvj⟩ i
    simp [symProduct, huj, hvj]

/-- For a semidefinite formal matrix of either sign, vanishing of its real
material congruence places its entire image in the first kernel. -/
theorem semidefinite_congruence_zero_iff {ι κ : Type*} [Fintype ι]
    (P : Matrix κ ι ℝ) (D : Matrix ι ι ℝ) (hD : D.PosSemidef ∨ (-D).PosSemidef) :
    P * D * P.transpose = 0 ↔ P * D = 0 := by
  classical
  have positive (T : Matrix ι ι ℝ) (hT : T.PosSemidef)
      (hzero : P * T * P.transpose = 0) : P * T = 0 := by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hT.nonneg
    change T = B * B.conjTranspose at hB
    rw [hB] at hzero ⊢
    apply (Matrix.mul_self_mul_conjTranspose_eq_zero B P).mpr
    apply Matrix.self_mul_conjTranspose_eq_zero.mp
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.mul_assoc] using hzero
  constructor
  · intro h
    rcases hD with hp | hn
    · exact positive D hp h
    · have hneg : P * (-D) * P.transpose = 0 := by simpa using h
      simpa using positive (-D) hn hneg
  · intro h
    rw [h, Matrix.zero_mul]

private theorem symProduct_add_sub {ι : Type*} (x y : ι → ℝ) :
    symProduct (x + y) (x - y) = covectorSquare x - covectorSquare y := by
  ext i j
  change ((x i + y i) * (x j - y j) + (x i - y i) * (x j + y j)) / 2 =
    x i * x j - y i * y j
  ring

private theorem covectorSquare_single {ι : Type*} [DecidableEq ι] (k : ι) (r : ℝ) :
    covectorSquare (Pi.single k r : ι → ℝ) = diagonal (Pi.single k (r * r)) := by
  ext i j
  by_cases h : i = j
  · subst j
    by_cases h : i = k <;> simp [covectorSquare, Pi.single_apply, h]
  · by_cases hik : i = k
    · subst i
      simp [covectorSquare, Pi.single_apply, h, Ne.symm h]
    · simp [covectorSquare, Pi.single_apply, h, hik]

/-- Every indefinite real symmetric matrix of rank at most two factors as
a symmetric product. The positive and negative eigenvalues and the factors
are derived from the matrix. -/
theorem exists_symProduct_of_indefinite_rank_le_two {ι : Type*} [Fintype ι]
    (D : Matrix ι ι ℝ) (hsym : D.IsSymm) (hr : D.rank ≤ 2)
    (hpos : ¬D.PosSemidef) (hneg : ¬(-D).PosSemidef) :
    ∃ u v : ι → ℝ, D = symProduct u v := by
  classical
  have hD : D.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hsym
  let d := hD.eigenvalues
  let U : Matrix ι ι ℝ := hD.eigenvectorUnitary
  have hspec : D = U * diagonal d * U.transpose := by
    simpa only [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
      using hD.spectral_theorem
  obtain ⟨a, ha⟩ : ∃ a, 0 < d a := by
    by_contra! hall
    apply hneg
    have hd : (diagonal (-d)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr (fun i => neg_nonneg.mpr (hall i))
    change (diagonal fun i => -d i).PosSemidef at hd
    rw [← Matrix.diagonal_neg] at hd
    rw [hspec]
    simpa only [Matrix.mul_neg, Matrix.neg_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hd.mul_mul_conjTranspose_same U
  obtain ⟨b, hb⟩ : ∃ b, d b < 0 := by
    by_contra! hall
    exact hpos (hD.posSemidef_iff_eigenvalues_nonneg.mpr hall)
  have hab : a ≠ b := fun h => (h ▸ ha).not_ge hb.le
  let nz := Finset.univ.filter (fun i => d i ≠ 0)
  have hcard : nz.card ≤ 2 := by
    simpa only [hD.rank_eq_card_non_zero_eigs, Fintype.card_subtype, nz, d] using hr
  have hsub : ({a,b} : Finset ι) ⊆ nz := by
    intro i hi
    rcases Finset.mem_insert.mp hi with h | h
    · subst i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.ne'⟩
    · rw [Finset.mem_singleton] at h
      subst i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.ne⟩
  have hpair : ({a,b} : Finset ι) = nz :=
    Finset.eq_of_subset_of_card_le hsub (by simpa [hab] using hcard)
  have hother (i : ι) (hia : i ≠ a) (hib : i ≠ b) : d i = 0 := by
    by_contra h
    have hi : i ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [← hpair] at hi
    simp [hia, hib] at hi
  let x : ι → ℝ := Pi.single a (Real.sqrt (d a))
  let y : ι → ℝ := Pi.single b (Real.sqrt (-d b))
  have factor : diagonal d = symProduct (x + y) (x - y) := by
    rw [symProduct_add_sub]
    unfold x y
    rw [covectorSquare_single, covectorSquare_single, Matrix.diagonal_sub]
    congr 1
    funext i
    by_cases hia : i = a
    · subst i
      simp [hab, Real.mul_self_sqrt ha.le]
    by_cases hib : i = b
    · subst i
      simp [Ne.symm hab, Real.mul_self_sqrt (neg_nonneg.mpr hb.le)]
    simp [hia, hib, hother i hia hib]
  exact ⟨U.mulVec (x + y), U.mulVec (x - y), hspec.trans <| by
    rw [factor, congruence_symProduct]⟩

/-- Orient the factorization of an actual indefinite null so the first
factor is annihilated by the given P. Both factor supports are contained
in the nonzero columns of D. No genericity of P is assumed. -/
theorem exists_kernel_factor_of_indefinite_null {ι κ : Type*} [Fintype ι]
    (P : Matrix κ ι ℝ) (D : Matrix ι ι ℝ) (hsym : D.IsSymm) (hr : D.rank ≤ 2)
    (hpos : ¬D.PosSemidef) (hneg : ¬(-D).PosSemidef)
    (hzero : P * D * P.transpose = 0) :
    ∃ u v : ι → ℝ, u ≠ 0 ∧ v ≠ 0 ∧ D = symProduct u v ∧ P.mulVec u = 0 ∧
      ∀ j, (∀ i, D i j = 0) ↔ u j = 0 ∧ v j = 0 := by
  obtain ⟨u, v, h⟩ := exists_symProduct_of_indefinite_rank_le_two D hsym hr hpos hneg
  have hn : D ≠ 0 := fun hd => hpos (hd ▸ Matrix.PosSemidef.zero)
  have hprod : symProduct u v ≠ 0 := fun hz => hn (h.trans hz)
  have hu : u ≠ 0 := fun hz => hprod ((symProduct_eq_zero_iff _ _).mpr (Or.inl hz))
  have hv : v ≠ 0 := fun hz => hprod ((symProduct_eq_zero_iff _ _).mpr (Or.inr hz))
  rw [h] at hzero
  rcases (evaluated_symProduct_eq_zero_iff P u v).mp hzero with hPu | hPv
  · exact ⟨u, v, hu, hv, h, hPu, fun j => h ▸ symProduct_zero_column_iff u v hu hv j⟩
  · have h' : D = symProduct v u := h.trans <| by
      ext i j
      change (u i * v j + v i * u j) / 2 = (v i * u j + u i * v j) / 2
      rw [add_comm]
    exact ⟨v, u, hv, hu, h', hPv, fun j => h' ▸ symProduct_zero_column_iff v u hv hu j⟩

end CriticalEmbedding.Incidence.Funded
