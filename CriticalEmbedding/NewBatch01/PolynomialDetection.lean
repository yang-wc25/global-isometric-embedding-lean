module

public import CriticalEmbedding.NewBatch01.LowRankCone
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Finset.Sum

/-!
# Polynomial detection by the Schur rank cone

A polynomial of total degree at most `k` is determined by its evaluations with at
most `k` nonzero coordinates. The support of each monomial has at most that many
elements. Restricting to those variables recovers its coefficient without a choice
of decomposition into homogeneous forms.
-/

public section

namespace CriticalEmbedding.NewBatch01

open MvPolynomial

/-- Over the reals, evaluations supported on sets of size at most `k` detect all
coefficients of any polynomial of total degree at most `k`. -/
theorem polynomial_eq_zero_of_sparse_evaluations {ι : Type*} {k : ℕ}
    (p : MvPolynomial ι ℝ) (hd : p.totalDegree ≤ k)
    (hz : ∀ (s : Finset ι), s.card ≤ k → ∀ x : ι → ℝ,
      (∀ i ∉ s, x i = 0) → eval x p = 0) : p = 0 := by
  classical
  apply MvPolynomial.ext
  intro m
  by_cases hm : m ∈ p.support
  · have hcard : m.support.card ≤ k := calc
      m.support.card = ∑ _i ∈ m.support, 1 := by simp
      _ ≤ ∑ i ∈ m.support, m i :=
        Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      _ ≤ k := (le_totalDegree hm).trans hd
    let f : ↥m.support → ι := Subtype.val
    have hf : Function.Injective f := Subtype.val_injective
    have hh : killCompl hf p = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_zero]
      change aeval x ((killCompl hf) p) = 0
      rw [killCompl, comp_aeval_apply]
      apply hz m.support hcard
      intro i hi
      have hf' : i ∉ Set.range f := by
        rintro ⟨j, rfl⟩
        exact hi j.property
      simp [hf']
    have hrange : (m.support : Set ι) ⊆ Set.range f :=
      fun i hi => ⟨⟨i, hi⟩, rfl⟩
    have he := congrArg (fun q : MvPolynomial ↥m.support ℝ =>
      q.coeff (m.comapDomain f hf.injOn)) hh
    simpa [coeff_killCompl, Finsupp.mapDomain_comapDomain f hf m hrange] using he
  · simpa using (Finsupp.notMem_support_iff.mp hm)

/-- Every nonzero polynomial of degree at most `r - 2` reads nonzero somewhere on the
actual Schur cone. The variables index the entries of the square block and all free
coordinates. In particular the conclusion applies to degree at most two for `4 ≤ r`. -/
theorem polynomial_eq_zero_on_schurCone {r d : ℕ}
    (p : MvPolynomial ((Fin r × Fin r) ⊕ Fin d) ℝ) (hd : p.totalDegree ≤ r - 2)
    (hz : ∀ v ∈ schurCone r d,
      eval (Sum.elim (fun ij : Fin r × Fin r => v.1 ij.1 ij.2) v.2) p = 0) : p = 0 := by
  classical
  apply polynomial_eq_zero_of_sparse_evaluations p hd
  intro s hs x hx
  let A : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => x (.inl (i, j))
  let rows := s.toLeft.image Prod.fst
  have hrow : Function.support A.row ⊆ (rows : Set (Fin r)) := by
    rw [Function.support_subset_iff']
    intro i hi
    funext j
    change x (.inl (i, j)) = 0
    apply hx
    intro hij
    exact hi (Finset.mem_image.mpr ⟨(i,j), Finset.mem_toLeft.mpr hij, rfl⟩)
  have hrank : A.rank ≤ r - 2 := calc
    A.rank ≤ rows.card := A.rank_le_card_of_support_subset rows hrow
    _ ≤ s.toLeft.card := Finset.card_image_le
    _ ≤ s.card := Finset.card_toLeft_le
    _ ≤ r - 2 := hs
  have hw := hz (A, fun j => x (.inr j)) hrank
  have he : Sum.elim (fun ij : Fin r × Fin r => A ij.1 ij.2) (fun j => x (.inr j)) = x := by
    funext i
    cases i <;> rfl
  change eval (Sum.elim (fun ij : Fin r × Fin r => A ij.1 ij.2) (fun j => x (.inr j))) p = 0 at hw
  rwa [he] at hw

end CriticalEmbedding.NewBatch01
