import CriticalEmbedding.Coefficients.Continuation.RectangularMinorCover
import CriticalEmbedding.Coefficients.Continuation.RectangularRankIncidence

/-! Rank-loss-two avoidance on the full finite rectangular array in a single
parameter family, for the short-column test at manuscript line 363. -/

namespace CriticalEmbedding.ThirdBatch03

open Set MeasureTheory CriticalEmbedding.Coefficients.Continuation
open scoped ContDiff

/-- Put a prescribed ordered pivot first in a permutation of the full carrier. -/
private theorem extendPivot {r n : ℕ} (hr : r ≤ n) (f : Fin r ↪ Fin n) :
    ∃ e : (Fin r ⊕ Fin (n - r)) ≃ Fin n, ∀ i, e (.inl i) = f i := by
  let e : (Fin r ⊕ Fin (n - r)) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun i : Fin r => e (.inl i)) f (e.injective.comp Sum.inl_injective) f.injective
  exact ⟨e.trans σ, hσ⟩

private noncomputable def permuteArray {r n j : ℕ}
    (e : (Fin r ⊕ Fin (n - r)) ≃ Fin n) (f : (Fin r ⊕ Fin (j - r)) ≃ Fin j) :
    (Fin n → Fin j → ℝ) →L[ℝ] ((Fin r ⊕ Fin (n - r)) → (Fin r ⊕ Fin (j - r)) → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun k =>
    (ContinuousLinearMap.proj (f k) : (Fin j → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj (e i))

private theorem onto_permuteArray {r n j : ℕ}
    (e : (Fin r ⊕ Fin (n - r)) ≃ Fin n) (f : (Fin r ⊕ Fin (j - r)) ≃ Fin j) :
    Function.Surjective (permuteArray e f) := by
  intro y
  refine ⟨fun i k => y (e.symm i) (f.symm k), ?_⟩
  funext i k
  change y (e.symm (e i)) (f.symm (f k)) = y i k
  simp

private noncomputable def pivotReadout {r n j : ℕ}
    (e : (Fin r ⊕ Fin (n - r)) ≃ Fin n) (f : (Fin r ⊕ Fin (j - r)) ≃ Fin j) :
    (Fin n → Fin j → ℝ) →L[ℝ] RectangularData r (n-r) (j-r) :=
  (regroupRectangular r (n-r) (j-r)).comp (permuteArray e f)

private theorem pivotReadout_rank {r n j : ℕ}
    (e : (Fin r ⊕ Fin (n - r)) ≃ Fin n) (f : (Fin r ⊕ Fin (j - r)) ≃ Fin j)
    (a : Fin n → Fin j → ℝ) :
    let w := pivotReadout e f a
    (Matrix.fromBlocks (Matrix.of w.1.1) (Matrix.of w.1.2.1)
      (Matrix.of w.1.2.2) (Matrix.of w.2)).rank = (Matrix.of a).rank := by
  let w := pivotReadout e f a
  have h : Matrix.fromBlocks (Matrix.of w.1.1) (Matrix.of w.1.2.1)
      (Matrix.of w.1.2.2) (Matrix.of w.2) = (Matrix.of a).submatrix e f := by
    ext i k
    cases i <;> cases k <;> rfl
  exact (congrArg Matrix.rank h).trans ((Matrix.of a).rank_submatrix e f)

/-- All pivot choices and every rank at least two below the column count are
controlled for the same readout and in the same raw parameter space. -/
theorem rectangularLossTwo_projection_null
    {p n j : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (U : Set X) (hU : IsOpen U)
    (a : (Fin p → ℝ) × X → (Fin n → Fin j → ℝ))
    (ha : ContDiffOn ℝ ∞ a (univ ×ˢ U))
    (hsub : ∀ (z : (Fin p → ℝ) × X), z.2 ∈ U →
      (Matrix.of (a z)).rank + 2 ≤ j →
      Function.Surjective (fderiv ℝ (fun q => a (q, z.2)) z.1))
    (hdim : ∀ r : ℕ, r ≤ n → r + 2 ≤ j →
      Module.finrank ℝ X < (n - r) * (j - r)) :
    volume (Prod.fst '' {z : (Fin p → ℝ) × X |
      z.2 ∈ U ∧ (Matrix.of (a z)).rank + 2 ≤ j}) = 0 := by
  classical
  let R := {r : ℕ // r ≤ n ∧ r + 2 ≤ j}
  let E (r : R) := (Fin r.val ⊕ Fin (n-r.val)) ≃ Fin n
  let F (r : R) := (Fin r.val ⊕ Fin (j-r.val)) ≃ Fin j
  let bad (r : R) (e : E r) (f : F r) :=
    rectangularRankBadMarks U (fun z => pivotReadout e f (a z))
  have hnull (r : R) (e : E r) (f : F r) : volume (Prod.fst '' bad r e f) = 0 := by
    let L := pivotReadout e f
    apply rectangularRankBadProjectionNull U hU (fun z => L (a z))
      (L.contDiff.comp_contDiffOn ha) _ (hdim r.val r.property.1 r.property.2)
    intro z hz
    have hrank : (Matrix.of (a z)).rank ≤ r.val := (pivotReadout_rank e f (a z)).symm.le.trans hz.2.2
    have hs := hsub z hz.1 ((Nat.add_le_add_right hrank 2).trans r.property.2)
    have hza : z ∈ (univ ×ˢ U) := ⟨mem_univ _, hz.1⟩
    have hdiff := (ha.contDiffAt ((isOpen_univ.prod hU).mem_nhds hza)).differentiableAt (by simp)
    have hfix := hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2
    have hslice : DifferentiableAt ℝ (fun q => a (q, z.2)) z.1 :=
      hdiff.comp z.1 hfix.differentiableAt
    have hchain := (L.hasFDerivAt.comp z.1 hslice.hasFDerivAt).fderiv
    change Function.Surjective (fderiv ℝ (L ∘ fun q => a (q, z.2)) z.1)
    rw [hchain]
    exact ((regroupRectangular_surjective _ _ _).comp (onto_permuteArray e f)).comp hs
  apply measure_mono_null (t := ⋃ (r : R) (e : E r) (f : F r), Prod.fst '' bad r e f)
    _ (measure_iUnion_null fun r => measure_iUnion_null fun e => measure_iUnion_null (hnull r e))
  rintro _ ⟨z, ⟨hz, hdef⟩, rfl⟩
  let A := Matrix.of (a z)
  let r : R := ⟨A.rank, A.rank_le_height, hdef⟩
  obtain ⟨i, k, hik⟩ := existsInvertibleRectangularPivot A
  obtain ⟨e, he⟩ := extendPivot r.property.1 i
  obtain ⟨f, hf⟩ := extendPivot (show r.val ≤ j by have := r.property.2; omega) k
  refine mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨f, z, ?_, rfl⟩⟩⟩
  refine ⟨hz, ?_, (pivotReadout_rank e f (a z)).le⟩
  have hminor : Matrix.of (pivotReadout e f (a z)).1.1 = A.submatrix i k := by
    ext u v
    change a z (e (.inl u)) (f (.inl v)) = a z (i u) (k v)
    rw [he, hf]
  change (Matrix.of (pivotReadout e f (a z)).1.1).det ≠ 0
  rwa [hminor]

/-- The absolute dimension budget pays for every rank in any union of two
supports of size at most d, including the low-dimensional boundary cases. -/
theorem short_support_rank_codimension
    {n d j r : ℕ} (hd : 4 * d < n + 4)
    (hj : j ≤ 2 * d) (hr : r + 2 ≤ j) :
    n < (n - r) * (j - r) := by
  have hn : n < (n-r) * 2 := by omega
  exact hn.trans_le (Nat.mul_le_mul_left _ (show 2 ≤ j-r by omega))

theorem rectangularLossTwo_projection_null_of_short_support
    {p n j d : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hX : Module.finrank ℝ X = n)
    (hd : 4 * d < n + 4) (hj : j ≤ 2 * d)
    (U : Set X) (hU : IsOpen U)
    (a : (Fin p → ℝ) × X → (Fin n → Fin j → ℝ))
    (ha : ContDiffOn ℝ ∞ a (univ ×ˢ U))
    (hsub : ∀ (z : (Fin p → ℝ) × X), z.2 ∈ U →
      (Matrix.of (a z)).rank + 2 ≤ j →
      Function.Surjective (fderiv ℝ (fun q => a (q, z.2)) z.1)) :
    volume (Prod.fst '' {z : (Fin p → ℝ) × X |
      z.2 ∈ U ∧ (Matrix.of (a z)).rank + 2 ≤ j}) = 0 := by
  apply rectangularLossTwo_projection_null U hU a ha hsub
  intro r _ hr
  rw [hX]
  exact short_support_rank_codimension hd hj hr

end CriticalEmbedding.ThirdBatch03
