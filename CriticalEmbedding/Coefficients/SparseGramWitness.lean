import CriticalEmbedding.Coefficients.Checks.SparseSupport
import CriticalEmbedding.Coefficients.Continuation.RectangularSchurNormal
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.IntervalCases

/-!
# Sparse symmetric witnesses and the effective Gram sample

For a rank-`r` symmetric witness, store the entries of its pivot rows
only on their individual stars. One nonzero stored entry fixes the
projective scale. On the matching chart the full witness is proportional
to `Rᵀ adj(A) R`, where `R` is the stored row matrix and `A` is its
principal pivot. Clearing its determinant makes the parametrization
polynomial. The central form is symmetric on the whole parameter domain,
and is nonsingular at the chosen witness.

The same chart gives the actual Gram equation on `Y = P Rᵀ`. Arbitrary
changes in `Y` lift through changes to the pivot columns of `P` alone.
The algebraic construction works over either the real or complex field.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Matrix Set
open scoped BigOperators Classical ContDiff

variable {v r : ℕ}

/-- One slot per position in each pivot row's star, including its diagonal
when that position is permitted by the chosen graph. -/
abbrev SparsePivotSlots (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v) :=
  (a : Fin r) × ↥(star (i a))

/-- The coordinate on `z` is normalized to one. -/
abbrev SparseWitnessCoordinates (K : Type*) (star : Fin v → Finset (Fin v))
    (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i) :=
  {j : SparsePivotSlots star i // j ≠ z} → K

theorem sparseWitnessCoordinateBudget {K : Type*} [Field K]
    (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i)
    (Δ : ℕ) (hdegree : ∀ a, (star a).card ≤ Δ + 1) :
    Module.finrank K (SparseWitnessCoordinates K star i z) + 1 ≤ r * (Δ + 1) := by
  classical
  let J := SparsePivotSlots star i
  have hall : Fintype.card J ≤ r * (Δ+1) := by
    change Fintype.card ((a : Fin r) × ↥(star (i a))) ≤ _
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _a : Fin r, (Δ+1) := Finset.sum_le_sum fun a _ => by simpa using hdegree (i a)
      _ = _ := by simp
  have hz : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨z⟩
  have hc : Fintype.card {a : J // a ≠ z} = Fintype.card J - 1 := by
    rw [Fintype.card_subtype_compl (fun a : J => a = z)]
    simp
  change Module.finrank K ({a : J // a ≠ z} → K) + 1 ≤ _
  rw [Module.finrank_pi, hc]
  omega

variable {K : Type*} [Field K]

def sparsePivotRead (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v)
    (z : SparsePivotSlots star i) (u : SparseWitnessCoordinates K star i z)
    (a : SparsePivotSlots star i) : K :=
  if h : a = z then 1 else u ⟨a,h⟩

def sparseWitnessRows (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v)
    (z : SparsePivotSlots star i) (u : SparseWitnessCoordinates K star i z) :
    Matrix (Fin r) (Fin v) K :=
  fun a b => if hb : b ∈ star (i a) then sparsePivotRead star i z u ⟨a, ⟨b,hb⟩⟩ else 0

/-- Use the upper triangular entry when extending a candidate to a
symmetric pivot. On the actual symmetric matrix it is the original pivot.
All comparisons in this definition are between fixed coordinate indices. -/
def sparseCentralPivot (i : Fin r ↪ Fin v) (R : Matrix (Fin r) (Fin v) K) :
    Matrix (Fin r) (Fin r) K :=
  fun a b => if a ≤ b then R a (i b) else R b (i a)

theorem sparseCentralPivot_symm (i : Fin r ↪ Fin v) (R : Matrix (Fin r) (Fin v) K) :
    (sparseCentralPivot i R).IsSymm := by
  ext a b
  by_cases hab : a = b
  · subst b
    rfl
  · by_cases h : a ≤ b
    · have h' : ¬ b ≤ a := fun h' => hab (le_antisymm h h')
      simp [sparseCentralPivot, h, h']
    · simp [sparseCentralPivot, h, le_of_not_ge h]

theorem sparseCentralPivot_of_symmetric (i : Fin r ↪ Fin v)
    (M : Matrix (Fin v) (Fin v) K) (hM : M.IsSymm) :
    sparseCentralPivot i (M.submatrix i id) = M.submatrix i i := by
  ext a b
  by_cases h : a ≤ b
  · simp [sparseCentralPivot, h]
  · simpa [sparseCentralPivot, h] using hM.apply (i a) (i b)

/-- The central form used on the effective rank-`r` frame. -/
def sparseCentralForm (i : Fin r ↪ Fin v) (R : Matrix (Fin r) (Fin v) K) :
    Matrix (Fin r) (Fin r) K := (sparseCentralPivot i R).adjugate

theorem sparseCentralForm_symm (i : Fin r ↪ Fin v) (R : Matrix (Fin r) (Fin v) K) :
    (sparseCentralForm i R).IsSymm := (sparseCentralPivot_symm i R).adjugate

/-- Full matrix in the original elementary names. -/
def sparseCompletion (i : Fin r ↪ Fin v) (R : Matrix (Fin r) (Fin v) K) :
    Matrix (Fin v) (Fin v) K := R.transpose * (sparseCentralForm i R * R)

theorem sparseCompletion_symm (i : Fin r ↪ Fin v) (R : Matrix (Fin r) (Fin v) K) :
    (sparseCompletion i R).IsSymm := by
  have hs := sparseCentralForm_symm i R
  change (sparseCentralForm i R).transpose = sparseCentralForm i R at hs
  simp only [Matrix.IsSymm, sparseCompletion, Matrix.transpose_mul, Matrix.transpose_transpose,
    hs, Matrix.mul_assoc]

theorem sparseCompletion_rank_le (i : Fin r ↪ Fin v) (R : Matrix (Fin r) (Fin v) K) :
    (sparseCompletion i R).rank ≤ r := by
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using R.transpose.rank_le_width)

theorem sparseCompletion_actual_pivot (M : Matrix (Fin v) (Fin v) K) (hM : M.IsSymm)
    (i : Fin r ↪ Fin v) (hp : (M.submatrix i i).det ≠ 0) (hr : M.rank ≤ r) :
    sparseCompletion i (M.submatrix i id) = (M.submatrix i i).det • M := by
  let A := M.submatrix i i
  let R := M.submatrix i id
  have hcols : M.submatrix id i = R.transpose := by
    ext a b
    exact hM.apply _ _
  have hs : A.det ≠ 0 := hp
  have h := Continuation.reconstructRectangularAtPivot M i i hp hr
  change M = M.submatrix id i * (A⁻¹ * R) at h
  rw [hcols, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.mul_smul] at h
  change R.transpose * ((sparseCentralPivot i R).adjugate * R) = A.det • M
  rw [show sparseCentralPivot i R = A from sparseCentralPivot_of_symmetric i M hM,
    h, smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- Choose a sparse normalized chart for a nonzero actual witness. The
determinant and all scaling factors here are nonzero. The parameter count
is independent of the material plane from the Gram equation. -/
theorem exists_projectiveSparseWitness (star : Fin v → Finset (Fin v))
    (D : Matrix (Fin v) (Fin v) K) (hs : D.IsSymm) (hnz : D ≠ 0)
    (hsupp : ∀ a b, b ∉ star a → D a b = 0) :
    ∃ (i : Fin D.rank ↪ Fin v) (z : SparsePivotSlots star i)
      (u : SparseWitnessCoordinates K star i z) (s : K),
      let R := sparseWitnessRows star i z u
      s ≠ 0 ∧ (R.submatrix id i).det ≠ 0 ∧
      sparseCentralPivot i R = R.submatrix id i ∧
      (sparseCentralForm i R).det ≠ 0 ∧ sparseCompletion i R = s • D := by
  classical
  obtain ⟨i, hp⟩ := Phase1Check.existsPrincipalPivot D hs
  let g (a : SparsePivotSlots star i) := D (i a.1) a.2
  have hne : ∃ z, g z ≠ 0 := by
    by_contra! hz
    have hR : D.submatrix i id = 0 := by
      ext a b
      by_cases hb : b ∈ star (i a)
      · exact hz ⟨a, ⟨b,hb⟩⟩
      · exact hsupp _ _ hb
    apply hnz
    have heq := Continuation.reconstructRectangularAtPivot D i i hp le_rfl
    rw [hR, Matrix.mul_zero, Matrix.mul_zero] at heq
    exact heq
  obtain ⟨z, hz⟩ := hne
  let c := (g z)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hz
  let u : SparseWitnessCoordinates K star i z := fun a => c * g a.val
  let M := c • D
  let R := sparseWitnessRows star i z u
  have hread (a : SparsePivotSlots star i) : sparsePivotRead star i z u a = c * g a := by
    by_cases h : a = z
    · subst a
      simp [sparsePivotRead, c, hz]
    · simp [sparsePivotRead, u, h]
  have hR : R = M.submatrix i id := by
    ext a b
    by_cases hb : b ∈ star (i a)
    · change sparseWitnessRows star i z u a b = c * D (i a) b
      rw [sparseWitnessRows, dif_pos hb]
      exact hread ⟨a,⟨b,hb⟩⟩
    · simp [R, sparseWitnessRows, M, hb, hsupp (i a) b hb]
  have hm : M.IsSymm := by
    ext a b
    change c • D b a = c • D a b
    rw [hs.apply a b]
  have hpM : (M.submatrix i i).det ≠ 0 := by
    change (c • D.submatrix i i).det ≠ 0
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hc) hp
  have hrM : M.rank ≤ D.rank := by
    rw [show M = c • D from rfl, Matrix.rank_smul_of_mem_nonZeroDivisors D
      (mem_nonZeroDivisors_of_ne_zero hc)]
  have hA : sparseCentralPivot i R = M.submatrix i i := by
    rw [hR, sparseCentralPivot_of_symmetric i M hm]
  have hRp : R.submatrix id i = M.submatrix i i := by rw [hR]; rfl
  refine ⟨i, z, u, (M.submatrix i i).det * c, mul_ne_zero hpM hc,
    hRp.symm ▸ hpM, hA.trans hRp.symm, ?_, ?_⟩
  · change (sparseCentralPivot i R).adjugate.det ≠ 0
    rw [hA, Matrix.det_adjugate]
    exact pow_ne_zero _ hpM
  · change sparseCompletion i R = _
    rw [hR, sparseCompletion_actual_pivot M hm i hpM hrM, show M = c • D from rfl, smul_smul]

/-- The original equation and the effective `r`-column Gram agree under
this chart, before restricting the firsts to any particular material plane. -/
theorem sparseSampleGram {a : ℕ} (i : Fin r ↪ Fin v) (R : Matrix (Fin r) (Fin v) K)
    (P : Matrix (Fin a) (Fin v) K) :
    P * sparseCompletion i R * P.transpose =
      (P * R.transpose) * sparseCentralForm i R * (P * R.transpose).transpose := by
  simp only [sparseCompletion, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- All changes of the effective frame lift with support on the original
pivot names. This uses their actual invertible pivot, without requiring
free variation of the unlisted elementary columns. -/
theorem sparseSampleLiftOnPivot {a : ℕ} (i : Fin r ↪ Fin v) (R : Matrix (Fin r) (Fin v) K)
    (hp : (R.submatrix id i).det ≠ 0) (Y : Matrix (Fin a) (Fin r) K) :
    ∃ P : Matrix (Fin a) (Fin v) K, P * R.transpose = Y ∧
      ∀ b j, j ∉ Set.range i → P b j = 0 := by
  classical
  let A := R.submatrix id i
  let E : Matrix (Fin v) (Fin r) K := fun b t => if b = i t then 1 else 0
  have he : R * E = A := by
    ext a t
    change (∑ j : Fin v, R a j * (if j = i t then (1 : K) else 0)) = R a (i t)
    simp [mul_ite]
  have ht : A.transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact hp
  let L := Y * A.transpose⁻¹
  refine ⟨L * E.transpose, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.transpose_mul, he]
    exact Matrix.nonsing_inv_mul_cancel_right A.transpose Y
      (isUnit_iff_ne_zero.mpr ht)
  · intro b j hj
    change ∑ t : Fin r, L b t * (if j = i t then (1 : K) else 0) = 0
    apply Finset.sum_eq_zero
    intro t _
    have hneq : j ≠ i t := fun h => hj ⟨t,h.symm⟩
    simp [hneq]

/-- The effective isotropic row span has dimension at most one half of
the nondegenerate witness rank. This uses the ordinary transpose over
the coefficient field, including over the complex numbers. -/
theorem isotropicEffectiveRank {a : ℕ} (F : Matrix (Fin r) (Fin r) K)
    (hF : F.det ≠ 0) (Y : Matrix (Fin a) (Fin r) K) (hz : Y * F * Y.transpose = 0) :
    2 * Y.rank ≤ r := by
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero hz
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero F Y hF, Y.rank_transpose, Fintype.card_fin] at h
  omega

/-- All ingredients on a *given* bad sample. The dimension cost, isotropic
frame rank, effective Gram zero and nonsingularity of the central form
refer to one normalized chart chosen from the original sparse matrix. -/
theorem sparseGramWitnessAndFrame {a : ℕ}
    (star : Fin v → Finset (Fin v)) (D : Matrix (Fin v) (Fin v) K)
    (hs : D.IsSymm) (hnz : D ≠ 0) (hsupp : ∀ j l, l ∉ star j → D j l = 0)
    (Δ : ℕ) (hdegree : ∀ j, (star j).card ≤ Δ + 1)
    (P : Matrix (Fin a) (Fin v) K) (hz : P * D * P.transpose = 0) :
    ∃ (i : Fin D.rank ↪ Fin v) (z : SparsePivotSlots star i)
        (u : SparseWitnessCoordinates K star i z) (s : K),
      let R := sparseWitnessRows star i z u
      let F := sparseCentralForm i R
      let Y := P * R.transpose
      s ≠ 0 ∧ sparseCompletion i R = s • D ∧
        Module.finrank K (SparseWitnessCoordinates K star i z) + 1 ≤ D.rank*(Δ+1) ∧
        (R.submatrix id i).det ≠ 0 ∧ F.IsSymm ∧ F.det ≠ 0 ∧
        Y * F * Y.transpose = 0 ∧ 2*Y.rank ≤ D.rank := by
  obtain ⟨i,z,u,s,hs₀,hp,_,hF,hcompletion⟩ := exists_projectiveSparseWitness star D hs hnz hsupp
  let R := sparseWitnessRows star i z u
  have hzero : (P * R.transpose) * sparseCentralForm i R * (P * R.transpose).transpose = 0 := by
    rw [← sparseSampleGram, hcompletion, Matrix.mul_smul, Matrix.smul_mul, hz, smul_zero]
  exact ⟨i,z,u,s,hs₀,hcompletion, sparseWitnessCoordinateBudget star i z Δ hdegree,
    hp, sparseCentralForm_symm i R, hF, hzero, isotropicEffectiveRank _ hF _ hzero⟩

/-- At formal ranks three and four the full shape and Gram fee is at
least `2a-1`, after using the actual isotropic rank constraint. -/
theorem sparseGramFee_three_four {a r c : ℕ} (ha : 3 ≤ a)
    (hr : r = 3 ∨ r = 4) (hc : 2*c ≤ r) :
    2*a - 1 ≤ (a-c)*(r-c) + c*(c+1)/2 := by
  rcases hr with rfl | rfl
  · have h : c ≤ 1 := by omega
    interval_cases c <;> omega
  · have h : c ≤ 2 := by omega
    interval_cases c <;> omega

/-- The coefficient-free integer form of the quarter-`ar` bound. -/
theorem sparseGramFee_below_sample {a r c : ℕ} (hr : r ≤ a) (hc : 2*c ≤ r) :
    a*r ≤ 4*((a-c)*(r-c) + c*(c+1)/2) := by
  have ha₁ : a ≤ 2*(a-c) := by omega
  have hr₁ : r ≤ 2*(r-c) := by omega
  have h := Nat.mul_le_mul ha₁ hr₁
  rw [show 2*(a-c)*(2*(r-c)) = 4*((a-c)*(r-c)) by ring] at h
  omega

/-- For formal rank above the sample dimension, the eighth-square fee
also holds with the exact integral triangular term. -/
theorem sparseGramFee_above_sample {a r c : ℕ} (hr : a ≤ r) (hc : c ≤ a) :
    a^2 ≤ 8*((a-c)*(r-c) + c*(c+1)/2) := by
  by_cases h : 2*c ≤ a
  · have ha₁ : a ≤ 2*(a-c) := by omega
    have ha₂ : a ≤ 2*(r-c) := by omega
    have hprod := Nat.mul_le_mul ha₁ ha₂
    rw [show 2*(a-c)*(2*(r-c)) = 4*((a-c)*(r-c)) by ring] at hprod
    rw [pow_two]
    omega
  · have ha₁ : a ≤ 2*c := by omega
    have hsq := Nat.pow_le_pow_left ha₁ 2
    have hdiv : c*(c+1) ≤ 2*(c*(c+1)/2) + 1 := by omega
    have hpos : 0 < c := by omega
    nlinarith

section ActualDerivative

/-- The effective sample with a fixed witness, as an actual continuous
linear operator in the elementary firsts. -/
def effectiveSampleRead {a : ℕ} (R : Matrix (Fin r) (Fin v) ℝ) :
    Continuation.RectBlock a v →L[ℝ] Continuation.RectBlock a r :=
  ContinuousLinearMap.pi fun b => ContinuousLinearMap.pi fun q =>
    ∑ j : Fin v, R q j • ((ContinuousLinearMap.proj j : (Fin v → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj b))

theorem effectiveSampleRead_apply {a : ℕ} (R : Matrix (Fin r) (Fin v) ℝ)
    (P : Continuation.RectBlock a v) (b : Fin a) (q : Fin r) :
    effectiveSampleRead R P b q = (Matrix.of P * R.transpose) b q := by
  simp [effectiveSampleRead, ContinuousLinearMap.sum_apply, Matrix.mul_apply, mul_comm]

theorem effectiveSampleRead_fderiv {a : ℕ} (R : Matrix (Fin r) (Fin v) ℝ)
    (P : Continuation.RectBlock a v) :
    fderiv ℝ (fun X : Continuation.RectBlock a v =>
      (fun b j => (Matrix.of X * R.transpose) b j : Continuation.RectBlock a r)) P =
        effectiveSampleRead R := by
  have he : (fun X : Continuation.RectBlock a v =>
      (fun b j => (Matrix.of X * R.transpose) b j : Continuation.RectBlock a r)) =
      (effectiveSampleRead R : Continuation.RectBlock a v → Continuation.RectBlock a r) := by
    funext X b j
    exact (effectiveSampleRead_apply R X b j).symm
  rw [he]
  exact (effectiveSampleRead R).fderiv

/-- On the finite list of elementary names genuinely used by the pivot
rows, arbitrary jet derivatives suffice for surjectivity of the effective
frame derivative. Behavior of the other material columns is unrestricted. -/
theorem surjective_effectiveSparseFrame_fderiv {a : ℕ} {T : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i)
    (u : SparseWitnessCoordinates ℝ star i z) (jet : T → Continuation.RectBlock a v) (t : T)
    (hdiff : DifferentiableAt ℝ jet t)
    (hp : ((sparseWitnessRows star i z u).submatrix id i).det ≠ 0)
    (hfree : ∀ H : Continuation.RectBlock a v, ∃ v₀ : T,
      ∀ b j, j ∈ Finset.univ.biUnion (fun q => star (i q)) →
        (fderiv ℝ jet t v₀) b j = H b j) :
    Function.Surjective (fderiv ℝ
      (fun q => effectiveSampleRead (sparseWitnessRows star i z u) (jet q)) t) := by
  let R := sparseWitnessRows star i z u
  let C : Continuation.RectBlock a v →L[ℝ] Continuation.RectBlock a r := effectiveSampleRead R
  rw [show fderiv ℝ (fun q => C (jet q)) t = C.comp (fderiv ℝ jet t) from
    (C.hasFDerivAt.comp t hdiff.hasFDerivAt).fderiv]
  intro Y
  obtain ⟨P, hP, _⟩ := sparseSampleLiftOnPivot i R hp (Matrix.of Y)
  obtain ⟨v₀, hv₀⟩ := hfree P
  refine ⟨v₀, ?_⟩
  funext b q
  change effectiveSampleRead R ((fderiv ℝ jet t) v₀) b q = Y b q
  rw [effectiveSampleRead_apply]
  rw [← show (P * R.transpose) b q = Y b q from congrFun (congrFun hP b) q]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ star (i q)
  · exact congrArg (fun a : ℝ => a * R q j)
      (hv₀ b j (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hj⟩))
  · simp only [R, sparseWitnessRows, dif_neg hj, mul_zero]

private theorem smooth_sparseRowEntries (star : Fin v → Finset (Fin v))
    (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i) (a : Fin r) (b : Fin v) :
    ContDiff ℝ ∞ (fun u : SparseWitnessCoordinates ℝ star i z => sparseWitnessRows star i z u a b) := by
  by_cases hb : b ∈ star (i a)
  · let w : SparsePivotSlots star i := ⟨a,⟨b,hb⟩⟩
    simp only [sparseWitnessRows, dif_pos hb]
    change ContDiff ℝ ∞ (fun u : SparseWitnessCoordinates ℝ star i z => sparsePivotRead star i z u w)
    by_cases hw : w = z
    · simp only [sparsePivotRead, dif_pos hw]
      exact contDiff_const
    · simp only [sparsePivotRead, dif_neg hw]
      exact contDiff_apply ℝ (fun _ : {w : SparsePivotSlots star i // w ≠ z} => ℝ) ⟨w,hw⟩
  · simp only [sparseWitnessRows, dif_neg hb]
    exact contDiff_const

/-- Smoothness of all sparse row coordinates, also when the array has
zero slots away from the selected pivot-row stars. -/
theorem contDiff_sparseWitnessRows (star : Fin v → Finset (Fin v))
    (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i) :
    ContDiff ℝ ∞ (fun u : SparseWitnessCoordinates ℝ star i z =>
      (fun a b => sparseWitnessRows star i z u a b : Continuation.RectBlock r v)) :=
  contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => smooth_sparseRowEntries star i z a b

/-- The central symmetric pivot varies smoothly with the same witness
coordinates as the effective frame. -/
theorem contDiff_sparseCentralPivot (star : Fin v → Finset (Fin v))
    (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i) :
    ContDiff ℝ ∞ (fun u : SparseWitnessCoordinates ℝ star i z =>
      (fun a b => sparseCentralPivot i (sparseWitnessRows star i z u) a b :
        Continuation.RectBlock r r)) := by
  apply contDiff_pi.mpr
  intro a
  apply contDiff_pi.mpr
  intro b
  by_cases h : a ≤ b
  · simpa only [sparseCentralPivot, if_pos h] using smooth_sparseRowEntries star i z a (i b)
  · simpa only [sparseCentralPivot, if_neg h] using smooth_sparseRowEntries star i z b (i a)

/-- Joint smoothness of the effective sample in an arbitrary smooth host
that carries both the elementary first field and the sparse witness. -/
theorem contDiff_effectiveSparseFrame {a : ℕ} {T : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i)
    (u : T → SparseWitnessCoordinates ℝ star i z) (P : T → Continuation.RectBlock a v)
    (hP : ContDiff ℝ ∞ P) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun t => effectiveSampleRead (sparseWitnessRows star i z (u t)) (P t)) := by
  apply contDiff_pi.mpr
  intro b
  apply contDiff_pi.mpr
  intro q
  simp only [effectiveSampleRead_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  apply ContDiff.sum
  intro j _
  apply ContDiff.mul _ ((smooth_sparseRowEntries star i z q j).comp hu)
  exact (contDiff_apply ℝ (fun _ : Fin v => ℝ) j).comp
    ((contDiff_apply ℝ (fun _ : Fin a => Fin v → ℝ) b).comp hP)

theorem smoothEntryDet {m : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (M : X → Matrix (Fin m) (Fin m) ℝ) (hM : ∀ a b, ContDiff ℝ ∞ (fun x => M x a b)) :
    ContDiff ℝ ∞ (fun x => (M x).det) := by
  classical
  have hprod (σ : Equiv.Perm (Fin m)) (U : Finset (Fin m)) :
      ContDiff ℝ ∞ (fun x => ∏ a ∈ U, M x (σ a) a) := by
    induction U using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : X => (1 : ℝ)))
    | insert a U ha ih => simpa [Finset.prod_insert ha] using (hM (σ a) a).mul ih
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (hprod σ Finset.univ)

/-- Both the effective sample and its actual central form are smooth in
the sparse witness coordinates used in the projection dimension bill.
In particular the adjugate formula extends over degenerate chart entries. -/
theorem contDiff_sparseCentralForm (star : Fin v → Finset (Fin v))
    (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i) :
    ContDiff ℝ ∞ (fun u : SparseWitnessCoordinates ℝ star i z =>
      (fun a b => sparseCentralForm i (sparseWitnessRows star i z u) a b :
        Continuation.RectBlock r r)) := by
  let A := fun u : SparseWitnessCoordinates ℝ star i z =>
    sparseCentralPivot i (sparseWitnessRows star i z u)
  have hA := contDiff_sparseCentralPivot star i z
  apply contDiff_pi.mpr
  intro a
  apply contDiff_pi.mpr
  intro b
  change ContDiff ℝ ∞ (fun u => (A u).adjugate a b)
  simp_rw [Matrix.adjugate_apply]
  apply smoothEntryDet
  intro p q
  by_cases h : p = b
  · subst p
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simpa only [Matrix.updateRow_ne h] using
      contDiff_pi.mp (contDiff_pi.mp hA p) q

end ActualDerivative

end CriticalEmbedding.Coefficients
