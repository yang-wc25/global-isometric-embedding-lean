import CriticalEmbedding.Coefficients.Continuation.FiniteOldPlane
import Mathlib.Logic.Equiv.Prod

/-! Counts for the actual retained incidence graph in manuscript lines 352
and 877–883. All vertex and flag counts use the same chosen line embedding. -/

namespace CriticalEmbedding.Coefficients.Continuation

open scoped Classical

theorem retainedOrderSquare_lt {n : ℕ} (hn : 0 < n) :
    (2 ^ retainedPlaneExponent n)^2 < 16*n := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (retainedPlaneExponent_pos hn).ne'
  have hp : 0 < (2 : ℕ)^t := by positivity
  have hprev : (2^t)^2 + 2^t + 1 < 4*n := by
    by_contra! h
    have hmin := (leastRetainedPlaneOrder n).2
      (show 2^t ∈ {q : ℕ | (∃ a : ℕ, q = 2^a) ∧ 4*n ≤ q^2 + q + 1} from ⟨⟨t, rfl⟩, h⟩)
    rw [ht, pow_succ] at hmin
    omega
  calc
    (2 ^ retainedPlaneExponent n)^2 = 4 * (2^t)^2 := by
      rw [ht, pow_succ (2 : ℕ) t, mul_pow]
      exact Nat.mul_comm _ _
    _ < 16*n := by omega

theorem oldLineDegree {n : ℕ} (hn : 0 < n) (i : Fin (2*n) ⊕ Fin (2*n)) :
    Nat.card {p : RetainedPlanePoint n // p ∈ oldRetainedLines n hn i} =
      2 ^ retainedPlaneExponent n + 1 :=
  (retainedPlaneDegrees hn (oldRetainedLines n hn i) (oldRetainedLines n hn i)).1

/-- Restriction to the retained lines can only decrease the degree of a point. -/
theorem oldPointDegree_le {n : ℕ} (hn : 0 < n) (p : RetainedPlanePoint n) :
    Nat.card {i : Fin (2*n) ⊕ Fin (2*n) // p ∈ oldRetainedLines n hn i} ≤
      2 ^ retainedPlaneExponent n + 1 := by
  let line := oldRetainedLines n hn
  let f : {i : Fin (2*n) ⊕ Fin (2*n) // p ∈ line i} → {l : RetainedPlanePoint n // p ∈ l} :=
    fun i => ⟨line i.val, i.property⟩
  have hf : Function.Injective f := fun i j h =>
    Subtype.ext (line.injective (congrArg Subtype.val h))
  exact (Nat.card_le_card_of_injective f hf).trans_eq (retainedPlaneDegrees hn p p).2

/-- Two distinct retained lines have at most one common point, excluding an
alternating cycle through two lines and two distinct points. -/
theorem oldLines_noFourCycle {n : ℕ} (hn : 0 < n) {i j : Fin (2*n) ⊕ Fin (2*n)}
    (hij : i ≠ j) {p q : RetainedPlanePoint n}
    (hpi : p ∈ oldRetainedLines n hn i) (hqi : q ∈ oldRetainedLines n hn i)
    (hpj : p ∈ oldRetainedLines n hn j) (hqj : q ∈ oldRetainedLines n hn j) : p = q :=
  (Configuration.Nondegenerate.eq_or_eq hpi hqi hpj hqj).resolve_right
    ((oldRetainedLines n hn).injective.ne hij)

/-- Count the actual edge subtype used by the sparse row synthesis. -/
theorem oldFlagCount {n : ℕ} (hn : 0 < n) :
    Nat.card (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) =
      4*n*(2 ^ retainedPlaneExponent n + 1) := by
  let J := Fin (2*n) ⊕ Fin (2*n)
  let P := RetainedPlanePoint n
  let line := oldRetainedLines n hn
  calc
    Nat.card (RetainedFlag P line) = Nat.card (Σ i : J, {p : P // p ∈ line i}) :=
      Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun (i : J) (p : P) => p ∈ line i))
    _ = ∑ i : J, Nat.card {p : P // p ∈ line i} := Nat.card_sigma
    _ = ∑ _i : J, (2 ^ retainedPlaneExponent n + 1) :=
      Finset.sum_congr rfl (fun i _ => oldLineDegree hn i)
    _ = 4*n*(2 ^ retainedPlaneExponent n + 1) := by
      simp [J, Fintype.card_sum] <;> ring

/-- An explicit absolute linear bound on the number of retained-line and
point vertices, valid even for the smallest positive dimension. -/
theorem oldVertexCount_le {n : ℕ} (hn : 0 < n) :
    Nat.card ((Fin (2*n) ⊕ Fin (2*n)) ⊕ RetainedPlanePoint n) ≤ 36*n := by
  let q := 2 ^ retainedPlaneExponent n
  have hq : 0 < q := by dsimp [q]; positivity
  have hq2 : q^2 < 16*n := retainedOrderSquare_lt hn
  have hsmall : q ≤ q^2 := by
    calc
      q = q*1 := (mul_one q).symm
      _ ≤ q*q := Nat.mul_le_mul_left _ hq
      _ = q^2 := (pow_two q).symm
  rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, retainedPlaneCard hn]
  change 2*n + 2*n + (q^2 + q + 1) ≤ 36*n
  omega

/-- The square of the number of actual old edges is at most 1024 n³,
giving the absolute order n^(3/2) edge bound without real square roots. -/
theorem oldFlagCount_sq_le {n : ℕ} (hn : 0 < n) :
    Nat.card (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) ^ 2 ≤ 1024*n^3 := by
  let q := 2 ^ retainedPlaneExponent n
  have hq : 0 < q := by dsimp [q]; positivity
  have hq2 : q^2 < 16*n := retainedOrderSquare_lt hn
  rw [oldFlagCount hn]
  calc
    (4*n*(q+1))^2 ≤ (4*n*(2*q))^2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega : q+1 ≤ 2*q)) _
    _ = 64*n^2*q^2 := by ring
    _ ≤ 64*n^2*(16*n) := Nat.mul_le_mul_left _ hq2.le
    _ = 1024*n^3 := by ring

#print axioms retainedOrderSquare_lt
#print axioms oldLineDegree
#print axioms oldPointDegree_le
#print axioms oldLines_noFourCycle
#print axioms oldFlagCount
#print axioms oldVertexCount_le
#print axioms oldFlagCount_sq_le

end CriticalEmbedding.Coefficients.Continuation
