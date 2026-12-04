import CriticalEmbedding.Coefficients.Continuation.FiniteOldPlane
import CriticalEmbedding.Incidence.PairPayment

/-! The elected old directed shifts enter the sparse synthesis and the pair
payment of the same retained incidence table (lines 354–361 and 814–826).
Material substitution reads every primary from the very same elected integer
matrix and uses a single point covector for the two incident edges. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set
open scoped Classical

/-- The synthesis, defined on the actual edge names, has unique coefficients
and its image is precisely the simultaneous kernel of the original line readings. -/
def OldPlaneSparseSpan {n : ℕ} (hn : 0 < n) (O : Type*)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ) : Prop := by
  classical
  let inc := fun i (p : RetainedPlanePoint n) => p ∈ oldRetainedLines n hn i
  letI : Fintype (Incidence.OldRows.Edge inc) := Fintype.ofFinite _
  let synth := (Incidence.OldRows.synth c : Incidence.OldRows.Coefficients inc O → Incidence.OldRows.SparseArray inc O)
  exact Function.Injective synth ∧ range synth = {D | ∀ i, Incidence.OldRows.reading c D i = 0}

theorem oldPlaneSparseSpan_of_nonzero {n : ℕ} (hn : 0 < n) (O : Type*)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ) (hc : ∀ s, c s ≠ 0) :
    OldPlaneSparseSpan hn O c := by
  classical
  let inc := fun i (p : RetainedPlanePoint n) => p ∈ oldRetainedLines n hn i
  letI : Fintype (Incidence.OldRows.Edge inc) := Fintype.ofFinite _
  exact Incidence.OldRows.synth_injective_and_range (inc := inc) (O := O) c hc

/-- The material covectors have the same donor point. The two signed edge
weights and the tangent remainder use the actual elected denominator. -/
def PaidOldPair {X : Type*} (u v e : X → ℝ) (a b c d : ℝ) : Prop :=
  let den := a*c + b*d
  den ≠ 0 ∧
    Incidence.Funded.symProduct u v =
      (c*d) • Incidence.Funded.covectorSquare e
        - (a*d/den) • Incidence.Funded.covectorSquare (fun i => u i - c*e i)
        - (b*c/den) • Incidence.Funded.covectorSquare (fun i => v i - d*e i)
        + den⁻¹ • Incidence.Funded.symProduct (fun i => a*u i + b*v i)
            (fun i => d*u i + c*v i - 2*c*d*e i)

theorem oldPlanePairPayment {X : Type*} (u v e : X → ℝ) (a b c d : ℝ)
    (h : a*c + b*d ≠ 0) : PaidOldPair u v e a b c d :=
  ⟨h, Incidence.Funded.pair_payment_of_ne_zero u v e a b c d h⟩

/-- One witness gives the complete normalized open-set membership, all old
integer tests, the exact master rows and the restored physical shifts.
With that same old matrix and those same shifts it gives sparse coefficient
uniqueness, the reading kernels and every funded pair after material substitution. -/
theorem electPaidOldPlane {Master X O : Type*} [Fintype Master] {Row Name Axis : Master → Type*}
    [∀ m, Fintype (Row m)] [∀ m, Fintype (Name m)] [∀ m, Fintype (Axis m)]
    {n : ℕ} (hn : 0 < n) (T : ∀ m, Matrix (Name m) (Row m) ℚ)
    (W : Set (OldRealArray n × MasterRealArrays Row Name Axis ×
      (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ)))
    (hW : IsOpen W) (hseed : HasNumericalSeed n T W) (Nmin : Master → ℕ) :
    let line := oldRetainedLines n hn
    let J := Fin (2*n) ⊕ Fin (2*n)
    let S := RetainedFlag (RetainedPlanePoint n) line
    ∃ (N₁ N₂ : ℕ) (A : Matrix J (Fin (n/20)) ℤ)
      (N : Master → ℕ) (a : ∀ m, Row m × Axis m → ℤ) (b : ∀ m, Matrix (Name m) (Axis m) ℤ)
      (normalized c : S → ℝ), 0 < N₁ ∧ 0 < N₂ ∧ ElectedOldRowTests n A ∧
      (∀ m, 0 < N m ∧ Nmin m ≤ N m) ∧
      ((fun i j => (A i j : ℝ) / oldBatchScale N₁ N₂ i),
        ((fun m => scaledIntegerVector (a m) (N m)),
          fun m (ij : Name m × Axis m) => (b m ij.1 ij.2 : ℝ) / N m), normalized) ∈ W ∧
      (∀ m i j, (b m i j : ℚ) / N m = ∑ k, T m i k * ((a m (k,j) : ℚ) / N m)) ∧
      (∀ s : S, c s = oldBatchScale N₁ N₂ s.val.1 * normalized s) ∧
      (∀ s, c s ≠ 0) ∧ OldPlaneSparseSpan hn O c ∧
      ∀ (material : X → Fin (n/20) → ℝ) (donor : RetainedPlanePoint n → X → ℝ)
        (ij : DistinctOldPair J) (h k : OldHarmonic),
        PaidOldPair
          (fun x => dotProduct (fun j => (A ij.val.1 j : ℝ)) (material x))
          (fun x => dotProduct (fun j => (A ij.val.2 j : ℝ)) (material x))
          (donor (retainedPairPoint line ij)) ((h : ℤ) : ℝ) ((k : ℤ) : ℝ)
          (c (retainedPairLeft line ij)) (c (retainedPairRight line ij)) := by
  obtain ⟨N₁, N₂, A, N, a, b, z, c, h₁, h₂, hA, hN, hmem, hexact, hscale, hc, hpairs⟩ :=
    electInFiniteOldPlane hn T W hW hseed Nmin
  refine ⟨N₁, N₂, A, N, a, b, z, c, h₁, h₂, hA, hN, hmem, hexact, hscale, hc,
    oldPlaneSparseSpan_of_nonzero hn O c hc, ?_⟩
  intro material donor ij h k
  exact oldPlanePairPayment _ _ _ _ _ _ _ (hpairs ij h k)

#print axioms oldPlaneSparseSpan_of_nonzero
#print axioms oldPlanePairPayment
#print axioms electPaidOldPlane

end CriticalEmbedding.Coefficients.Continuation
