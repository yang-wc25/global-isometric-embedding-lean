import CriticalEmbedding.Coefficients.Continuation.RestoredDirectedShifts
import CriticalEmbedding.Incidence.OldRowSynthesis
import Mathlib.Combinatorics.Configuration

/-! The two actual retained flags in every old pair, and the finite physical
shift walls at those flags. The finite plane and its retained-line embedding
are inputs, as at manuscript lines 352–354, 814–825 and 1165–1180. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set
open scoped Classical

abbrev RetainedFlag (P : Type*) {J L : Type*} [Membership P L] (line : J ↪ L) :=
  Incidence.OldRows.Edge (fun (i : J) (p : P) => p ∈ line i)

abbrev DistinctOldPair (J : Type*) := {ij : J × J // ij.1 ≠ ij.2}

abbrev OldHarmonic := ↥({-2, -1, 1, 2} : Finset ℤ)

theorem oldHarmonic_ne_zero (a : OldHarmonic) : ((a : ℤ) : ℝ) ≠ 0 := by
  have ha : (a : ℤ) ≠ 0 := by
    intro h
    have hmem := a.property
    rw [h] at hmem
    exact (by decide : (0 : ℤ) ∉ ({-2, -1, 1, 2} : Finset ℤ)) hmem
  exact_mod_cast ha

section Flags

variable {J P L : Type*} [Membership P L] [Configuration.HasPoints P L]

/-- This point belongs to both actual lines in the ordered pair. -/
def retainedPairPoint (line : J ↪ L) (ij : DistinctOldPair J) : P :=
  Configuration.HasPoints.mkPoint (P := P) (line.injective.ne ij.property)

def retainedPairLeft (line : J ↪ L) (ij : DistinctOldPair J) : RetainedFlag P line :=
  ⟨(ij.val.1, retainedPairPoint line ij),
    (Configuration.HasPoints.mkPoint_ax (P := P) (line.injective.ne ij.property)).1⟩

def retainedPairRight (line : J ↪ L) (ij : DistinctOldPair J) : RetainedFlag P line :=
  ⟨(ij.val.2, retainedPairPoint line ij),
    (Configuration.HasPoints.mkPoint_ax (P := P) (line.injective.ne ij.property)).2⟩

/-- The slots have the prescribed distinct owners and exactly the same point. -/
theorem retainedPairFlags (line : J ↪ L) (ij : DistinctOldPair J) :
    (retainedPairLeft (P := P) line ij).val.1 = ij.val.1 ∧
    (retainedPairRight (P := P) line ij).val.1 = ij.val.2 ∧
    (retainedPairLeft (P := P) line ij).val.2 = (retainedPairRight (P := P) line ij).val.2 ∧
    retainedPairLeft (P := P) line ij ≠ retainedPairRight line ij := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact fun h => ij.property (congrArg (fun s : RetainedFlag P line => s.val.1) h)

/-- Identifies the constructed point with every common material donor label. -/
theorem eq_retainedPairPoint (line : J ↪ L) (ij : DistinctOldPair J) {p : P}
    (hl : p ∈ line ij.val.1) (hr : p ∈ line ij.val.2) : p = retainedPairPoint line ij := by
  have hu := Configuration.HasPoints.existsUnique_point P L (line ij.val.1) (line ij.val.2)
    (line.injective.ne ij.property)
  exact hu.unique ⟨hl, hr⟩ (Configuration.HasPoints.mkPoint_ax (P := P) (line.injective.ne ij.property))

end Flags

/-- One physical election avoids zero at every actual incidence and all sixteen
signed old-harmonic walls at each ordered pair of distinct retained lines.
The actual shifts live on the edge type consumed by the old sparse rows. -/
theorem electOldIncidenceShifts {P L Master : Type*} [Membership P L] [Configuration.HasPoints P L]
    [Finite P] [Fintype Master] {Row Name Axis : Master → Type*}
    [∀ m, Fintype (Row m)] [∀ m, Fintype (Name m)] [∀ m, Fintype (Axis m)]
    {n : ℕ} (hn : 0 < n) (line : (Fin (2 * n) ⊕ Fin (2 * n)) ↪ L)
    (T : ∀ m, Matrix (Name m) (Row m) ℚ)
    (W : Set (OldRealArray n × MasterRealArrays Row Name Axis × (RetainedFlag P line → ℝ)))
    (hW : IsOpen W) (hseed : HasNumericalSeed n T W) (Nmin : Master → ℕ) :
    HasRestoredNumericalElection n T W Nmin (fun s : RetainedFlag P line => s.val.1)
      (fun actual => (∀ s, actual s ≠ 0) ∧
        ∀ (ij : DistinctOldPair (Fin (2 * n) ⊕ Fin (2 * n))) (a b : OldHarmonic),
          ((a : ℤ) : ℝ) * actual (retainedPairLeft line ij) +
          ((b : ℤ) : ℝ) * actual (retainedPairRight line ij) ≠ 0) := by
  classical
  let J := Fin (2 * n) ⊕ Fin (2 * n)
  let S := RetainedFlag P line
  let D := S ⊕ (DistinctOldPair J × OldHarmonic × OldHarmonic)
  letI : Fintype S := Fintype.ofFinite S
  letI : Fintype D := Fintype.ofFinite D
  let wall : D → (S → ℝ) →L[ℝ] ℝ := Sum.elim (fun s => ContinuousLinearMap.proj s)
    (fun d => ((d.2.1 : ℤ) : ℝ) • ContinuousLinearMap.proj (retainedPairLeft line d.1) +
      ((d.2.2 : ℤ) : ℝ) • ContinuousLinearMap.proj (retainedPairRight line d.1))
  have hwall (d : D) : wall d ≠ 0 := by
    rcases d with s | ⟨ij, a, b⟩
    · intro hz
      have h := DFunLike.congr_fun hz (Pi.single s (1 : ℝ))
      simpa [wall] using h
    · intro hz
      have hne := (retainedPairFlags (P := P) line ij).2.2.2.symm
      apply oldHarmonic_ne_zero a
      have h := DFunLike.congr_fun hz (Pi.single (retainedPairLeft line ij) (1 : ℝ))
      simpa [wall, hne] using h
  obtain ⟨N₁, N₂, A, N, a, b, cmp, actual, h₁, h₂, hA, hN, hmem, hexact, hscale, htest⟩ :=
    commonNumericalElectionRestored hn T W hW hseed Nmin (fun s : S => s.val.1) wall hwall
  refine ⟨N₁, N₂, A, N, a, b, cmp, actual, h₁, h₂, hA, hN, hmem, hexact, hscale, ?_, ?_⟩
  · intro s
    simpa [wall] using htest (Sum.inl s)
  · intro ij u v
    simpa [wall] using htest (Sum.inr (ij, u, v))

#print axioms oldHarmonic_ne_zero
#print axioms retainedPairFlags
#print axioms eq_retainedPairPoint
#print axioms electOldIncidenceShifts

end CriticalEmbedding.Coefficients.Continuation
