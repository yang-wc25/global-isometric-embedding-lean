import CriticalEmbedding.Coefficients.Continuation.OldIncidenceShifts
import CriticalEmbedding.Incidence.PlaneOrderTarget
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-! The finite field plane of the prescribed least power-of-two order,
its retained old lines and their actual directed shifts (lines 349–354 and
1165–1180). The projective points and line normals use the existing incidence
group representation. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set
open scoped Classical

theorem finiteFieldPlaneCard (K : Type*) [Field K] [Finite K] :
    Nat.card (Incidence.FieldPlanePoint K) = (Nat.card K)^2 + Nat.card K + 1 := by
  have hdim : Module.finrank K (Fin 3 → K) = 3 := by simp [Module.finrank_pi]
  rw [Projectivization.card_of_finrank K (Fin 3 → K) hdim]
  norm_num [Finset.sum_range_succ] <;> ring

/-- The order in Mathlib's incidence configuration is the size of the field. -/
theorem finiteFieldPlaneOrder (K : Type*) [Field K] [Finite K] :
    Incidence.FieldPlaneOrderTarget K := by
  classical
  let P := Incidence.FieldPlanePoint K
  letI : Fintype P := Fintype.ofFinite P
  let o := Configuration.ProjectivePlane.order P P
  have hpoly : o^2 + o + 1 = (Nat.card K)^2 + Nat.card K + 1 :=
    (Configuration.ProjectivePlane.card_points P P).symm.trans
      ((Nat.card_eq_fintype_card : Nat.card P = Fintype.card P).symm.trans (finiteFieldPlaneCard K))
  change o = Nat.card K
  apply le_antisymm
  · by_contra! h
    have hs := Nat.pow_le_pow_left h.le 2
    omega
  · by_contra! h
    have hs := Nat.pow_le_pow_left h.le 2
    omega

theorem galoisPlaneOrder (a : ℕ) : Incidence.GaloisPlaneOrderTarget a := by
  classical
  intro ha
  exact (finiteFieldPlaneOrder (GaloisField 2 a)).trans (GaloisField.card 2 a ha)

private theorem existsPlaneExponent (n : ℕ) :
    ∃ a : ℕ, 4 * n ≤ (2^a)^2 + 2^a + 1 := by
  refine ⟨4 * n, ?_⟩
  have h : 4 * n < 2^(4*n) := Nat.lt_pow_self (by decide)
  omega

noncomputable def retainedPlaneExponent (n : ℕ) : ℕ := Nat.find (existsPlaneExponent n)

theorem retainedPlaneExponent_spec (n : ℕ) :
    4 * n ≤ (2^(retainedPlaneExponent n))^2 + 2^(retainedPlaneExponent n) + 1 :=
  Nat.find_spec (existsPlaneExponent n)

/-- The actual plane order is the least power of two satisfying the row budget. -/
theorem leastRetainedPlaneOrder (n : ℕ) :
    IsLeast {q : ℕ | (∃ a : ℕ, q = 2^a) ∧ 4 * n ≤ q^2 + q + 1}
      (2^(retainedPlaneExponent n)) := by
  refine ⟨⟨⟨_, rfl⟩, retainedPlaneExponent_spec n⟩, ?_⟩
  rintro q ⟨⟨a, rfl⟩, h⟩
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.find_min' (existsPlaneExponent n) h)

theorem retainedPlaneExponent_pos {n : ℕ} (hn : 0 < n) : 0 < retainedPlaneExponent n := by
  apply Nat.pos_of_ne_zero
  intro hz
  have h := retainedPlaneExponent_spec n
  rw [hz] at h
  norm_num at h
  omega

abbrev RetainedPlanePoint (n : ℕ) :=
  Incidence.FieldPlanePoint (GaloisField 2 (retainedPlaneExponent n))

theorem retainedPlaneCard {n : ℕ} (hn : 0 < n) :
    Nat.card (RetainedPlanePoint n) = (2^(retainedPlaneExponent n))^2 + 2^(retainedPlaneExponent n) + 1 := by
  rw [finiteFieldPlaneCard, GaloisField.card 2 _ (retainedPlaneExponent_pos hn).ne']

/-- Each actual line contains Q+1 points and each point lies on Q+1 lines
in the full plane, before retaining the 4n old lines. -/
theorem retainedPlaneDegrees {n : ℕ} (hn : 0 < n) (p l : RetainedPlanePoint n) :
    Configuration.pointCount (RetainedPlanePoint n) l = 2^(retainedPlaneExponent n) + 1 ∧
    Configuration.lineCount (RetainedPlanePoint n) p = 2^(retainedPlaneExponent n) + 1 := by
  classical
  have ho := galoisPlaneOrder (retainedPlaneExponent n) (retainedPlaneExponent_pos hn).ne'
  exact ⟨(Configuration.ProjectivePlane.pointCount_eq (RetainedPlanePoint n) l).trans (congrArg (· + 1) ho),
    (Configuration.ProjectivePlane.lineCount_eq (RetainedPlanePoint n) p).trans (congrArg (· + 1) ho)⟩

/-- A single choice of 4n retained lines for all subsequent physical data. -/
noncomputable def oldRetainedLines (n : ℕ) (hn : 0 < n) :
    (Fin (2*n) ⊕ Fin (2*n)) ↪ RetainedPlanePoint n := by
  classical
  letI : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  rw [← Nat.card_eq_fintype_card (α := RetainedPlanePoint n), retainedPlaneCard hn,
    Fintype.card_sum, Fintype.card_fin]
  have h := retainedPlaneExponent_spec n
  omega

theorem oldRetainedLines_count (n : ℕ) (hn : 0 < n) :
    Nat.card (range (oldRetainedLines n hn)) = 4*n := by
  rw [Nat.card_range_of_injective (oldRetainedLines n hn).injective, Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_fin]
  omega

/-- The physical election now uses this concrete plane and line choice. Only
the seed on the joint numerical template graph and the numerical data are inputs. -/
theorem electInFiniteOldPlane {Master : Type*} [Fintype Master] {Row Name Axis : Master → Type*}
    [∀ m, Fintype (Row m)] [∀ m, Fintype (Name m)] [∀ m, Fintype (Axis m)]
    {n : ℕ} (hn : 0 < n) (T : ∀ m, Matrix (Name m) (Row m) ℚ)
    (W : Set (OldRealArray n × MasterRealArrays Row Name Axis ×
      (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ)))
    (hW : IsOpen W) (hseed : HasNumericalSeed n T W) (Nmin : Master → ℕ) :
    let line := oldRetainedLines n hn
    HasRestoredNumericalElection n T W Nmin (fun s : RetainedFlag (RetainedPlanePoint n) line => s.val.1)
      (fun actual => (∀ s, actual s ≠ 0) ∧
        ∀ (ij : DistinctOldPair (Fin (2*n) ⊕ Fin (2*n))) (a b : OldHarmonic),
          ((a : ℤ) : ℝ) * actual (retainedPairLeft line ij) +
          ((b : ℤ) : ℝ) * actual (retainedPairRight line ij) ≠ 0) :=
  electOldIncidenceShifts hn (oldRetainedLines n hn) T W hW hseed Nmin

#print axioms finiteFieldPlaneCard
#print axioms finiteFieldPlaneOrder
#print axioms galoisPlaneOrder
#print axioms retainedPlaneExponent_spec
#print axioms leastRetainedPlaneOrder
#print axioms retainedPlaneExponent_pos
#print axioms retainedPlaneCard
#print axioms retainedPlaneDegrees
#print axioms oldRetainedLines_count
#print axioms electInFiniteOldPlane

end CriticalEmbedding.Coefficients.Continuation
