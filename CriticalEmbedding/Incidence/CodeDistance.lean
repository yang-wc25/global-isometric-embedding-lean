import CriticalEmbedding.Incidence.Interfaces
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Fintype.EquivFin
import Lean.Elab.Tactic.Omega

/-!
# One explicit constant code with the required distance

The same rectangular matrix is used for every aggregate output. All of its
maximal row minors are nonzero, so a nonzero input can have at most `m-1`
zero output coordinates (TeX 586–590, 752–755). This construction is separate
from the subsequent election of the detector vectors on the actual relation
graph and does not claim that election has been proved.
-/

set_option autoImplicit false

open Matrix

namespace CriticalEmbedding.Incidence

/-- Nonzero maximal row minors force the advertised Hamming distance for
every vector, for the same actual rectangular matrix. -/
theorem codeHasDistance_of_minors {k m : ℕ} (C : Matrix (Fin k) (Fin m) ℝ)
    (hC : CodeMinorsNonzero C) : CodeHasDistance C := by
  classical
  intro v hv
  let zeroRows := Finset.univ.filter fun i => C.mulVec v i = 0
  have hz : zeroRows.card < m := by
    by_contra! hm
    obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
      (α := Fin m) (s := zeroRows) (by simpa using hm)
    have hzero : (C.submatrix f id).mulVec v = 0 := by
      funext i
      have hi := (Finset.mem_filter.mp (hf ⟨i, rfl⟩)).2
      simpa only [Matrix.mulVec, Matrix.submatrix, Matrix.of_apply, id_eq, Pi.zero_apply] using hi
    exact hv (Matrix.eq_zero_of_mulVec_eq_zero (hC.2 f) hzero)
  have hcount := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun i : Fin k => C.mulVec v i = 0)
  have hsplit : zeroRows.card + supportCard (C.mulVec v) = k := by
    simpa [zeroRows, supportCard] using hcount
  have hmk := hC.1
  omega

/-- Distinct real evaluation nodes give all maximal minors of one fixed
rectangular Vandermonde matrix. -/
theorem vandermondeCode_minors {k m : ℕ} (hmk : m ≤ k)
    (nodes : Fin k → ℝ) (hinj : Function.Injective nodes) :
    CodeMinorsNonzero (fun (i : Fin k) (j : Fin m) => nodes i ^ j.val) := by
  refine ⟨hmk, ?_⟩
  intro f
  change (Matrix.vandermonde (fun i => nodes (f i))).det ≠ 0
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (hinj.comp f.injective)

/-- The integer nodes `0, ..., k-1` produce one explicit code matrix, with
the same distance bound for every nonzero aggregate. -/
theorem exists_constant_distance_code {k m : ℕ} (hmk : m ≤ k) :
    ∃ C : Matrix (Fin k) (Fin m) ℝ, CodeMinorsNonzero C ∧ CodeHasDistance C := by
  let nodes : Fin k → ℝ := fun i => (i.val : ℝ)
  have hinj : Function.Injective nodes := by
    intro i j h
    apply Fin.ext
    exact Nat.cast_injective h
  let C : Matrix (Fin k) (Fin m) ℝ := fun i j => nodes i ^ j.val
  have hC : CodeMinorsNonzero C := vandermondeCode_minors hmk nodes hinj
  exact ⟨C, hC, codeHasDistance_of_minors C hC⟩

/-- With twelve extra rows, every nonzero output has at least thirteen
nonzero coordinates, including at zero input dimension by vacuity. -/
theorem exists_thirteen_nonzero_code (m : ℕ) :
    ∃ C : Matrix (Fin (m + 12)) (Fin m) ℝ,
      CodeMinorsNonzero C ∧ ∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v) := by
  obtain ⟨C, hminor, hdist⟩ := exists_constant_distance_code (k := m + 12) (m := m) (by omega)
  exact ⟨C, hminor, fun v hv => by simpa using hdist v hv⟩

end CriticalEmbedding.Incidence
