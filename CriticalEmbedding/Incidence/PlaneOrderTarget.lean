import Mathlib.Combinatorics.Configuration
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Projective plane order for the incidence inventory

Phase-one proposition signatures for line 352 of the pinned manuscript.
The first specializes the abstract plane to the plane over a finite field.
The second specializes that construction to the field selected by the
power-of-two inventory. Neither proposition is asserted as a theorem.
-/

open scoped LinearAlgebra.Projectivization

namespace CriticalEmbedding.Incidence

/-- The point carrier. Lines are represented by projective normal vectors in
the same carrier. The two roles are tagged separately in the retained graph. -/
abbrev FieldPlanePoint (K : Type*) [Field K] := ℙ K (Fin 3 → K)

/-- Compare the abstract incidence order with the cardinality of its field. -/
def FieldPlaneOrderTarget (K : Type*) [Field K] [Finite K] : Prop := by
  classical
  exact Configuration.ProjectivePlane.order (FieldPlanePoint K) (FieldPlanePoint K) =
    Nat.card K

/-- Identify the abstract order with the numerical Q at a positive exponent. -/
def GaloisPlaneOrderTarget (a : ℕ) : Prop := by
  classical
  let J := FieldPlanePoint (GaloisField 2 a)
  exact a ≠ 0 → Configuration.ProjectivePlane.order J J = 2 ^ a

end CriticalEmbedding.Incidence
