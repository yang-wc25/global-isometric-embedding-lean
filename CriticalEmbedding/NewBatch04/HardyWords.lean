module

public import CriticalEmbedding.NewBatch04.HardyModel

/-!
# Normally ordered Hardy coordinate words

The two coordinate lists of a monomial give its antiholomorphic and
holomorphic factors. Permuting either list preserves the bounded operator.
These are the coordinate multiplication and adjoint words in line 1699 of
the pinned manuscript.
-/

@[expose] public section

noncomputable section

namespace CriticalEmbedding.NewBatch04

variable {m : ℕ}

/-- Multiplication by a holomorphic coordinate word on the normalized coefficient space. -/
def holomorphicWord (a : List (Fin m)) : HardySpace m →L[ℂ] HardySpace m :=
  (a.map hardyShift).prod

@[simp] theorem holomorphicWord_nil : holomorphicWord ([] : List (Fin m)) = 1 := rfl

@[simp] theorem holomorphicWord_cons (i : Fin m) (a : List (Fin m)) :
    holomorphicWord (i :: a) = hardyShift i * holomorphicWord a := rfl

@[simp] theorem holomorphicWord_append (a b : List (Fin m)) :
    holomorphicWord (a ++ b) = holomorphicWord a * holomorphicWord b := by
  simp [holomorphicWord]

theorem holomorphicWord_perm {a b : List (Fin m)} (h : a.Perm b) :
    holomorphicWord a = holomorphicWord b := by
  induction h with
  | nil => rfl
  | cons i _ ih => simp only [holomorphicWord_cons, ih]
  | swap i j a =>
    simp only [holomorphicWord_cons, ← mul_assoc]
    exact congrArg (· * holomorphicWord a) (hardyShift_comp_comm j i)
  | trans _ _ ha hb => exact ha.trans hb

theorem holomorphicWord_comm (a b : List (Fin m)) :
    holomorphicWord a * holomorphicWord b = holomorphicWord b * holomorphicWord a := by
  simpa only [holomorphicWord_append] using
    (holomorphicWord_perm (List.perm_append_comm : (a ++ b).Perm (b ++ a)))

/-- The normal order corresponding to the scalar monomial `conj(z^β) z^α`. -/
def normalMonomial (β α : List (Fin m)) : HardySpace m →L[ℂ] HardySpace m :=
  (holomorphicWord β).adjoint * holomorphicWord α

theorem normalMonomial_perm {a b c d : List (Fin m)} (hac : a.Perm c) (hbd : b.Perm d) :
    normalMonomial a b = normalMonomial c d := by
  rw [normalMonomial, normalMonomial, holomorphicWord_perm hac, holomorphicWord_perm hbd]

theorem adjoint_holomorphicWord (a : List (Fin m)) :
    (holomorphicWord a).adjoint = (a.reverse.map (fun i ↦ (hardyShift i).adjoint)).prod := by
  change star (holomorphicWord a) = _
  induction a with
  | nil => simp
  | cons j a ih =>
    simp only [holomorphicWord_cons, star_mul, ih, List.reverse_cons, List.map_append,
      List.map_cons, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    rfl

end CriticalEmbedding.NewBatch04
