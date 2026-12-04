import Lean.Elab.Tactic.Omega

/-!
# A fixed pulse outside the named donor inventory

The finite-name step in fixed TeX 434–452 reserves the same pulse before
the numerical and scalar elections. The strong donor normalization in
2124–2130 cannot be assigned to the pulse, on which A_C acts as the identity
in 2210–2212. These lemmas allocate names only; they do not assert the
geometric inventory estimate or add a target coordinate.
-/

set_option autoImplicit false

namespace CriticalEmbedding.Incidence

/-- Allocate B names among q slots while skipping one already fixed pulse. -/
def skipPulseName {B q : Nat} (h : B < q) (pulse : Fin q) (i : Fin B) : Fin q :=
  ⟨if i.val < pulse.val then i.val else i.val + 1, by
    have hi := i.isLt
    split <;> omega⟩

theorem skipPulseName_injective {B q : Nat} (h : B < q) (pulse : Fin q) :
    Function.Injective (skipPulseName h pulse) := by
  intro i j hij
  apply Fin.ext
  have heq := congrArg Fin.val hij
  by_cases hi : i.val < pulse.val
  · by_cases hj : j.val < pulse.val
    · simpa only [skipPulseName, hi, hj, ite_true] using heq
    · simp only [skipPulseName, hi, hj, ite_true, ite_false] at heq
      omega
  · by_cases hj : j.val < pulse.val
    · simp only [skipPulseName, hi, hj, ite_true, ite_false] at heq
      omega
    · simp only [skipPulseName, hi, hj, ite_false] at heq
      omega

theorem skipPulseName_ne_pulse {B q : Nat} (h : B < q) (pulse : Fin q)
    (i : Fin B) : skipPulseName h pulse i ≠ pulse := by
  intro heq
  have hval := congrArg Fin.val heq
  by_cases hi : i.val < pulse.val
  · simp only [skipPulseName, hi, ite_true] at hval
    omega
  · simp only [skipPulseName, hi, ite_false] at hval
    omega

theorem exists_donor_allocation_avoiding_pulse {B q : Nat}
    (h : B < q) (pulse : Fin q) :
    ∃ f : Fin B → Fin q, Function.Injective f ∧ ∀ i, f i ≠ pulse :=
  ⟨skipPulseName h pulse, skipPulseName_injective h pulse,
    skipPulseName_ne_pulse h pulse⟩

/-- The positive inventory margin really implies an unused slot in Nat.
The full inventory bound is a separate upstream obligation. -/
theorem donorCount_lt_of_quadratic_margin {n B q : Nat}
    (hn : 0 < n) (hmargin : 3 * n * n ≤ 16 * (q - B)) : B < q := by
  have hp : 0 < 3 * n * n := Nat.mul_pos (Nat.mul_pos (by decide) hn) hn
  omega

theorem exists_donor_allocation_of_quadratic_margin {n B q : Nat}
    (hn : 0 < n) (hmargin : 3 * n * n ≤ 16 * (q - B)) (pulse : Fin q) :
    ∃ f : Fin B → Fin q, Function.Injective f ∧ ∀ i, f i ≠ pulse :=
  exists_donor_allocation_avoiding_pulse (donorCount_lt_of_quadratic_margin hn hmargin) pulse

end CriticalEmbedding.Incidence
