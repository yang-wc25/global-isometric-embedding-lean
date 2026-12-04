/-
# Isolated phase-one mathematical check

This file checks stated elementary consequences of the pinned manuscript.
It is not imported by the public entry point and does not establish the
reference construction or Theorem 1. The shared DAG is not frozen.
-/

import Lean
namespace CriticalEmbedding.Reference.Phase1Check
theorem reference_inventory (n : Nat) (hn : 7 ≤ n) :
    let m := 2*n-1
    let q := (n-2)*(n-1)/2
    let h := n-1
    let N := n*(n+1)/2
    m+q=N ∧ n+q+h=N ∧ 2*n+1≤q ∧ 2≤h := by
  dsimp only
  let k := n-7
  have hk : n=k+7 := by dsimp [k]; omega
  have h5 : n-2=k+5 := by omega
  have h6 : n-1=k+6 := by omega
  have hm : 2*n-1=2*k+13 := by omega
  have hN : n*(n+1)=(k+5)*(k+6)+2*(2*k+13) := by
    rw [hk]
    grind
  have hq : (k+5)*(k+6)=2*(2*(k+7)+1)+k*(k+7) := by grind
  rw [h5, h6, hm, hN]
  omega
#print axioms reference_inventory
end CriticalEmbedding.Reference.Phase1Check
