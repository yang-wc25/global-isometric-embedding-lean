import Std

namespace CriticalEmbedding.Convergence.Checks

universe u
variable {S : Type u}

inductive Continuing (step : S → S → Prop) (test : S → Prop) (start : S) :
    Nat → S → Prop where
  | zero : Continuing step test start 0 start
  | next {n x y} : Continuing step test start n x → step x y → ¬ test y →
      Continuing step test start (n+1) y

theorem finiteFirstExit (step : S → S → Prop) (test : S → Prop) (start : S)
    (N : Nat)
    (advance : ∀ {n x}, Continuing step test start n x → ∃ y, step x y)
    (forced : ∀ {x y}, Continuing step test start N x → step x y → test y) :
    ∃ n ≤ N, ∃ x y, Continuing step test start n x ∧ step x y ∧ test y := by
  let Hit : Nat → Prop := fun n =>
    ∃ x y, Continuing step test start n x ∧ step x y ∧ test y
  have run : ∀ k : Nat, (∃ n < k, Hit n) ∨ ∃ x, Continuing step test start k x := by
    intro k
    induction k with
    | zero => exact Or.inr ⟨start, .zero⟩
    | succ k ih =>
      rcases ih with ⟨n, hn, hit⟩ | ⟨x, path⟩
      · exact Or.inl ⟨n, Nat.lt_succ_of_lt hn, hit⟩
      · obtain ⟨y, s⟩ := advance path
        by_cases t : test y
        · exact Or.inl ⟨k, Nat.lt_succ_self k, x, y, path, s, t⟩
        · exact Or.inr ⟨y, .next path s t⟩
  rcases run N with ⟨n, hn, hit⟩ | ⟨x, path⟩
  · exact ⟨n, Nat.le_of_lt hn, hit⟩
  · obtain ⟨y, s⟩ := advance path
    exact ⟨N, Nat.le_refl N, x, y, path, s, forced path s⟩

theorem rationalMargins :
    (1/2 - (64/129)*(1 + 1/4096) - 1/2048 : Rat) > 32/10000 ∧
    (10000/2048 : Rat) > 488/100 ∧
    (1 - (64/129)*(1 + 1/4096) - 1/2048 : Rat)*10000 > 5000 ∧
    ((1 + 1/4096)/4096 : Rat) < 1/4000 := by decide +kernel

#print axioms CriticalEmbedding.Convergence.Checks.finiteFirstExit
#print axioms CriticalEmbedding.Convergence.Checks.rationalMargins
end CriticalEmbedding.Convergence.Checks
