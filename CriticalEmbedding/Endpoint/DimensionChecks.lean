import Lean.Elab.Tactic.Omega

/-!
# Arithmetic checks for the proposed endpoint interface

TeX line 3720 collects the numerical requirements for the global construction.
The bound 30000 here applies only to the charges at lines 1615 and 1948.
The Schur charge lemmas expose the loss budget needed at lines 1592–1603.
-/

namespace CriticalEmbedding.Endpoint

/-- The four-point count at corank 96, with all subtracted costs moved to the
other side in the natural numbers. The right-hand fee in the paper is
`4 * (h - 3*r - 2*p - 2*r^2 + 1)` in integer arithmetic, where
`h = n - 1` and `p = n / 20`. -/
theorem fourPointCharge {n : Nat} (hn : 30000 ≤ n) :
    n + 1 + n / 20 + 4 * (3 * 96 + 2 * (n / 20) + 2 * 96 ^ 2) <
      4 * n := by
  omega

/-- In the simultaneous cubic choice each of the `n / (17 * 96)` groups
costs 3916 against the marked-space dimension `2 * n + n / 20`. -/
theorem simultaneousCubicCharge {n : Nat} (hn : 30000 ≤ n) :
    2 * n + n / 20 < 3916 * (n / (17 * 96)) := by
  omega

/-- In the restricted Schur count of lines 1592–1603 there are 64 points.
The joint budget is a hypothesis on the losses for every admissible mark. -/
theorem restrictedSchurCharge_of_budget {n l J S d : Nat} (hn : 200 ≤ n)
    (hl : n / 20 ≤ l + 1) (hbudget : 50 * (J + 128 * S + d) ≤ n) :
    n + n / 20 + 1 + 64 * (J + 128 * S + d) < 64 * l := by
  generalize J + 128 * S + d = loss at hbudget ⊢
  have hp : 20 * (n / 20) ≤ n := by omega
  have hlower : 9 ≤ l := by omega
  have hnUpper : n ≤ 20 * l + 39 := by omega
  have hLoss : 2 * loss ≤ l := by omega
  omega

/-- In the unrestricted two-point count, the same budget controls the
smaller loss `J + 4 * S + d` on the entire n-dimensional test space. -/
theorem fullSchurCharge_of_budget {n J S d : Nat} (hn : 200 ≤ n)
    (hbudget : 50 * (J + 128 * S + d) ≤ n) :
    n + n / 20 + 1 + 2 * (J + 4 * S + d) < 2 * n := by
  have hsmall : J + 4 * S + d ≤ J + 128 * S + d := by omega
  generalize J + 128 * S + d = loss at hsmall hbudget
  generalize J + 4 * S + d = small at hsmall ⊢
  omega

/-- Integer upper bound for the projective test dimension at corank 96,
on the dyadic interval `2^k ≤ n < 2^(k+1)`. The two logarithm terms in
lines 1622–1626 are bounded using `log₂(3n) < k+3` and `log₂(97) < 7`. -/
def pencilDimensionBound (k : Nat) : Nat :=
  8 * 96 ^ 3 * (k + 3) + 56 * 96 ^ 2 + 20

private theorem affineStep (a b k : Nat) :
    a * (k + 1 + 3) + b ≤ (a * (k + 3) + b) * 2 := by
  have h : k + 1 + 3 ≤ (k + 3) * 2 := by omega
  have hmul := Nat.mul_le_mul_left a h
  rw [← Nat.mul_assoc] at hmul
  rw [Nat.add_mul]
  exact Nat.add_le_add hmul (by omega)

private theorem pencilDimensionBound_dyadic (k : Nat) :
    100 * (pencilDimensionBound (40 + k) + 2) ≤ 2 ^ (40 + k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 100 * (pencilDimensionBound ((40 + k) + 1) + 2) ≤ 2 ^ ((40 + k) + 1)
    rw [Nat.pow_succ]
    have hstep : pencilDimensionBound ((40 + k) + 1) + 2 ≤
        (pencilDimensionBound (40 + k) + 2) * 2 := by
      simpa only [pencilDimensionBound, Nat.add_assoc] using
        affineStep (8 * 96 ^ 3) (56 * 96 ^ 2 + 20 + 2) (40 + k)
    calc
      _ ≤ 100 * ((pencilDimensionBound (40 + k) + 2) * 2) := Nat.mul_le_mul_left 100 hstep
      _ = (100 * (pencilDimensionBound (40 + k) + 2)) * 2 := (Nat.mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul_right 2 ih

/-- Dyadic upper bound for the arithmetic part of the projective test. -/
theorem dyadicPencilBudget {k : Nat} (hk : 40 ≤ k) :
    9 * (8 * 96 ^ 3 * (k + 3) + 56 * 96 ^ 2 + 20 + 2) ≤ 2 ^ k := by
  have h := pencilDimensionBound_dyadic (k - 40)
  have hk' : 40 + (k - 40) = k := by omega
  rw [hk'] at h
  change 9 * (pencilDimensionBound k + 2) ≤ 2 ^ k
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 9 ≤ 100)) h

/-- Every dimension above the fixed dyadic threshold contains the integer
upper bound and two more coordinates in its `n / 9` test subspace.
Instantiating this with the real-ceiling formula requires proving the
comparison of that formula with the integer upper bound. -/
theorem pencilDimensionBound_fits {n : Nat} (hn : 2 ^ 40 ≤ n) :
    pencilDimensionBound n.log2 + 2 ≤ n / 9 := by
  have hn0 : n ≠ 0 := by omega
  have hk : 40 ≤ n.log2 := (Nat.le_log2 hn0).mpr hn
  have hbound : 9 * (pencilDimensionBound n.log2 + 2) ≤ 2 ^ n.log2 := dyadicPencilBudget hk
  have hpow := Nat.log2_self_le hn0
  omega

/-- The dyadic pencil bound occupies at most one hundredth of the dimension
on the same tail. This pays its share of the Schur loss budget. -/
theorem pencilDimensionBound_small {n : Nat} (hn : 2 ^ 40 ≤ n) :
    100 * pencilDimensionBound n.log2 ≤ n := by
  have hn0 : n ≠ 0 := by omega
  have hk : 40 ≤ n.log2 := (Nat.le_log2 hn0).mpr hn
  have hk' : 40 + (n.log2 - 40) = n.log2 := by omega
  have hbound := pencilDimensionBound_dyadic (n.log2 - 40)
  rw [hk'] at hbound
  exact Nat.le_trans (Nat.mul_le_mul_left 100 (Nat.le_add_right _ 2))
    (Nat.le_trans hbound (Nat.log2_self_le hn0))

/-- Combine two dimension-only bounds to meet the common loss budget.
The caller must supply the actual estimates on the two quantities. -/
theorem jointSchurBudget {n A d : Nat} (hA : 100 * A ≤ n) (hd : 100 * d ≤ n) :
    50 * (A + d) ≤ n := by
  omega

/-- A dimension-only predicate holds for all dimensions above some bound. -/
def OnTail (P : Nat → Prop) : Prop :=
  ∃ N : Nat, ∀ n : Nat, N ≤ n → P n

/-- A fixed finite list of numerical requirements has a common threshold. -/
theorem onTail_forall_mem (checks : List (Nat → Prop))
    (h : ∀ P ∈ checks, OnTail P) : OnTail (fun n => ∀ P ∈ checks, P n) := by
  induction checks with
  | nil =>
    exact ⟨0, by simp⟩
  | cons P rest ih =>
    obtain ⟨N, hN⟩ := h P (by simp)
    obtain ⟨M, hM⟩ := ih (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))
    refine ⟨max N M, ?_⟩
    intro n hn Q hQ
    cases List.mem_cons.mp hQ with
    | inl heq => exact heq ▸ hN n (Nat.le_trans (Nat.le_max_left _ _) hn)
    | inr hrest => exact hM n (Nat.le_trans (Nat.le_max_right _ _) hn) Q hrest

end CriticalEmbedding.Endpoint
