import CriticalEmbedding.Feedback.ActualTerminalDelayed

/-! The same finite source accounting covers a continuously injected
prefix and the constant prefix equal to the original seed. No delay
or vanishing of the first forcing is assumed. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function
open scoped Classical Topology

variable {n N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => CriticalEmbedding.E n

/-- The outgoing support of each already chosen solve determines
the gate on its successor. Only pointwise vanishing off the source
is needed for the original seed and each entered prefix. -/
theorem registered_terminal_injection
    (x : X → X) (source : X → ℝ) (gate : ℕ → X → ℝ)
    (flat : ∀ i, ∀ z ∈ tsupport source, gate i z = 1)
    (next : ∀ i < N, ∀ z ∈ tsupport (gate i), gate (i+1) z = 1)
    (seed : SchwartzMap X V) (balance pref : Fin (N+1) → SchwartzMap X V)
    (start : balance 0 = pref 0)
    (foot : ∀ y, source (x y) = 0 → seed y = 0 ∧ ∀ i, pref i y = 0)
    (outputs : ∀ i : Fin N, tsupport (balance i.succ : X → V) ⊆ x ⁻¹' tsupport (gate i.val)) :
    let input := fun i : Fin N => balance i.castSucc+(pref i.succ-pref i.castSucc)
    let last := registeredDelayedRemainder seed balance pref (Fin.last N)
    (∀ i : Fin N, ∀ y, gate i.val (x y) • input i y = input i y) ∧
    ∀ y, gate N (x y) • last y = last y := by
  intro input last
  have prefixKept (i : ℕ) (y : X) :
      gate i (x y) • seed y = seed y ∧ ∀ j, gate i (x y) • pref j y = pref j y := by
    by_cases inside : x y ∈ tsupport source
    · rw [flat i _ inside]
      exact ⟨one_smul _ _,fun _ => one_smul _ _⟩
    obtain ⟨zero,gone⟩ := foot y (image_eq_zero_of_notMem_tsupport inside)
    rw [zero,smul_zero]
    exact ⟨rfl,fun j => by rw [gone j,smul_zero]⟩
  have residual (i : Fin (N+1)) (y : X) : gate i.val (x y) • balance i y = balance i y := by
    refine Fin.cases ?_ ?_ i
    · rw [start]
      exact (prefixKept 0 y).2 0
    · intro j
      by_cases hit : x y ∈ tsupport (gate j.val)
      · rw [show gate j.succ.val (x y) = 1 from next j.val j.isLt _ hit,one_smul]
      have dead : y ∉ tsupport (balance j.succ : X → V) := fun live => hit (outputs j live)
      rw [image_eq_zero_of_notMem_tsupport dead,smul_zero]
  constructor
  · intro i y
    change gate i.val (x y) • (balance i.castSucc y+(pref i.succ y-pref i.castSucc y)) =
      balance i.castSucc y+(pref i.succ y-pref i.castSucc y)
    have prev : gate i.val (x y) • balance i.castSucc y = balance i.castSucc y :=
      residual i.castSucc y
    rw [smul_add,smul_sub,prev,(prefixKept i.val y).2 i.succ,(prefixKept i.val y).2 i.castSucc]
  · intro y
    exact registered_delayed_remainder_kept seed balance pref (Fin.last N) y (gate N (x y))
      (residual (Fin.last N) y) (prefixKept N y).1 ((prefixKept N y).2 _)

/-- A non-delayed solve starts with the complete source. Its last
payment is the actual last balance without an additional tail. -/
theorem registered_terminal_full_injection
    (seed : SchwartzMap X V) (balance : Fin (N+1) → SchwartzMap X V) :
    let pref := fun _ : Fin (N+1) => seed
    (∀ i : Fin N, balance i.castSucc + (pref i.succ-pref i.castSucc) = balance i.castSucc) ∧
    registeredDelayedRemainder seed balance pref (Fin.last N) = balance (Fin.last N) := by
  intro pref
  constructor
  · intro i
    simp only [pref,sub_self,add_zero]
  · simp only [pref,registeredDelayedRemainder,sub_self,add_zero]

#print axioms registered_terminal_injection
#print axioms registered_terminal_full_injection

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
