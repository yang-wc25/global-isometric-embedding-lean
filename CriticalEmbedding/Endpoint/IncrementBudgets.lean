import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Abel

/-!
# Height budgets along the actual operations

The initial height is the height of the installed map. Its construction has
already paid the installation cost. The finite sums below charge only the
subsequent physical displacements, once each (TeX 3636–3646, 3688–3715).

The first statements apply to an arbitrary sequence of heights. The last one
uses a fixed linear coordinate projection of an actual map recurrence.
-/

open scoped BigOperators

namespace CriticalEmbedding.Endpoint

/-- A finite operation sequence pays the sum of its actual displacement costs. -/
theorem norm_sub_initial_le_sum_increments {V : Type*} [SeminormedAddCommGroup V]
    (z : ℕ → V) (cost : ℕ → ℝ)
    (hstep : ∀ j, ‖z (j + 1) - z j‖ ≤ cost j) (N : ℕ) :
    ‖z N - z 0‖ ≤ ∑ j ∈ Finset.range N, cost j := by
  induction N with
  | zero => simp
  | succ N ih =>
    have heq : z (N + 1) - z 0 = (z N - z 0) + (z (N + 1) - z N) := by abel
    calc
      ‖z (N + 1) - z 0‖ = ‖(z N - z 0) + (z (N + 1) - z N)‖ := congrArg norm heq
      _ ≤ ‖z N - z 0‖ + ‖z (N + 1) - z N‖ := norm_add_le _ _
      _ ≤ (∑ j ∈ Finset.range N, cost j) + cost N := add_le_add ih (hstep N)
      _ = ∑ j ∈ Finset.range (N + 1), cost j := (Finset.sum_range_succ _ N).symm

/-- Component chord errors and position errors of the same finite history are
bounded by the corresponding two prefix budgets. The relation can be actual
membership in a connected component; no enumeration of components is needed. -/
theorem finiteHeightBudgets {X V : Type*} [SeminormedAddCommGroup V]
    (H : ℕ → X → V) (same : X → X → Prop) (d : X → X → ℝ)
    (chordCost valueCost : ℕ → ℝ) {L η : ℝ}
    (hd : ∀ x y, same x y → 0 ≤ d x y)
    (hchordStep : ∀ j x y, same x y →
      ‖(H (j + 1) x - H j x) - (H (j + 1) y - H j y)‖ ≤ chordCost j * d x y)
    (hvalueStep : ∀ j x, ‖H (j + 1) x - H j x‖ ≤ valueCost j)
    (hchordBudget : ∀ N, ∑ j ∈ Finset.range N, chordCost j ≤ L)
    (hvalueBudget : ∀ N, ∑ j ∈ Finset.range N, valueCost j ≤ η) :
    (∀ N x y, same x y →
      ‖(H N x - H 0 x) - (H N y - H 0 y)‖ ≤ L * d x y) ∧
    (∀ N x, ‖H N x - H 0 x‖ ≤ η) := by
  constructor
  · intro N x y hxy
    have hstep (j : ℕ) :
        ‖(H (j + 1) x - H (j + 1) y) - (H j x - H j y)‖ ≤ chordCost j * d x y := by
      have heq : (H (j + 1) x - H (j + 1) y) - (H j x - H j y) =
          (H (j + 1) x - H j x) - (H (j + 1) y - H j y) := by abel
      rw [heq]
      exact hchordStep j x y hxy
    have heq : (H N x - H 0 x) - (H N y - H 0 y) =
        (H N x - H N y) - (H 0 x - H 0 y) := by abel
    rw [heq]
    calc
      ‖(H N x - H N y) - (H 0 x - H 0 y)‖ ≤
          ∑ j ∈ Finset.range N, chordCost j * d x y :=
        norm_sub_initial_le_sum_increments (fun j ↦ H j x - H j y)
          (fun j ↦ chordCost j * d x y) hstep N
      _ = (∑ j ∈ Finset.range N, chordCost j) * d x y := (Finset.sum_mul _ _ _).symm
      _ ≤ L * d x y := mul_le_mul_of_nonneg_right (hchordBudget N) (hd x y hxy)
  · intro N x
    exact (norm_sub_initial_le_sum_increments (fun j ↦ H j x) valueCost
      (fun j ↦ hvalueStep j x) N).trans (hvalueBudget N)

/-- A nonnegative summable charge gives every finite prefix the same budget. -/
theorem prefixBudget_of_summable (cost : ℕ → ℝ) (hnonneg : ∀ j, 0 ≤ cost j)
    (hsum : Summable cost) {budget : ℝ} (hbudget : (∑' j, cost j) ≤ budget) :
    ∀ N, ∑ j ∈ Finset.range N, cost j ≤ budget := by
  intro N
  exact (Summable.sum_le_tsum (Finset.range N) (fun j _ ↦ hnonneg j) hsum).trans hbudget

/-- A fixed linear height projection turns the actual physical map recurrence
into exactly the height increments charged by `finiteHeightBudgets`. The
reference height is `project ∘ F 0`; a different reference would have an initial cost. -/
theorem physicalHeightBudgets {X V W : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (F U : ℕ → X → V) (hstep : ∀ j x, F (j + 1) x = F j x + U j x)
    (project : V →ₗ[ℝ] W) (same : X → X → Prop) (d : X → X → ℝ)
    (chordCost valueCost : ℕ → ℝ) {L η : ℝ}
    (hd : ∀ x y, same x y → 0 ≤ d x y)
    (hchordStep : ∀ j x y, same x y →
      ‖project (U j x) - project (U j y)‖ ≤ chordCost j * d x y)
    (hvalueStep : ∀ j x, ‖project (U j x)‖ ≤ valueCost j)
    (hchordBudget : ∀ N, ∑ j ∈ Finset.range N, chordCost j ≤ L)
    (hvalueBudget : ∀ N, ∑ j ∈ Finset.range N, valueCost j ≤ η) :
    (∀ N x y, same x y →
      ‖(project (F N x) - project (F 0 x)) - (project (F N y) - project (F 0 y))‖ ≤ L * d x y) ∧
    (∀ N x, ‖project (F N x) - project (F 0 x)‖ ≤ η) := by
  apply finiteHeightBudgets (fun j x ↦ project (F j x)) same d chordCost valueCost hd
  · intro j x y hxy
    simpa only [hstep, map_add, add_sub_cancel_left] using hchordStep j x y hxy
  · intro j x
    simpa only [hstep, map_add, add_sub_cancel_left] using hvalueStep j x
  · exact hchordBudget
  · exact hvalueBudget

#print axioms norm_sub_initial_le_sum_increments
#print axioms finiteHeightBudgets
#print axioms prefixBudget_of_summable
#print axioms physicalHeightBudgets

end CriticalEmbedding.Endpoint
