import CriticalEmbedding.NewBatch07.Sublevel.AngularWitness
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Directional floors on a connected analytic chart

A single nonzero reading in the chart supplies a nonzero analytic germ at
each mark by the identity principle. At that mark the local floor and the
lower-order zeros refer to the same unit direction.
-/

open Filter Set
open scoped Topology

namespace CriticalEmbedding.NewBatch07.Sublevel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {f : E → ℝ} {x : E}

/-- Nonvanishing somewhere on a preconnected analytic host excludes a zero
germ at every point of that host. -/
theorem analytic_germ_nonzero_on_preconnected (hf : AnalyticOnNhd ℝ f U)
    (hU : IsPreconnected U) (hx : x ∈ U) (hn : ∃ y ∈ U, f y ≠ 0) :
    ¬ ∀ᶠ z in 𝓝 x, f z = 0 := by
  rintro hzero
  obtain ⟨y, hy, hne⟩ := hn
  exact hne (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hx hzero hy)

/-- One nonzero reading on the chart gives each mark a unit direction, its
first nonzero order there, and a positive lower bound for that same
derivative near the mark. -/
theorem exists_unit_direction_first_order_floor_on_preconnected [Nontrivial E]
    (hf : AnalyticOnNhd ℝ f U) (hU : IsPreconnected U)
    (hx : x ∈ U) (hn : ∃ y ∈ U, f y ≠ 0) :
    ∃ (a : ℕ) (e : E) (c : ℝ), ‖e‖ = 1 ∧ 0 < c ∧
      (∀ j < a, iteratedDeriv j (fun t : ℝ => f (x + t • e)) 0 = 0) ∧
      iteratedDeriv a (fun t : ℝ => f (x + t • e)) 0 ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, c ≤ |iteratedDeriv a (fun t : ℝ => f (y + t • e)) 0| :=
  exists_unit_direction_first_order_local_floor (hf x hx)
    (analytic_germ_nonzero_on_preconnected hf hU hx hn)

end CriticalEmbedding.NewBatch07.Sublevel
