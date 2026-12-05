import Mathlib.Data.Finset.Prod
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! The actual same-stage square prefixes are cofinal among all finite sets
of ordered operation pairs. Thus unconditional estimates apply to the real
iteration order, independently of an auxiliary enumeration of the pairs. -/

open Filter
open scoped BigOperators Topology

namespace CriticalEmbedding.NewBatch09

/-- Every finite family of ordered stages is eventually inside the square
formed by the same finite physical prefix in both slots. -/
theorem squarePrefixes_tendsto :
    Tendsto (fun N : ℕ => Finset.range N ×ˢ Finset.range N) atTop atTop := by
  classical
  apply tendsto_atTop.mpr
  intro s
  filter_upwards [eventually_ge_atTop (s.sup (fun p => max p.1 p.2) + 1)] with N hN
  intro p hp
  have hsup := Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hp
  apply Finset.mem_product.mpr
  constructor
  · apply Finset.mem_range.mpr
    have h := le_max_left p.1 p.2
    omega
  · apply Finset.mem_range.mpr
    have h := le_max_right p.1 p.2
    omega

/-- Product-index summability gives convergence along the actual square prefix. -/
theorem hasSum_squarePrefixes {V : Type*} [AddCommMonoid V] [TopologicalSpace V]
    {f : ℕ × ℕ → V} {a : V} (h : HasSum f a) :
    Tendsto (fun N : ℕ => ∑ p ∈ Finset.range N ×ˢ Finset.range N, f p) atTop (𝓝 a) :=
  h.comp squarePrefixes_tendsto

/-- Uniform estimates on finite ordered sums retain the same domain and limit
when restricted to the physical iteration's square prefixes. -/
theorem uniform_squarePrefixes {A V : Type*} [UniformSpace V]
    (f : Finset (ℕ × ℕ) → A → V) (g : A → V) (O : Set A)
    (h : TendstoUniformlyOn f g atTop O) :
    TendstoUniformlyOn (fun N : ℕ => f (Finset.range N ×ˢ Finset.range N)) g atTop O := by
  intro entour hentour
  exact squarePrefixes_tendsto.eventually (h entour hentour)

end CriticalEmbedding.NewBatch09
