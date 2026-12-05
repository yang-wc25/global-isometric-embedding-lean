import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Localizing a chart family without changing its angular germs

A function given continuously on an open chart can have arbitrary values
outside that chart. Extending its chart values by zero makes every angular
slice measurable while retaining its germ at every point of the chart.
-/

namespace CriticalEmbedding.NewBatch07.Sublevel

open Filter Set
open scoped Topology

/-- The localization agrees on the entire open host and in the neighborhood
filter of every angular mark on that host. Only the angular space carries a
measurable-space hypothesis. -/
theorem exists_localized_measurable_family
    {P E : Type*} [TopologicalSpace P] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {U : Set (P × E)} {f : P × E → ℝ}
    (hU : IsOpen U) (hf : ContinuousOn f U) :
    ∃ g : P × E → ℝ, Set.EqOn g f U ∧ (∀ q, Measurable (fun x => g (q, x))) ∧
      ∀ q x, (q, x) ∈ U → (fun y => g (q, y)) =ᶠ[𝓝 x] (fun y => f (q, y)) := by
  classical
  let g := U.piecewise f (fun _ => 0)
  have heq : Set.EqOn g f U := fun z hz => by simp [g, hz]
  have hopen (q : P) : IsOpen (Prod.mk q ⁻¹' U) :=
    hU.preimage (continuous_const.prodMk continuous_id)
  refine ⟨g, heq, ?_, ?_⟩
  · intro q
    have hs : ContinuousOn (fun x => f (q, x)) (Prod.mk q ⁻¹' U) :=
      hf.comp (continuous_const.prodMk continuous_id).continuousOn (mapsTo_preimage _ _)
    have hform : (fun x => g (q, x)) =
        (Prod.mk q ⁻¹' U).piecewise (fun x => f (q, x)) (fun _ => 0) := by
      funext x
      by_cases hx : (q, x) ∈ U <;> simp [g, hx]
    rw [hform]
    exact hs.measurable_piecewise continuousOn_const (hopen q).measurableSet
  · intro q x hx
    filter_upwards [(hopen q).mem_nhds hx] with y hy
    exact heq hy

end CriticalEmbedding.NewBatch07.Sublevel
