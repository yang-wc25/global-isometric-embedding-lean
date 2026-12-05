import CriticalEmbedding.NewBatch07.Sublevel.DirectionCoordinates

/-!
# Compact directional boxes within prescribed neighborhoods

The maximum product norm splits a closed ball in coordinates into a compact
transverse ball and a closed real interval. Its pullback contains a
neighborhood of the same mark and stays inside the prescribed neighborhood.
-/

namespace CriticalEmbedding.NewBatch07.Sublevel

open Filter Metric MeasureTheory Measure Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Find a genuinely inscribed product box around the mark in the prescribed
coordinates. Membership in the neighborhood filter places the mark in the
interior of the pulled-back box. -/
theorem exists_compact_box_in_nhds
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (e : E ≃L[ℝ] (Y × ℝ)) {p : E} {U : Set E} (hU : U ∈ 𝓝 p) :
    ∃ (B : Set Y) (lo hi : ℝ), IsCompact B ∧ e ⁻¹' (B ×ˢ Icc lo hi) ∈ 𝓝 p ∧
      e ⁻¹' (B ×ˢ Icc lo hi) ⊆ U := by
  have hcoord : e.symm ⁻¹' U ∈ 𝓝 (e p) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hcoord
  have hbox : closedBall (e p).1 r ×ˢ Icc ((e p).2 - r) ((e p).2 + r) =
      closedBall (e p) r := by rw [← Real.closedBall_eq_Icc, closedBall_prod_same]
  refine ⟨closedBall (e p).1 r, (e p).2 - r, (e p).2 + r, isCompact_closedBall _ _, ?_, ?_⟩
  · rw [hbox]
    exact e.continuous.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ hr)
  · rw [hbox]
    intro x hx
    have hx' : e.symm (e x) ∈ U := hsub hx
    simpa only [e.symm_apply_apply] using hx'

/-- A local floor on a fixed nonzero direction gives a compact neighborhood
of the mark, with one power bound there for every positive threshold. -/
theorem exists_local_sublevel_estimate_of_directional_floor
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [IsAddHaarMeasure μ]
    {f : E → ℝ} (hf : Measurable f) {d : E} (hd : d ≠ 0) {a : ℕ} (ha : 0 < a)
    {c : ℝ} (hc : 0 < c) {p : E}
    (hsmooth : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ a f x)
    (hfloor : ∀ᶠ x in 𝓝 p, c ≤ |iteratedDeriv a (fun s : ℝ => f (x + s • d)) 0|) :
    ∃ S : Set E, S ∈ 𝓝 p ∧ IsCompact S ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      μ {x ∈ S | |f x| ≤ t} ≤ ENNReal.ofReal (C * t ^ ((a : ℝ)⁻¹)) := by
  obtain ⟨Y, e, he, _⟩ := exists_direction_coordinates hd
  obtain ⟨B, lo, hi, hB, hnear, hinside⟩ :=
    exists_compact_box_in_nhds e (hsmooth.and hfloor)
  refine ⟨e ⁻¹' (B ×ˢ Icc lo hi), hnear, e.toHomeomorph.isCompact_preimage.mpr
    (hB.prod isCompact_Icc), ?_⟩
  exact exists_sublevel_constant_of_directional_floor μ (addHaar : Measure Y) e he
    hB.measurableSet hB.measure_lt_top.ne hf ha hc (fun x hx => (hinside hx).1)
    (fun x hx => (hinside hx).2)

end CriticalEmbedding.NewBatch07.Sublevel
