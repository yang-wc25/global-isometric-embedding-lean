import CriticalEmbedding.NewBatch07.Sublevel.LocalizedFamily
import CriticalEmbedding.NewBatch07.Sublevel.ParametricBoxes
import CriticalEmbedding.NewBatch07.Sublevel.ParametricCover
import CriticalEmbedding.NewBatch07.Sublevel.AngularWitness

/-!
# Uniform sublevel estimates with topological parameters

At a marked parameter and angle a nonzero analytic angular germ gives a
unit direction. Joint continuity of that angular reading keeps it
away from zero on a product neighborhood. The box and its measure constant
therefore work for every guarded parameter in this neighborhood. No
differentiation in the parameter space is required.
-/

open Filter Set MeasureTheory Measure
open scoped Topology ContDiff

namespace CriticalEmbedding.NewBatch07.Sublevel

variable {P E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {f : P × E → ℝ} {U : Set (P × E)} {P₀ : Set P} {K : Set E}

/-- The angular derivative reading at a marked pair supplies a single
neighborhood and constant for all nearby parameter slices used in the
estimate. The parameters carry only their given topology. -/
private theorem exists_product_window_of_analytic_slice
    (μ : Measure E) [IsAddHaarMeasure μ]
    (hU : IsOpen U) (hslice : ∀ w ∈ U, ContDiffAt ℝ ∞ (fun y => f (w.1, y)) w.2)
    (hjets : ∀ (a : ℕ) (e : E), ContinuousOn (fun w : P × E =>
      iteratedDeriv a (fun t : ℝ => f (w.1, w.2 + t • e)) 0) U)
    (hmeas : ∀ q ∈ P₀, Measurable (fun y => f (q, y)))
    {p : P} {x : E} (hx : (p, x) ∈ U)
    (ha : AnalyticAt ℝ (fun y => f (p, y)) x)
    (hn : ¬ ∀ᶠ y in 𝓝 x, f (p, y) = 0) :
    ∃ (V : Set P) (S : Set E) (a : ℕ) (c D : ℝ),
      V ∈ 𝓝 p ∧ S ∈ 𝓝 x ∧ 0 < c ∧ 0 ≤ D ∧
      (a = 0 → ∀ q ∈ V, ∀ y ∈ S, c ≤ |f (q, y)|) ∧
      (0 < a → ∀ q ∈ V, q ∈ P₀ → ∀ t : ℝ, 0 < t →
        μ {y ∈ S | |f (q, y)| ≤ t} ≤ ENNReal.ofReal (D * t ^ ((a : ℝ)⁻¹))) := by
  obtain ⟨a, e, he, hne⟩ := exists_unit_direction_iteratedDeriv_ne_zero ha hn
  let g (w : P × E) := iteratedDeriv a (fun t : ℝ => f (w.1, w.2 + t • e)) 0
  have hg : ContinuousOn g U := hjets a e
  have hpos : 0 < |g (p, x)| := abs_pos.mpr hne
  obtain ⟨c, hc, hcx⟩ := exists_between hpos
  have hfloor : ∀ᶠ w in 𝓝 (p, x), c ≤ |g w| :=
    ((hg.continuousAt (hU.mem_nhds hx)).abs.eventually (lt_mem_nhds hcx)).mono
      (fun _ hw => hw.le)
  by_cases hzero : a = 0
  · have hval : {w : P × E | c ≤ |f w|} ∈ 𝓝 (p, x) := by
      change ∀ᶠ w in 𝓝 (p, x), c ≤ |f w|
      simpa [g, hzero] using hfloor
    obtain ⟨V, hV, S, hS, hrect⟩ := mem_nhds_prod_iff.mp hval
    refine ⟨V, S, 0, c, 0, hV, hS, hc, le_rfl, ?_, fun h => (Nat.lt_irrefl _ h).elim⟩
    exact fun _ _ hq _ hy => hrect ⟨hq, hy⟩
  · have hdir : e ≠ 0 := by rintro rfl; simp at he
    have hsmooth : ∀ᶠ w : P × E in 𝓝 (p, x), ContDiffAt ℝ a (fun y => f (w.1, y)) w.2 := by
      filter_upwards [hU.mem_nhds hx] with w hw
      exact (hslice w hw).of_le (by simp)
    obtain ⟨V, S, D, hV, hS, _, hD, hbound⟩ :=
      exists_parametric_local_sublevel_estimate_on μ P₀ hmeas
        hdir (Nat.pos_of_ne_zero hzero) hc hsmooth hfloor
    exact ⟨V, S, a, c, D, hV, hS, hc, hD, fun h => (hzero h).elim, fun _ => hbound⟩

/-- Uniform sublevel decay on a compact parameter set and compact angular
guard. The same constant, threshold and exponent work for every guarded
parameter. Analyticity is used only for the angular slices at tested marks. -/
theorem exists_uniform_sublevel_of_continuous_angular_jets (μ : Measure E) [IsAddHaarMeasure μ]
    (hP : IsCompact P₀) (hK : IsCompact K) (hU : IsOpen U) (hcover : P₀ ×ˢ K ⊆ U)
    (hslice : ∀ w ∈ U, ContDiffAt ℝ ∞ (fun y => f (w.1, y)) w.2)
    (hjets : ∀ (a : ℕ) (e : E), ContinuousOn (fun w : P × E =>
      iteratedDeriv a (fun t : ℝ => f (w.1, w.2 + t • e)) 0) U)
    (hmeas : ∀ p ∈ P₀, Measurable (fun y => f (p, y)))
    (ha : ∀ p ∈ P₀, ∀ x ∈ K, AnalyticAt ℝ (fun y => f (p, y)) x)
    (hn : ∀ p ∈ P₀, ∀ x ∈ K, ¬ ∀ᶠ y in 𝓝 x, f (p, y) = 0) :
    ∃ (C ε : ℝ) (A : ℕ), 0 < C ∧ 0 < ε ∧ 0 < A ∧
      ∀ p ∈ P₀, ∀ t : ℝ, 0 < t → t < ε →
        μ {x ∈ K | |f (p, x)| ≤ t} ≤ ENNReal.ofReal (C * t ^ ((A : ℝ)⁻¹)) := by
  apply exists_uniform_sublevel_of_local_witnesses μ P₀ K hP hK (fun p y => f (p, y))
  intro p hp x hx
  exact exists_product_window_of_analytic_slice μ hU hslice hjets hmeas (hcover ⟨hp, hx⟩)
    (ha p hp x hx) (hn p hp x hx)

/-- Open-chart version: the zero-order angular reading already gives joint
continuity of the values. A measurable extension of each angular slice
therefore exists which preserves all its germs on the host. -/
theorem exists_uniform_sublevel_of_continuous_angular_jets_on_open_host
    (μ : Measure E) [IsAddHaarMeasure μ]
    (hP : IsCompact P₀) (hK : IsCompact K) (hU : IsOpen U) (hcover : P₀ ×ˢ K ⊆ U)
    (hslice : ∀ w ∈ U, ContDiffAt ℝ ∞ (fun y => f (w.1, y)) w.2)
    (hjets : ∀ (a : ℕ) (e : E), ContinuousOn (fun w : P × E =>
      iteratedDeriv a (fun t : ℝ => f (w.1, w.2 + t • e)) 0) U)
    (ha : ∀ p ∈ P₀, ∀ x ∈ K, AnalyticAt ℝ (fun y => f (p, y)) x)
    (hn : ∀ p ∈ P₀, ∀ x ∈ K, ¬ ∀ᶠ y in 𝓝 x, f (p, y) = 0) :
    ∃ (C ε : ℝ) (A : ℕ), 0 < C ∧ 0 < ε ∧ 0 < A ∧
      ∀ p ∈ P₀, ∀ t : ℝ, 0 < t → t < ε →
        μ {x ∈ K | |f (p, x)| ≤ t} ≤ ENNReal.ofReal (C * t ^ ((A : ℝ)⁻¹)) := by
  have hval : ContinuousOn f U := by simpa using hjets 0 (0 : E)
  obtain ⟨g, heq, hmeas, hnear⟩ := exists_localized_measurable_family hU hval
  have hgjet (a : ℕ) (e : E) : ContinuousOn (fun w : P × E =>
      iteratedDeriv a (fun t : ℝ => g (w.1, w.2 + t • e)) 0) U := by
    apply (hjets a e).congr
    intro w hw
    have hc : ContinuousAt (fun t : ℝ => w.2 + t • e) 0 := by fun_prop
    have ht : Tendsto (fun t : ℝ => w.2 + t • e) (𝓝 0) (𝓝 w.2) := by simpa using hc.tendsto
    exact Filter.EventuallyEq.iteratedDeriv_eq a ((hnear w.1 w.2 hw).comp_tendsto ht)
  obtain ⟨C, ε, A, hC, hε, hA, hbound⟩ := exists_uniform_sublevel_of_continuous_angular_jets μ
    hP hK hU hcover (fun w hw => (hslice w hw).congr_of_eventuallyEq (hnear w.1 w.2 hw))
    hgjet (fun p _ => hmeas p)
    (fun p hp x hx => (ha p hp x hx).congr (hnear p x (hcover ⟨hp, hx⟩)).symm)
    (fun p hp x hx hzero => hn p hp x hx ((hnear p x (hcover ⟨hp, hx⟩)).symm.trans hzero))
  refine ⟨C, ε, A, hC, hε, hA, ?_⟩
  intro p hp t ht hsmall
  apply (measure_mono ?_).trans (hbound p hp t ht hsmall)
  intro x hx
  have hpx : (p, x) ∈ U := hcover (show (p, x) ∈ P₀ ×ˢ K from ⟨hp, hx.1⟩)
  have hread : g (p, x) = f (p, x) := heq hpx
  exact ⟨hx.1, hread.symm ▸ hx.2⟩

end CriticalEmbedding.NewBatch07.Sublevel
