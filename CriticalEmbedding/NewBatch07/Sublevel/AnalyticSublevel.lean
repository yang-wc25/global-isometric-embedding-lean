import CriticalEmbedding.NewBatch07.Sublevel.AdaptedBoxes
import CriticalEmbedding.NewBatch07.Sublevel.ConnectedWitness
import CriticalEmbedding.NewBatch07.Sublevel.FiniteMenu

/-!
# Sublevel estimates for a nonzero analytic germ on a compact guard

Positive-order angular witnesses produce actual Haar measure bounds on
neighborhoods of their marks. Order-zero witnesses exclude sufficiently small
values there. A finite neighborhood cover then bounds the sublevel of the
same function on the entire compact guard.
-/

open Filter Set MeasureTheory Measure
open scoped Topology

namespace CriticalEmbedding.NewBatch07.Sublevel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {K U : Set E}

/-- An order-zero neighborhood has a value floor; a positive-order
neighborhood carries a genuine power estimate from an adapted compact
coordinate box. No measure estimate is assumed of the function. -/
private theorem exists_window_of_analytic_germ (μ : Measure E) [IsAddHaarMeasure μ]
    (hf : Measurable f) {p : E} (hp : AnalyticAt ℝ f p)
    (hn : ¬ ∀ᶠ z in 𝓝 p, f z = 0) :
    ∃ (W : Set E) (a : ℕ) (c D : ℝ), W ∈ 𝓝 p ∧ 0 < c ∧ 0 ≤ D ∧
      (a = 0 → ∀ z ∈ W, c ≤ |f z|) ∧
      (0 < a → ∀ t : ℝ, 0 < t →
        μ {z ∈ W | |f z| ≤ t} ≤ ENNReal.ofReal (D * t ^ ((a : ℝ)⁻¹))) := by
  obtain ⟨a, d, c, hd, hc, hfloor⟩ := exists_unit_direction_local_derivative_floor hp hn
  by_cases hzero : a = 0
  · subst a
    have hw : {q : E | c ≤ |f q|} ∈ 𝓝 p := by
      change ∀ᶠ q in 𝓝 p, c ≤ |f q|
      simpa using hfloor
    exact ⟨_, 0, c, 0, hw, hc, le_rfl, fun _ _ hz => hz, fun ha => (Nat.lt_irrefl _ ha).elim⟩
  · have ha := Nat.pos_of_ne_zero hzero
    have hdir : d ≠ 0 := by
      rintro rfl
      simp at hd
    have hsmooth : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ a f q :=
      hp.eventually_analyticAt.mono fun _ hq => hq.contDiffAt
    obtain ⟨W, hw, _, D, hD, hbound⟩ :=
      exists_local_sublevel_estimate_of_directional_floor μ hf hdir ha hc hsmooth hfloor
    exact ⟨W, a, c, D, hw, hc, hD, fun haz => (hzero haz).elim, fun _ => hbound⟩

/-- An analytic function whose germ is nonzero at each point of a compact
guard has a common power bound for the Haar measure of its small sublevels.
Each point may use a different order and a different direction. -/
theorem exists_compact_analytic_sublevel_bound (μ : Measure E) [IsAddHaarMeasure μ]
    (hf : Measurable f) (hK : IsCompact K) (ha : ∀ x ∈ K, AnalyticAt ℝ f x)
    (hn : ∀ x ∈ K, ¬ ∀ᶠ z in 𝓝 x, f z = 0) :
    ∃ (C ε : ℝ) (A : ℕ), 0 ≤ C ∧ 0 < ε ∧ 0 < A ∧
      ∀ t : ℝ, 0 < t → t < ε →
        μ {x ∈ K | |f x| ≤ t} ≤ ENNReal.ofReal (C * t ^ ((A : ℝ)⁻¹)) := by
  classical
  choose W a c D hW hc hD hzero hpositive using
    fun i : K => exists_window_of_analytic_germ μ hf (ha i i.2) (hn i i.2)
  obtain ⟨s, hcover⟩ := hK.elim_nhds_subcover' (fun z hz => W ⟨z, hz⟩)
    (fun z hz => hW ⟨z, hz⟩)
  have hcompact : IsCompact (c '' (s : Set K)) := (s.finite_toSet.image c).isCompact
  obtain ⟨b, hb, hmin⟩ := hcompact.exists_forall_le' (f := id) (a := (0 : ℝ))
    continuousOn_id (by rintro _ ⟨i, _, rfl⟩; exact hc i)
  obtain ⟨C, ε, A, hC, hε, hA, _, hbound⟩ :=
    exists_mixed_menu_sublevel_bound μ s K W a D f hb zero_lt_one hcover
      (fun i hi hai z hz => (hmin (c i) ⟨i, hi, rfl⟩).trans (hzero i hai z hz))
      (fun i _ _ => hD i) (fun i _ hai t ht _ => hpositive i hai t ht)
  exact ⟨C, ε, A, hC, hε, hA, hbound⟩

/-- On a preconnected analytic host one nonzero value supplies every germ
hypothesis needed by the compact sublevel bound. -/
theorem exists_compact_analytic_sublevel_bound_on_preconnected
    (μ : Measure E) [IsAddHaarMeasure μ] (hf : Measurable f) (hK : IsCompact K)
    (hKU : K ⊆ U) (ha : AnalyticOnNhd ℝ f U) (hU : IsPreconnected U)
    (hn : ∃ z ∈ U, f z ≠ 0) :
    ∃ (C ε : ℝ) (A : ℕ), 0 ≤ C ∧ 0 < ε ∧ 0 < A ∧
      ∀ t : ℝ, 0 < t → t < ε →
        μ {x ∈ K | |f x| ≤ t} ≤ ENNReal.ofReal (C * t ^ ((A : ℝ)⁻¹)) :=
  exists_compact_analytic_sublevel_bound μ hf hK
    (fun x hx => ha x (hKU hx))
    (fun _ hx => analytic_germ_nonzero_on_preconnected ha hU (hKU hx) hn)

/-- An open preconnected chart with one nonzero value gives the compact
estimate even if the original function has arbitrary values off the chart. -/
theorem exists_compact_analytic_sublevel_bound_of_open_host
    (μ : Measure E) [IsAddHaarMeasure μ] (hK : IsCompact K)
    (hKU : K ⊆ U) (hU : IsOpen U) (ha : AnalyticOnNhd ℝ f U)
    (hconn : IsPreconnected U) (hn : ∃ z ∈ U, f z ≠ 0) :
    ∃ (C ε : ℝ) (A : ℕ), 0 ≤ C ∧ 0 < ε ∧ 0 < A ∧
      ∀ t : ℝ, 0 < t → t < ε →
        μ {x ∈ K | |f x| ≤ t} ≤ ENNReal.ofReal (C * t ^ ((A : ℝ)⁻¹)) := by
  classical
  let g := U.piecewise f (fun _ => 0)
  have heq : EqOn g f U := fun x hx => by simp [g, hx]
  have hmeas : Measurable g :=
    ha.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet
  have hag : AnalyticOnNhd ℝ g U := by
    intro x hx
    apply (ha x hx).congr
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (heq hy).symm
  obtain ⟨z, hz, hne⟩ := hn
  obtain ⟨C, ε, A, hC, hε, hA, hbound⟩ :=
    exists_compact_analytic_sublevel_bound_on_preconnected μ hmeas hK hKU hag hconn
      ⟨z, hz, by rwa [heq hz]⟩
  refine ⟨C, ε, A, hC, hε, hA, ?_⟩
  intro t ht hsmall
  apply (measure_mono ?_).trans (hbound t ht hsmall)
  intro x hx
  exact ⟨hx.1, by simpa only [heq (hKU hx.1)] using hx.2⟩

end CriticalEmbedding.NewBatch07.Sublevel
