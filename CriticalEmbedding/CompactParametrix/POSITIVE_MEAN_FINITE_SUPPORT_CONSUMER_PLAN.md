# Three consumers of the finite positive-node theorem

This plan precedes the reader source. The producer has one public theorem, `CriticalEmbedding.CompactParametrix.exists_finset_positive_inner_of_integral_eq_zero`. The reader queries its type and axiom closure once each and adds three anonymous examples. Write `coin := ProbabilityTheory.uniformOn (Set.univ : Set Bool)`, `signReading ω := if ω then (1 : ℝ) else -1`, and use `ZeroTarget := ↥(⊥ : Submodule ℝ ℝ)`. These abbreviations and the full-support proof are private to the reader.

1. **Both actual Boolean nodes.** Prove the following proposition on the same finite witness. `∃ s : Finset Bool, false ∈ s ∧ true ∈ s ∧ ∀ ξ : ℝ, ξ ≠ 0 → ∃ ω ∈ s, 0 < inner ℝ ξ (signReading ω)`. Compute each singleton mass from `uniformOn_univ` and the two-element cardinality. Monotonicity gives positive mass to every nonempty open set. Finite integrability and the singleton sum formula give the actual mean of the signs as zero. The range contains one and hence spans the real line. Apply the producer to this law and function. Read the returned strict inequalities at negative one and positive one to force both memberships.
2. **A zero-dimensional actual target.** For the same coin prove `∃ s : Finset Bool, s.Nonempty ∧ ∀ ξ : ZeroTarget, ξ ≠ 0 → ∃ ω ∈ s, 0 < inner ℝ ξ (0 : ZeroTarget)`. The constant zero map is continuous, integrable and centered. Its range spans the subsingleton target. Take the nonempty witness directly from the producer; directional inequalities are vacuous in this target.
3. **A stability tolerance on the returned nodes.** Under exactly the public data and hypotheses on `Ω,E,μ,b`, prove

   ~~~lean
   ∃ s : Finset Ω, s.Nonempty ∧ ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧
     ∀ w : ↥s → E, (∀ i, ‖w i - b i.val‖ ≤ ε) →
       (∀ ξ : E, ‖ξ‖ = 1 → ∃ i, r ≤ inner ℝ ξ (w i)) ∧
       Metric.closedBall (0 : E) r ⊆ convexHull ℝ (Set.range w)
   ~~~

   Install `s.Nonempty.coe_sort` for the finite subtype. Reindex each producer witness by its membership proof and apply the existing `GlobalEmbedding.Paper.finite_positive_span_stable` to `fun i : ↥s => b i.val`. The same perturbation returns both conclusions.

The reader imports the producer, the pinned legacy `GlobalEmbedding.Paper.FinitePositiveSpanStability`, Mathlib's Boolean measurable-space instances, `Probability.UniformOn`, `Integral.Bochner.SumMeasure` and `Tactic.NormNum`. The existing cubature and Mathlib objects are available in the dependency cache. Use ordinary Lean source syntax for the legacy dependency. No additional named mathematical result is exported. Registration for the producer is Issue 1 comment `7447937652`. Compilation and native reads are separate verification steps.
