# W6c. Tail of the outer observation cutoff

## Claim and source

The proposed source is `CriticalEmbedding/NewBatch08/ObservationCutoffTail.lean`.
Issue comment 7442387946 registers this path. The W6b module
`CriticalEmbedding.NewBatch08.ObservationMultiplierJets` must pass strict
checking before W6c implementation begins.
The auxiliary position estimate concerns observation-dependent scalars. At
TeX 3022–3024 the manuscript places an outer cutoff in an integral kernel.
An identification of the kernel operation with a scalar-multiplied position
would require a further upstream formula. The manuscript reference is
`papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`,
commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`.

| Step | Existing input | Output |
| --- | --- | --- |
| Literal position | W4 `centeredPosition`, W6b `observationPosition` | Pointwise scalar distributivity identifies the exact difference of positions. |
| Plateau | The cutoff equals one on the open intersection of the observation buffer and the metric ball. | The defect position is locally zero. All its velocity jets vanish there. |
| Exterior | W6b `observationMultiplier_velocity_jet_le` with decay grade `K+N`; the distance from the center is at least `R`. | The radius pays `(d/R)^N` and preserves the observation weight of degree `K`. |
| W6c | Both regions and the nonnegative exterior budget | One pointwise bound, valid for every velocity grade `j ≤ k`. |

## Frozen declarations

The declarations belong to `CriticalEmbedding.NewBatch08`. The variables
`E` and `V` are real normed spaces. The profile is an actual real-domain
Schwartz map into `V`.

```lean
theorem observationPosition_sub_one (d : ℝ) (p : E) (a : E → ℝ) (f : 𝓢(E,V)) :
    observationPosition d p (fun y => a y - 1) f =
      observationPosition d p a f - observationPosition d p (fun _ => 1) f

theorem observationCutoff_velocity_tail_le {O : Set E} (hO : IsOpen O)
    {x : E} (hx : x ∈ O) {d ell R A : ℝ} (hd : 0 < d) (hdell : d ≤ ell)
    (hR : 0 < R) (hA₀ : 0 ≤ A) (p : E) (a : E → ℝ) (f : 𝓢(E,V))
    (K N k : ℕ) (ha : ContDiffOn ℝ (k+1 : ℕ) a O)
    (hone : Set.EqOn a (fun _ => 1) (O ∩ Metric.ball p R))
    (hA : x ∉ Metric.ball p R → ∀ i ≤ k+1,
      ell^i * ‖iteratedFDeriv ℝ i (fun y => a y - 1) x‖ ≤ A)
    (j : ℕ) (hj : j ≤ k) :
    packetWeight d x p ^ K *
      (d^j * ‖iteratedFDeriv ℝ j (fderiv ℝ
        (observationPosition d p a f - observationPosition d p (fun _ => 1) f)) x‖) ≤
      (d/R)^N * (2^(k+1) * A * schwartzPacketPrice (K+N) (k+1) f)
```

The nonnegativity assumption on `A` is needed on the plateau because the
exterior scalar price there has an empty antecedent. At the sphere
`dist x p = R` the exterior estimate applies. Every displayed derivative is
at the observation variable and uses the same supplied position.

## Proof and reuse

1. Apply function extensionality, `sub_smul` and `one_smul` to the actual
   scaled position. This gives the first equality on all of `E`.
2. For `x ∈ Metric.ball p R`, openness of `O ∩ Metric.ball p R` gives a
   neighborhood of `x` on which the difference position equals the constant
   zero function. Use `Filter.EventuallyEq.iteratedFDeriv ℝ (j+1)`,
   `iteratedFDeriv_succ_const` and `norm_iteratedFDeriv_fderiv`. The W4
   seminorm price is nonnegative, as follows from its definition or its
   grade-zero bound. The right side is therefore nonnegative.
3. Outside the ball, `Metric.mem_ball` and `dist_eq_norm` give
   `R ≤ ‖x-p‖`. Write `W = packetWeight d x p`. Its definition gives
   `R/d ≤ W`. Multiply the W6b estimate of the difference with decay
   `K+N` by `(d/R)^N`, use `pow_le_pow_left₀` and `pow_add`, and cancel
   the reciprocal powers with `div_mul_div_cancel₀ hR.ne'` and
   `div_self hd.ne'`. At `N=0` these are ordinary zeroth powers.
   The radius and the width need no relative ordering.

A compact family of allowed centers supplies the same radius before selecting
any site. Let `C ⊆ U`, let `C` be compact, let `U` be open, and let the cutoff
equal one on `U`. In Mathlib's
`Mathlib.Topology.MetricSpace.Thickening`, obtain
`⟨R, hR, hRU⟩ := hC.exists_thickening_subset_open hU hCU`. The conclusion is
`0 < R` and `Metric.thickening R C ⊆ U`. For each later `p ∈ C` and
`y ∈ Metric.ball p R`, the witness
`⟨p, hp, Metric.mem_ball.mp hy⟩` in `Metric.mem_thickening_iff.mpr` puts
`y` in that thickening. Thus `hRU` and the plateau on `U` give the W6c
plateau on `O ∩ Metric.ball p R` for all centers with that single radius.

The following existing declarations were checked against the new output.

| Existing declaration or file | Scope |
| --- | --- |
| W1 `packetWeight_reserve` and `packetWeight_graph_reserve` | Transfer decay between two packet centers or a finite set of their edges. W6c uses the one-center definition and a fixed plateau radius. |
| `Initialization/Colored/ActualCutoffBudgets.lean`, `exists_actual_cutoff_wave_budgets` | Gives scalar cutoff derivative tables on a prepared atlas. These can supply an upstream scalar budget. |
| `Repair/IncrementCutoffObserverJets.lean`, `increment_physical_refinement_observer_jets` | Prices derivatives of a scalar cutoff expressed as parent times coordinate refinement. |
| `Repair/EndpointCutoffObserverJets.lean`, `repair_zero_extended_cutoff_observer_jets` | Bounds derivatives of a scalar zero extension in another observer chart. |
| `Smoothing/Round4SpatialOuterWeightedTail.lean`, `round4SpatialOuter_original_weighted_tail`, and `Round4SpatialOuterOriginalTail.lean` | Estimate the tails of finite-moment atlas smoothing with integration and scale interpolation. |
| `GlobalEmbedding/Offline/WeightedTailAlgebra.lean`, `weighted_low_high_tail`, and `ProbeTailEstimates.lean` | Bound finite-grade smoothing interpolation and coordinate probe tails. |
| Current `Installation`, `Correction/Phase1/NativeQuarticTail.lean`, W5 `FiniteCorrectionTailJets.lean` | Installation supplies the product estimates already consumed in W6b. The quartic and scalar tails concern polynomial degree in the correction coefficients. |

The new result prices a scalar outer observation cutoff on an already supplied
position. Its conclusion differentiates the position difference itself on the
open observation buffer. Covector cutoff before applying a normal reconstruction,
observer-dependent matrix reconstruction, the primary carrier, and integration
of the Gaussian are separate manuscript operations.
