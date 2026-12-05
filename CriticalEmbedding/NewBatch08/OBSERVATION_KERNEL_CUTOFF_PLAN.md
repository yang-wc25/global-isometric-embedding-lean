# Outer cutoff on an observation kernel

This is a proposed separate source, `ObservationKernelCutoff.lean`. The
parent will check the current claims before registration. The pointwise
operation in TeX 3022–3024 is multiplication by a scalar cutoff on the
observation side of the integral. The theorem below concerns a supplied
kernel field at fixed center and parameters. The fixed manuscript commit
is `60a95780c6dbbfca98a43b67b6837965cf17ff1d`.

## Proposed interface

In `CriticalEmbedding.NewBatch08`, let `E` and `V` be real normed spaces.
The estimate also applies to Banach targets. Completeness is unnecessary
for this local derivative estimate. Use the existing `packetWeight`.

```lean
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem observationKernel_cutoff_defect_jet_le {O : Set E} (hO : IsOpen O)
    {x : E} (hx : x ∈ O) {d ell R A B : ℝ} (hd : 0 < d) (hdell : d ≤ ell)
    (hR : 0 < R) (hA₀ : 0 ≤ A) (hB₀ : 0 ≤ B)
    (p : E) (χ : E → ℝ) (H : E → V) (K N J : ℕ)
    (hχ : ContDiffOn ℝ J χ O) (hH : ContDiffOn ℝ J H O)
    (hone : Set.EqOn χ (fun _ => 1) (O ∩ Metric.ball p R))
    (hA : x ∉ Metric.ball p R → ∀ i ≤ J,
      ell^i * ‖iteratedFDeriv ℝ i (fun y => χ y - 1) x‖ ≤ A)
    (hB : x ∉ Metric.ball p R → ∀ i ≤ J,
      packetWeight d x p ^ (K+N) *
        (d^i * ‖iteratedFDeriv ℝ i H x‖) ≤ B)
    (j : ℕ) (hj : j ≤ J) :
    packetWeight d x p ^ K *
      (d^j * ‖iteratedFDeriv ℝ j (fun y => (χ y - 1) • H y) x‖) ≤
      (d/R)^N * (2^J * A * B)
```

The assumptions on the two derivative tables are confined to the exterior of
the open plateau ball; its boundary is included there. On the plateau these
implications are vacuous, and the nonnegative prices keep the right side
nonnegative. `sub_smul` and `one_smul` identify the actual field in the
conclusion with the difference between `χ(y) • H(y)` and `H(y)`.
The statement includes grade zero. There is no preliminary derivative of a
position and no extra grade in either input table.

## Dependency graph and proof

| Node | Reused input | Result |
| --- | --- | --- |
| Interior | Openness of `O ∩ Metric.ball p R`, cutoff plateau, `Filter.EventuallyEq.iteratedFDeriv`, `iteratedFDeriv_fun_zero` | The defect has zero jet at every grade including zero. |
| Exterior scalar | `d ≤ ell`, `pow_le_pow_left₀`, slow table for the actual scalar `χ-1` | Its `JetBudget J ⟨d,hd⟩ O {x}` is at most A. |
| Exterior kernel | `packetWeight_pos`, kernel's actual `K+N` weighted table, division by the positive weight | Its `JetBudget J ⟨d,hd⟩ O {x}` is at most `B / W^(K+N)` where `W = packetWeight d x p`. |
| Product | `CriticalEmbedding.Installation.NativeAccelerationJets.JetBudget.smul` | The actual defect jet costs `2^J * A * (B/W^(K+N))` at scale d. This reuses the proved full bilinear Leibniz bound. |
| Radius | `Metric.mem_ball`, `dist_eq_norm`, `pow_add`, positive d and R | Outside the ball, `R/d ≤ W`; retaining `W^K` pays the factor `(d/R)^N`. |

For a compact center set contained in an open plateau, use
`IsCompact.exists_thickening_subset_open` and `Metric.mem_thickening_iff`
as in `OBSERVATION_TAIL_PLAN.md`. A single R then precedes every choice of
center. No new compactness or cutoff-construction result is needed.

## Duplication check

| Existing interface | What it supplies or assumes |
| --- | --- |
| `Installation.NativeAccelerationJets.JetBudget.smul` and `JetBudget.bilinear` | The generic same-scale scalar/vector product and its exact constant `2^J`. The proposed consumer uses it directly. Its inputs have one scale and a spatially constant price on the selected set. |
| `Installation.DonorJets.weighted_product_at` | The same-scale scalar/scalar specialization, with `2^j` at grade j. |
| W1 `packetWeight_reserve` and `packetWeight_graph_reserve` | Two-center and finite-edge transfers. A fixed spatial radius and a zero plateau germ must be supplied separately. |
| W6b `observationMultiplier_position_jet_le` | A true multiplier on a specific width-scaled Schwartz position. Both the extra position factor d and the reference-profile seminorm come from that position. |
| W6c `observationCutoff_velocity_tail_le` | Bounds the velocity of the difference of two such positions, using one additional grade. The present consumer operates on H directly, including at grade zero. |
| `Convergence.Smoothing.ChartBounds`, `round3Outer_fixedKernel_original_local_parameter_total_pair_smoothing_tail`, `round4SpatialOuter_original_weighted_tail` | Atlas smoothing or convolution estimates for an integrated kernel, chart cutoff and coordinate input. |
| `SchwartzMap.bilinLeftCLM`, `SchwartzMap.smulLeftCLM` | Multiplication on global Schwartz spaces with a temperate multiplier, using their global topology. |
| `increment_physical_refinement_observer_jets`, `repair_zero_extended_cutoff_observer_jets`, `exists_actual_cutoff_wave_budgets` | Upstream derivative bounds for actual scalar cutoff profiles or their observer-chart transfers. |

The checked interfaces contain the generic product estimate. The proposed
single theorem combines it with the plateau and the radius using two actual
input tables at distinct scales. It introduces no new multiplier framework.

Uniform parameter and center bounds, the identity of H with the complete
physical Hermitian kernel, any tensor transport, integration, and subsequent
Taylor or quadrature estimates remain separate mathematical inputs or
consumers. The W6 auxiliary position and covector-reconstruction formulas
have different operators and do not identify H.
