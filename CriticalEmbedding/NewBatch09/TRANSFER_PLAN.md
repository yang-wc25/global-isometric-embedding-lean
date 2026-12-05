# Finite material charts to the existing residual endpoint

This graph and the interfaces below are fixed before implementation. The only
new source paths are under `CriticalEmbedding/NewBatch09/Transfer/`.
Read-only intake: main `af9b4fe67dd755247e8c2466f095686384d8de0a`, all 215
Issue #1 comments through 7442387946. The original ten windows and all other
new-batch paths remain unchanged. This is a continuation of B09, with the same
three direct agents and no descendants or automatic tasks.

## Why this is a separate edge

The original Convergence owner retains ActualLowGradeStep, the actual Q04
correction, smoothing discrepancy, and all finite-history/high-grade tables.
The original Endpoint owner has already proved
`fixedChartResidualBounds_of_outgoing_estimates`, including normalization by
the next amplitude and the shift from operation j to state j+1. We call that
theorem directly. We do not re-prove either result.

The missing adapter allows the estimate at each operation and point to be
reported in a different member of one fixed finite material-chart family. It
transports the same actual tensor into the single observer chart at that point,
then pays the block-dependent coefficient from the already imposed block-entry
threshold. The finite chart family is fixed before the operation index. An
arbitrary changing or infinite family would require additional transition
control; it is not accepted here.

Source manuscript: pinned commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
TeX 3520–3587 (actual full-tensor transfer), 3646–3659 (entry thresholds and
finite blocks), 3662–3675 (fixed physical observation and actual residual).

## Frozen leaves and owners

| Leaf | Source and owner | Exact result |
|---|---|---|
| B09.TR1 | `Transfer/FiniteMaterialCharts.lean`, reuse/bridge | Define the finite sum of squared norms of the true transition derivatives into all material charts. Prove its nonnegativity and a full-tensor and unit-basis coefficient bound for the same actual tensor at a point belonging to the chosen material chart. |
| B09.TR2 | `Transfer/BlockResidualBounds.lean`, proof | Derive a per-operation paid coefficient from the power recurrence and the same block's entry budget, using the original `stageIndex entry j`. |
| B09.TR3 | Same file, proof | Apply TR1 and TR2 to the actual tensor `μ⁻² originalResidual g (F (j+1))`, then call the existing outgoing-estimate endpoint to produce `FixedChartResidualBounds g F μ h`. |
| B09.TR4 | `Transfer/Checks.lean` and `TRANSFER_AUDIT.md`, independent audit | Complete signatures and axiom queries; two-slot Jacobian regression, empty finite family, block-boundary indexing, and explicit scope of the remaining upstream estimate. |

The coordinator keeps publication, source synchronization, the shared finite
build queue, and independent receipts. These new leaves are separate from the
already frozen 20-source Gram/finite-atlas package.

## TR1 interfaces

Use `{n : ℕ}`, a charted smooth M over `E n`, and an arbitrary finite index
type ι. No compactness or nonemptiness premise is added. For a fixed family e,
let d be `chartAt (E n) x` and define

```text
materialChartTensorPrice e x =
  ∑ i, ‖fderiv ℝ ((e i) ∘ d.symm) (d x)‖².
```

For each maximal material chart e_i and x in its true source, the interfaces
`chartTensorField_le_material` and `chartBilinCoefficient_le_material` bound
the actual full observer tensor norm, respectively its two unit-basis slots,
by `‖chartTensorField (e i) R (e i x)‖ * materialChartTensorPrice e x`.
The tensor R is unchanged. Direct reuse is mandatory:

* `Smoothing.chartTensorField_eq_maximalCoordinates`;
* `Smoothing.maximalTensorCoordinates_transition`;
* `Smoothing.norm_bilinearComp_same_le`;
* the true chart source/target inverse identities and the finite nonnegative sum.

No transition formula or uniformly bounded derivative is taken as an input.
The price may depend on the observation point x, which is allowed by the
existing endpoint. Both tangent slots contribute a Jacobian norm.

## TR2 and TR3 interfaces

Let q=65/32 and δ=1/64. The scalar data are the actual positive power history h
with 0<h(0)<1 and h(j+1)=h(j)^q, strict increasing entries with entry(0)=0,
and finite block coefficients K(r)≥0. The entrance budget is

```text
∀ r, K(r) * h(entry r)^δ ≤ 1.
```

TR2 derives `K(stageIndex entry j) * h(j)^δ ≤ 1`. It does not assume a global
bound on K and does not replace the current operation's block by that of j+1.
Threshold existence or the actual finite-exit process remains with the original
owners; this leaf consumes their stated entrance budget.

TR3 additionally takes one fixed finite family of maximal material charts and
the actual outgoing full-tensor estimate

```text
∀ x, ∀ᶠ j in atTop, ∃ i,
  x ∈ (e i).source ∧
  ‖chartTensorField (e i)
       (fun p => (μ²)⁻¹ • originalResidual g (F (j+1)) p) (e i x)‖
    ≤ K(stageIndex entry j) * h(j)^(q+δ).
```

It produces `Endpoint.FixedChartResidualBounds g F μ h`. For the original
endpoint's witness use fixed d=`chartAt (E n) x`, coefficient
`A_j=K(stageIndex entry j)*materialChartTensorPrice e x`, and final constant
`C_x=materialChartTensorPrice e x`. This does not need an initial-state residual
bound because that endpoint only requires an eventual bound and already proves
the successor shift.

The outgoing estimate is a genuine upstream obligation, potentially supplied
by the original full-tensor transfer theorem and ActualLowGradeStep. It is not
claimed as constructed by this adapter. In particular the same actual V must
satisfy all comparison and velocity estimates, and the full history cross term
from TeX 3527–3540 must be retained. This package cannot by itself prove Q04,
global metric equality, preserved embedding, or Theorem 1.

## TR5: direct input from an already normalized material table

This additional edge is registered after the complete TR1–4 contract and
before its own implementation. It does not alter the frozen TR1–4 source batch.
Original Issue comment 7425015835 reports an ActualLowGradeStep normalized
residual table, but the exact unpublished Lean source must not be invented.
The explicit published tensor interfaces already determine the following
useful, strictly weaker input route.

`Transfer/NormalizedMaterialBounds.lean` (proof agent) will expose
`fixedChartResidualBounds_of_finite_material_normalized_bounds`. For the same
independent g, F, μ, h and fixed finite maximal material family e, assume

```text
∀ x, ∃ C : ℝ, ∀ᶠ j in atTop, ∃ i,
  x ∈ (e i).source ∧
  ‖chartTensorField (e i) (physicalDividedResidual g F μ h j) (e i x)‖ ≤ C.
```

The conclusion is the original `Endpoint.FixedChartResidualBounds g F μ h`.
The proof uses TR1 with fixed observer chartAt x and constant
`C * materialChartTensorPrice e x`. No power recurrence, block entrance price,
positivity of μ or h, or positivity of C is required by this pure coordinate
adapter. The actual physical endpoint separately supplies 0<μ and positive
amplitudes. A degenerate zero normalization alone is never an isometry result.

This route is needed because a normalized outgoing bound at most one does
not, by itself, imply the pre-division stronger power h^(q+1/64) with a
preassigned block constant. TR3 consumes that genuine stronger estimate when
it is supplied by L03; TR5 consumes the actual normalized table directly.
The independently authored `Transfer/NormalizedChecks.lean` checks the exact
signature and kernel axioms. It does not modify the queued TR1–4 check source.
