# Window 9: actual manifold smoothing and original-metric transfer

This third continuation packet extends the actual proofs published in
`11a446c42aa3e3f0478be46a86e91dfe835e2d30`. Its 58 files were individually
read back; all twelve proof sources and the independent 83-declaration
audit were recompiled after publication. Those thirteen strict commands
and the separate default `lake build` exited zero. The full readback,
validation JSON and original postpublication logs accompany this packet.

The current packet was checked after synchronizing the actual main through
`84fb1f0627186052588e09b84fd6b19a1d57de97` (46 Foundations changes) and
`90140c44b701db4cfb968d1a412a27da9fa55cab` (120 Reference changes), then
`a622548cff0adda5733df925d97b6291a23ecfad` (221 Stress changes), then
`b600df275dbe66f9e226c9624fccff4a675da652` (259 Coefficients changes). Every
fetched file was checked against its expected Git blob before restoration.
Only `CriticalEmbedding/Convergence/` is written by this packet. The public
entry, Lake configuration and unfrozen common DAG are unchanged.

The paper remains exactly
`global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
`papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`.
The primary reading range is 3292–3718, with the earlier geometric
dependencies retained. The unconditional Theorem 1 is still unproved.

## What is now proved

| Sources | Fixed TeX | Actual result |
| --- | --- | --- |
| `Smoothing/MaximalChartTensorSmoothing.lean`, `MaximalChartTensorSymmetry.lean` | 3302–3331, 3440–3455 | The tensor convolution is constructed on arbitrary supplied maximal-atlas charts. Both covariant slots use the genuine forward/inverse manifold differentials. The same finite sum of actual integrals is a smooth double-Hom section and is symmetric. Integrability is proved for the actual samples. Choosing the partition, outer cutoffs and common plateau radius precedes all later kernels and inputs. The construction agrees with the previously proved `chartAt` operator. |
| `Smoothing/MaximalChartTensorBounds.lean` | 3440–3455 | The actual arbitrary-chart tensor operator has the low C3 bound using only kernel L1 at most two, without positive kernel derivatives or a width loss. The full higher-jet estimate uses the actual observing transition and both tensor slots, with local overlap, partition and transition prices. |
| `Smoothing/ChartDisplacementGain.lean` | 3444–3455, 3620–3625 | Every local derivative through `base+k` transfers at most `k` derivatives to the same kernel. The actual global partitioned W therefore has its `3+k` jet priced by `b^(-k)` times its source C3 price. The kernel budget uses only orders through k. |
| `Smoothing/ChartTensorApproximation.lean`, `MaximalChartTensorApproximation.lean` | 3541–3556 | The original D is subtracted through the same partition on a whole germ before any derivative is taken. Each surviving local error is transported through both true Jacobian slots. The canonical kernel gives the full tensor moment error and the original linear-carrier scalar readings, including the direct top-order endpoint `i=M`. The latter source handles arbitrary input and observing charts. |
| `Smoothing/DisplacementMoments.lean`, `UniformMomentCosts.lean` | 3546–3557 | The actual `W-S_b W` estimate is evaluated at `b=u*h^epsilon`. The exact source M+3 price retains `u^2*(v/u)^i*h^(epsilon*(M+2-i))`, including i=0. One positive finite-order constant bounds both moment prices before the derivative order and the later widths are chosen. |
| `Smoothing/AtlasTaylorWindows.lean` | 3330–3331, 3548–3556 | The finite atlas choice yields actual open Taylor windows whose closures are compact and lie in their chart targets. All active doubled-width balls and every sampled Taylor segment lie in the same plateau. A positive h threshold, selected from the fixed radius and epsilon, gives positive `b<=1` and `2*b<=rho` for all later `0<u<=1`. |
| `Smoothing/RealGramSmooth.lean`, `TensorSectionCoordinates.lean`, `TensorFieldPairings.lean` | 3520–3569, 3609–3614 | The Correction linear tensor carrier is converted continuously in the original tangent-fiber topology and pulled back by the actual inverse-chart derivative. This is exactly the existing double-Hom coordinate field. The Gram, cross Gram and comparison residual are smooth as full model tensors. Original-residual regularity follows from the independently prescribed g and the same actual map, without a separately assumed regularity premise. |
| `FullTensorTransfer.lean` | 3541–3569 | For the same g, F, Fbar, Werr and V, the full outgoing tensor jet has the `h^(65/32+1/64)` contraction for every i<=M. The proof derives incoming, comparison and outgoing regularity, passes through all fixed-slot estimates and recovers the actual full bilinear operator norm without a dimension factor. |
| `SmoothedCorrectionPair.lean`, `Smoothing/CoupledMoments.lean` | 3440–3455, 3541–3557 | One literal pair uses the same width, canonical kernel, atlas, partition and cutoffs for Wbar and Dbar. The original residual identity produces global smoothness of D. The pair has genuine smoothness, symmetry and actual sample integrability. Both moment inequalities are then proved simultaneously for this pair, with one common price chosen before the later widths, maps, metric and observing order. Both a supplied-cutoff theorem and a finite-cover existence theorem are provided. |
| `MetricHistory.lean` | 3591–3614 | The actual original-g tensor equals the attained reference tensor minus the complete reference/displacement cross and self Gram terms. Compactness of the true attained start and the finite velocity history give one price before every later finite continuation. A finite family of observing charts shares one price, including an empty family. The empty continuation uses its actual incoming width; nonempty continuations use the last installed width. No future infinite sum justifies the current operation. |
| `PairGainBudgets.lean`, `HighGradeTransfer.lean` | 3616–3634 | Actual low source tables and the same pair's high gains give finite constants for `b^j D^j Dbar` and `b^j D^(j+1) Wbar`. The full original-metric high-order transfer for M<k<=m splits every Leibniz summand at M, retains the unnormalized incoming H table, and proves the outgoing `h^(65/32+1/64)` bound. The factor h multiplying the smoothed tensor is explicit; its use of h<=1 is explicit. |
| `Smoothing/NativeChartTransitions.lean`, `NativeGridOverlap.lean` | 2481–2500, 3324–3331 | Actual centered/rescaled charts belong to the maximal atlas. Their positive-order transition jets have the precise scale factor, with two independent centers. Finite physical compact blocks give common derivative prices before later scales and centers. A separate actual grid-cover construction gives a finite subordinate smooth partition and local overlap at most `Nphys*2^n`; its cutoff radius is for the selected scale, so it is not claimed to be the complete uniform I03 producer. |

All of these are Lean proofs, not definitions of desired bounds. Definitions
and local canonical operator-norm instances are counted separately in the
manifest. No source assumes a global tangent frame, connectedness,
orientability, or nonemptiness. No normal-frame choice is inserted into the
global manifold statement.

## Same-map and quantifier checks

`continuousTensorSection` uses finite-dimensional continuity in each
already existing tangent-fiber topology. It does not select a new norm on
those fibers. `chartTensorField` then uses the actual inverse-chart
differential in both slots, so its model operator norm has the geometric
meaning required by the tensor tables. The fixed-slot equivalence is
proved explicitly before it is used to recover this full norm.

The constant in the low C3 smoothing theorem uses only the kernel's L1
bound and the finite low-order atlas prices. It is independent of the later
moment grade. In contrast, the finite high-order and moment constants are
allowed to depend on that chosen grade. Their finite kernel budgets and
local overlap counts remain visible in their definitions.

The incoming D in `SmoothedCorrectionPair` is not an unrelated smooth
tensor. Its true identity with `(mu^2)^(-1)*(g-Gamma(F))/h` supplies its
smoothness. The actual `smoothedCorrectionPair` is then shared by the
moment, high-gain and transfer consumers. The outgoing map in the transfer
is the actual `F+mu*V`; its metric is the original independent g.

`MetricHistory` selects its finite price from the attained smooth reference
and starting position before quantifying over all finite prolongations.
It keeps the true unnormalized divided residual H before division by the
next h-power. Its empty-prefix case is separate because no last current
block width exists before the first operation. The finite chart-family
price is allowed to depend on that fixed family; this is not substituted
for the low-order price uniform across subsequent scale refinements.

The low- and high-grade transfer consumers still require the complete
comparison and velocity estimates for one actual finite correction V.
They do not manufacture V, and they are not an unconditional existence
theorem for a legal geometric operation.

## Exact remaining production obligations

At this packet's boundary, the missing Q04 producer is an actual finite
correction of the same smoothed comparison position, in the original
critical-dimensional target, satisfying both its comparison-residual table
and its velocity table through the required finite grade. It must also
belong to the installed admissible geometric record. A separately elected
map for each estimate would not discharge this node. The current full
tensor and pair theorems make those two remaining inputs explicit.

The uniform physical atlas producer I03 is still not certified by the
twenty-source packet. During continued work, a more complete reuse route
was found in the pinned `Initialization.Geometry.PreparedCharts`,
`NormalizedCutoffJets` and `RescaledTransitionJets` sources. Their actual
general-manifold preparation and all-scale cutoffs precede the refinement
parameter. The next owned adapters convert the same normalized cutoffs'
squares into the exact `SmoothPartitionOfUnity` used here and connect its
common P, local overlap O, transition J and fixed plateau buffers. Those
adapters are separate ongoing source files and are not included among the
twenty certified modules in this packet.

The global dependencies have not been discarded. The newly synchronized
Reference commit now contains the actual
`CriticalEmbedding.Reference.heightExists_of_compact`; the earlier
packet's height-existence gap is therefore superseded. The horizontal
`Draft.horizontalStart` and full `Draft.approximationContract` producers
remain open in the current Reference construction. Installation retains
the actual same-family coefficient election and H5/record obligations at
TeX1971–1993, as well as the remaining complete moving-record estimates.
At our incoming boundary, the single installed reference after all finite
orders and thresholds in TeX3333–3351 and 3457–3470 is still not produced.

Endpoint's same-series consumers and our previously published actual
physical-residual bridge remain the intended continuation. The endpoint
must consume the exact state/entry history of the finite exits, the same
physical increments, and the original-g residual. Its separate series
theorem is not used to justify a currently unconstructed finite step.

No one of these open producers is replaced by a new axiom, a hidden
hypothesis of a claimed main theorem, a local theorem, a parallelizable
special case, a target dimension with an extra coordinate, or a threshold
chosen after M and g.

## Actual evidence and reproduction

The twenty proof sources contain **95 public theorem declarations**, 20
public definitions/abbreviations and 12 explicitly named local instances.
`Checks/ContinuationThirdAxioms.lean` jointly imports every source and
explicitly queries all 127 names. Its strict compile exited zero; every
queried closure is a subset of
`{propext, Classical.choice, Quot.sound}`. It also prints complete key
signatures for the low transfer, finite-history price and high transfer.
The original joint log has SHA256
`77b6f4d953c70d46d1c719a4c5ff958d8971bd06453072842af1946baf174d37`.

This joint check caught a genuine import conflict missed by isolated
checks: anonymous local instances in different module branches produced
the same declaration name. They were renamed uniquely and the actual
combined import was rebuilt. The fix changes neither an operator norm nor
a mathematical premise. Initial typeclass failures and their temporary
error-recovery `sorryAx` output are retained only as failed attempts.

The platform also reset active tool sessions. An unfinished command with
no exit status and two never-started queued commands were not accepted as
compilation evidence. The source checkpoints survived; the original three
direct agents were resumed and the commands were rerun. No agent,
background schedule, monitoring task or substitute continuation was
created.

Lean is 4.35.0, compiler
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; Mathlib is
`56a005855ea17e0b0958f73ec801ae140b0a1679` (Apache-2.0); globalEmbedding is
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. No blanket license for the
export's original sources was found in the earlier inventory. Its modules
are imported from the existing pinned dependency, not copied into this
repository. The runner now recognizes the dependency's existing
`Initialization.*` source root. Owned sources use
`-j1 -DwarningAsError=true`; unchanged pinned vendor sources use ordinary
warning handling, with their actual style warnings kept in the log.
Transitive proof axioms are checked independently of those warning flags.

```sh
python CriticalEmbedding/Convergence/Checks/compile_continuation.py \
  --shared /workspace/scratch/17c4b3643eda \
  --log-tag reproduce-third \
  CriticalEmbedding.Convergence.Checks.ContinuationThirdAxioms
```

Use `--fresh` to recompile the narrow source import closure. The actual
default `lake build` at the synchronized base also exited zero, separately
recorded in `Logs/Continuation/third-b600df27-lake-build.log`. The public
root still imports the target proposition; this build does not certify
Theorem 1. Publication retains the actual parent as `expected_sha` and
`force=false`; every published file is read back and every published proof
source is recompiled afterward. The noncircular publication receipt is
saved for the next owned packet.
