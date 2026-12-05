# B08 local dependency graph and frozen signature contract

This local graph supplements the shared Q04.02 node. It does not replace or
freeze the root graph, claim any original owner path, or assume Q04's output.

| Node | Owned file | Inputs | Proved objective |
|---|---|---|---|
| B08.W1 | PacketWeights.lean | Normed additive group, common d > 0 | Exact center separation reserve and allocation over a finite graph/tree |
| B08.W2 | PacketPairJets.lean | W1, original weighted_inner_jet_le, actual input derivative tables | All-order finite-grade pairing and native metric cross estimates retaining separation |
| B08.W3 | PacketFamilyJets.lean | W2, actual finite-sum derivative rule | Finite packet family bounds with explicit separation sums |
| B08.W3n | NativePacketFamily.lean | W2/W3, true derivative of a finite sum | Native metric jets of the two actual finite position sums |
| B08.W3s | PacketShellSum.lean | W1, explicit per-shell site counts, geometric series | A finite overlap sum independent of the number of occupied shells |
| B08.W3p | PacketShellPairSum.lean | W3s applied about the observer and each first center | Full ordered pair reciprocal-weight sum bounded by 4 M_A M_B |
| B08.W4 | SchwartzPacketJets.lean | W1/W2, actual Schwartz seminorms and affine chain rule | Actual centered Schwartz profiles satisfy the hypotheses with computed finite seminorm prices |
| B08.W4c | ComplexNeutralPair.lean | Finite complex coordinate arrays, a unit scalar | Exact real Euclidean pairing equals half the Hermitian contraction plus half the doubled-carrier contraction |
| B08.W4n | NeutralPacketJets.lean | W2/W4c and the real Hilbert structure of complex Euclidean space | Actual derivatives after subtracting the entire doubled term equal one half of the Hermitian derivatives |
| B08.W4f | FiniteSchwartzOverlap.lean | W3n/W3p/W4, uniform finite profile prices and actual shell counts | Full metric derivative estimate for the two actual finite Schwartz position sums |
| B08.A | Checks.lean, INDEPENDENT_AUDIT.md | W1–W4 | Independent signature, edge-case and transitive-axiom verification |

## W1 interface

Namespace `CriticalEmbedding.NewBatch08`.
`packetWeight (d : ℝ) (x z : E) := 1 + ‖x-z‖/d`, for a normed additive group E.

`packetWeight_triangle (hd : 0 < d) (z x z′ : E)` concludes
`packetWeight d z z′ ≤ packetWeight d x z * packetWeight d x z′`.

`packetWeight_reserve hd x z z′ K L` concludes
`packetWeight d z z′ ^ L * packetWeight d x z ^ K ≤
 packetWeight d x z ^ (K+L) * packetWeight d x z′ ^ L`.

The finite graph version allocates **every incident edge exponent** to its
vertex, with residual vertex exponent K(v) added. No acyclicity is required;
empty sets and loops are included. A single reserve per vertex is insufficient
for a star and is not the claimed statement.

## W2 interface

For `ContDiffOn ℝ k f s`, `ContDiffOn ℝ k g s`, unique differentiation on s,
x in s, d > 0 and δ ≥ 0, assume for each i ≤ k:

- `W(d,x,p)^(K+L) * (δ^i * ‖D_s^i f(x)‖) ≤ A`;
- `W(d,x,q)^L * (δ^i * ‖D_s^i g(x)‖) ≤ B`.

`separated_inner_jet_le` concludes
`(W(d,p,q)^L * W(d,x,p)^K) *
 (δ^k * ‖D_s^k (fun y => inner (f y) (g y)) (x)‖) ≤ 2^k * (A*B)`.

The native metric versions use the existing `nativeVelocityOn` and
`nativeMetricPairOn` definitions. Their hypotheses are on actual
`fderivWithin` fields of the two positions, regular through k+1 on an open
buffer. The output carries both actual tangent factors ‖u‖‖v‖; the symmetric
cross carries an additional factor 2. No bound on the target residual is a
hypothesis.

## W3 and W4 interfaces

W3 first proves the weighted finite sum rule from actual iterated derivatives.
It then consumes W2 term by term, retaining the center separation denominator
and the residual observer weight in the resulting finite numerical sum.
Empty families give the zero position and zero metric.

W4 uses `centeredProfile d p f x = f (d⁻¹ • (x-p))`. The width-weighted
derivative of this actual affine composition is bounded by a finite collection
of the original profile's Schwartz seminorms. It supplies the derivative
tables of W2 without assuming a decay estimate for the desired output.
The physical-position specialization uses the literal position
`d • centeredProfile d p f`; velocity grades through k are paid by the profile
table through k+1. This does not include an oscillatory carrier.

W3s takes a shell assignment with `2^shell(e) ≤ W(d,x,z(e))`, a nonnegative
mass, and the **count** input
`mass * card(shell j) ≤ M * (2^n)^j`. For natural L>n it proves
`mass * sum W^(-L) ≤ M/(1-2^n/2^L) ≤ 2*M`, with no dependence on a largest
shell. Constructing a spatial lattice/atlas with the required count remains a
separate task; original Convergence's translated-grid producer is not claimed.

W4c was separately registered in [the claim amendment](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7441042869).
Its exact function identity retains **both** terms and gives the same identity
under `iteratedFDerivWithin`. It does not perform phase-tag averaging, carrier
pullback, or any construction/pricing of the Q03 global mean.

W4n subtracts the **entire** doubled-carrier term on the buffer before taking
derivatives. The resulting function equals half the real Hermitian pairing
even when the unit carrier is not smooth. This is an exact cancellation of
functions; it makes no assertion that the original uncorrected carrier term
has controlled derivatives or that its real slot array is a modulated
position's actual derivative.

W4f takes two finite families of actual Schwartz profiles and actual centers.
The first family's price `schwartzPacketPrice (K+L) (k+1)` is bounded by A and
the second family's price `schwartzPacketPrice L (k+1)` by B. With nonnegative
normalization masses alpha,beta and the W3p counts of dimension n<K,L, it gives

`alpha*beta * (d^k * norm(D^k(nativeMetricPairOn univ Fsum Gsum u v)))
 <= 4 * 2^k * (A*B) * (norm u * norm v) * M_A * M_B`.

Each summand in Fsum and Gsum is the literal `centeredPosition d center f`,
whose amplitude is already d. All ordered cross terms are included. The
constant is independent of the largest occupied shell and the number of
labels, subject to the explicit normalized count assumptions. Empty families
and zero masses are included. No infinite-series convergence is claimed.

## Registered continuation

W5 is an independent scalar helper for Q03.04 at manuscript lines 3072–3075.
Its source reuse, precise intended hypotheses, ownership and dependency order
are frozen separately in `SHOULDER_PLAN.md`. It is not part of the first
packet checkpoint's 43 verified declarations.

The second W5 checkpoint contains eight production modules and
`GuardedSqrtChecks.lean`: 26 theorems, two definitions, 28 exact public
axiom queries, six signature checks and eleven independent consumers.
All nine source files have matching strict successful receipts. The actual
combined Lake target for W5, the first packet and the unchanged public root
returned zero with 3172 jobs. Its exact source hashes, commands, failures
and successful results are indexed in `Validation/shoulder-checkpoint.json`.

| W5 path | Existing edge consumed | Result |
| --- | --- | --- |
| GuardedSqrt / GuardedSqrtChart | Exact plateau identities, Mathlib smooth sqrt and open-subtype calculus | The canonical root is smooth across zeros; local representatives give the same actual global intensity and support |
| GuardedSqrtJets / GuardedSqrtLocalJets | Pinned positive-reserve export and actual scalar product jets | Uniform finite derivative prices with local broad-patch inputs |
| FiniteCorrectionTail / FiniteCorrectionTailJets | Positive degrees, actual scalar and derivative prices, published finite-sum derivative rule | Bounds on the same actual finite signed tail and a surviving half-margin |
| FiniteGuardedSqrt / FiniteGuardedSqrtLocalJets | The preceding values, derivatives and positive reserve | Canonical square recovery, smoothness and a constant chosen before the finite menu, scales and functions |

The W6/W7 continuations have separate pre-implementation contracts in
`SAMPLING_MULTIPLIER_PLAN.md`, `OBSERVATION_TAIL_PLAN.md`,
`OBSERVATION_FAMILY_PLAN.md` and `W7_PLAN.md`. Their declarations do not
enter the completed W5 count. The first packet's isolated post-publication
verification is recorded in `POST_PUBLICATION_AUDIT.md`.

## Registered actual-input continuation

These are separately claimed leaves, with the precise contracts in their
named plan files. A source-level success below does not assert a completed
aggregate gate or a proof of the global theorem.

| Node | Actual dependency edge | Current evidence |
| --- | --- | --- |
| W6a | W4 prices plus the literal fixed-site square-root amplitude | `SampledPacketPrices` strict 0, seven declarations |
| W6d | W6a and the actual differentiated self-pair sum | `SampledDiagonalJets` strict 0, one theorem |
| W6d2 | W6d with per-window angular fibers and actual spatial buckets | `WeightedSampledDiagonalJets` strict 0, two theorems |
| W7a | W5's signed finite correction and the same raw value caps | `FiniteGuardedIntensityBounds` strict 0, one theorem |
| W7b | W7a directly feeding W6d2 at the selected centers | `FiniteGuardedSampledDiagonal` strict 0, one theorem |
| W6b | Original JetBudget scalar multiplication plus W4's actual profile derivatives | `ObservationMultiplierJets` strict 0, four declarations |
| W6c | W6b applied to the literal scalar defect, using the open plateau and extra profile decay | `ObservationCutoffTail` strict 0, two theorems |
| W6f | W6b supplying both velocity families to W3n, with all ordered cross terms | `ObservationMultiplierFamily` strict 0, two theorems |
| W8a | Actual TangentPrimitive lift, its derivative product rule, and existing symmetric Gram descent | `TangentCovectorCutoff` strict 0, three declarations; prior failures retained |
| W8b | W8a and the original concrete metric row inverse, retaining the kernel residual | Corrected strict 0, four declarations; the redundant row-target finite-dimensional instance was removed, with the failed receipt retained |
| G1–G3 | Original translated grid, integer interval counts, actual dyadic shells, then W3s | Corrected strict 0, three theorems; failed pinned-API/linter attempt retained |
| G4 | G2's produced shell and spatial mass feeding the same raw finite-intensity W7b | Strict 0, one theorem; independent actual selected-grid consumer passed |
| W8s | W8b with the original forcing supported in the exact cutoff plateau | Production and independent strict 0, two theorems; separate aggregate gate |
| W6k | Ordinary kernel jets, open cutoff plateau, and extra decay | `ObservationKernelCutoff` and its independent checks strict 0; separate one-theorem scope |
| W6h | W4's actual half-Hermitian profile kernel table feeding W6k | Production and independent strict 0; separate one-theorem scope |

The W6b success is the actual receipt
`Validation/attempts/20261205T190059.326118Z-ObservationMultiplierJets.json`.
Its four exact axiom queries contain only `propext`, `Classical.choice` and
`Quot.sound`. The original W6 prerequisites have 38 genuine fresh compiler
successes and 46 separately validated artifact reuses. W8's original
closure has six genuine fresh successes and 21 validated artifact reuses.
Neither import completion by itself proves the new producer.

All twenty W6/W7 declarations now have matching independent strict queries
in `MultiplierChecks` and `MultiplierFamilyChecks`. The latter uses the
actual signed nonempty correction menu to give different intensities at
co-located windows. Its final scope is frozen independently of the later
W8, grid, forcing-support and observation-kernel sources. The actual
combined Lake gate returned zero after 304.395 seconds with 3887 jobs.
The ten matching source hashes, twenty independent axiom closures and
the actual raw-log hash are in `Validation/continuation-checkpoint.json`.
This scope is now published at `eba67350ecbc69fc6fc3c4e7a6b63715015ffce9`.
Its fixed 1,368-file post-publication snapshot passed six commands, including
the 3,887-job actual rebuild and two fresh, disjoint strict query sets.

The next aggregate contains only W8a/W8b/W8s, G1–G4 and W6k/W6h: twelve
sources, thirteen theorems, two definitions and fifteen independent exact
axiom queries. All twelve strict source commands have actual zero exits.
Its combined Lake command returned zero after 301.88 seconds with 3,988
jobs. The frozen submission is `Validation/cutoff-grid-gate-plan.json`;
the actual collection is `Validation/cutoff-grid-checkpoint.json`.
No later scope enters its count.

This fourth aggregate is now published at
`65098f81cc11a8cfa7ca03aca12137fb846bb605`, with all 118 changed files read
back in full and checked against their exact UTF-8 bytes and Git blobs.
The fixed 1,434-file snapshot passed nine actual post-publication commands:
the 3,988-job explicit rebuild, the 2,608-job default build, five fresh strict
check modules with fifteen disjoint queries, a fresh strict public entry,
and the toolchain version check. The complete immutable-snapshot evidence
is in `Validation/PublishedReadback4/` and
`POST_PUBLICATION_CUTOFF_GRID_AUDIT.md`.

## Subsequent registered consumers

`CONTINUOUS_CENTER_ENVELOPE_PLAN.md` fixes two declarations for one actual
Haar center integral. It reuses `scaledMomentKernel_integral` and produces
the normalized polynomial-envelope mass and a Bochner norm estimate from
an a.e. pointwise bound. It performs no angular integration.

`FORCING_SUPPORTED_CUTOFF_JETS_PLAN.md` fixes three declarations for the
literal moving row inverse and moving stress identification. The actual
relative chart is priced with its own jets. Three existing variable-operator
Leibniz bounds give the displayed `8^k` coefficient; the unchanged exact
commutator on the whole open buffer transfers the ordinary jets.

`HERMITIAN_CENTER_INTEGRAL_PLAN.md` fixes one direct consumer of the first
two Haar statements and W6h. It integrates the actual observer jet over a
measurable center set using a single fixed outer cutoff and uniform original
profile prices. The absolute integrability of that jet is an output. Its
identification with a derivative of the integrated field requires a later
local domination argument.

All six declarations in these center, moving-chart and Hermitian-center
plans have both production and independent strict successful commands.
The combined thirteen-target Lake gate returned zero with 3,994 jobs in
22.620 seconds. Its source hashes and six exact standard-only query sets
are frozen in `Validation/center-moving-checkpoint.json`; the independent
report is `CENTER_MOVING_INDEPENDENT_AUDIT.md`. This six-declaration scope
excludes the following registered leaves.

`OBSERVER_CENTER_DERIVATIVE_PLAN.md` fixes one first-derivative interchange
for the same normalized spatial mean. A common almost-everywhere event
contains every nearby observer and its actual derivative price. A local
weight comparison supplies an integrable dominating envelope; the endpoint
price does not inherit that comparison's factor. The production command
has returned zero. Its independent actual nonzero derivative consumer is
separate from the preceding six-declaration scope.

`FORCING_SUPPORTED_CUTOFF_ANNULUS_PLAN.md` fixes two actual support/annulus
leaves. The derivative of the cutoff vanishes on its open plateau. The
weighted moving-row cutoff jets consume covector decay only on the closed
support of that derivative; actual coefficient jets vanish off that
support. Both production queries have a strict zero exit after a retained
failed API/type-inference attempt. Independent consumers remain separate.

`MAPPED_GRID_COUNT_PLAN.md` fixes three leaves for the image of the same
native lattice on a source patch with an anti-Lipschitz bound. An arbitrary
ambient observer requires no preimage: a selected source anchor bounds the
image-ball population, then the unchanged dyadic summation consumes it.
The constants are `(4*C*R/a+1)^n`, `(8*C+1)^n` and `2*(8*C+1)^n`.
Here `n` is the source dimension, not the ambient dimension. The ball,
shell and sum signatures were registered before the first source command.
They do not produce a change-of-variables Jacobian or physical transport.

Two downstream consumers have separately frozen one-declaration contracts.
`HERMITIAN_CENTER_DERIVATIVE_PLAN.md` feeds W6h's grades zero and one into
the actual ObserverCenterDerivative theorem. It constructs the derivative
of the same fixed-set half-Hermitian center mean, with raw section
measurability and a single common a.e. center event. It retains the same
cutoff, profiles, normalization, tail exponent and half factor.
`MAPPED_GRID_DIAGONAL_PLAN.md` feeds G5's actual shell map into W7 with
`p b = φ (nativeGridCenter o a b)`. This same point samples the raw
guarded intensity and centers the actual Schwartz position. The candidate
bucket set, including empty angular fibers, lies in the same anti-Lipschitz
source patch. A real normed observation space is explicit at this derivative
consumer; it was not required by the geometric counting theorem.
Both plans were independently reviewed before implementation and are
excluded from the six-declaration center/moving publication scope.

W8 preserves the complete cutoff identity before any physical normal-field
identification. B09 retains the actual normalized normal shape rows and
their finite-field strain. A general strength contributes its adjoint;
the manuscript's `A Eᵀ II / μ` form uses the prescribed self-adjoint strength.
The same stress metric and normal Riesz identification still have to match.

G1–G4 count distinct integer indices of one actual grid. They do not merge
co-located windows or claim atlas-wide transport bounds. G4 has one spatial
mass because it estimates the self-diagonal; W6f's complete ordered metric
keeps both independently supplied normalization masses.

## Open external edges

W1–W4 → Q04.02 requires the actual response profiles' weighted seminorm prices,
full scalar cancellation including chirp, repeated coordinate transport,
uniform local center counts, and the uniform coefficients for the same
installed physical map. W1–W4 do not prove any of those producers. Real
pairings cannot silently replace complex Hermitian pairings or raw modulated
waves whose derivatives still contain the carrier frequency.
