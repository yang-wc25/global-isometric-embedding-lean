# New batch 7: auxiliary analysis for the angular sublevel argument

## Scope and ownership

This is a new window, not the continuation of original window 7. The original
ten owners retain all their paths and tasks. Original window 6 owns P05.02.c in
its detailed blueprint; this directory supplies separately named general
auxiliary lemmas for that owner and for the mixed-determinant consumer. It does
not claim the construction of the actual signed host or its derivative floors.

Claim: Issue 1, comment 7440960880, read back byte for byte. Intake main:
`a862fc21c96dc7041e485a5c4f620df6d0a19391`. Source: the manuscript at
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, line 1963, with consumers at
2416–2425, 2559–2572, and 2866–2880. The pinned main has no AGENTS.md or
claims directory. The public DAG is still unfrozen. No public entry point,
dependency pin, or existing owner file is changed here.

## Auxiliary dependency graph fixed before integration

| New node | Exact obligation | Direct inputs | Owner within this window |
|---|---|---|---|
| NB07-AUX-I1 | Ordered `a+1` zeros produce an actual zero of `iteratedDeriv a` | Mathlib Rolle, induction on order | Definitions / reuse |
| NB07-AUX-I2 | Some actual derivative equals `a!` times the Lagrange divided difference | I1, Mathlib polynomial interpolation and derivatives | Definitions / reuse |
| NB07-AUX-P1 | No `a+1` separated nodes gives a finite closed-ball cover with cardinality at most `a` | Mathlib packing / covering numbers | Proof |
| NB07-AUX-P2 | The same obstruction gives real Lebesgue outer measure at most `2*a*delta` | P1, ball measure and finite subadditivity | Proof |
| NB07-AUX-D1 | Pairwise separation bounds every denominator and the entire divided difference | Ordered products and finite sums | Lead |
| NB07-AUX-S1 | An actual derivative floor excludes separated small-value nodes and bounds the actual sublevel measure | I2, P2, D1 | Lead |
| NB07-AUX-S2 | Finite interval/box estimates give one exponent, with zero-order and positive multiplier cases | S1, product measure, finite sums | Lead and audit |
| NB07-AUX-U1 | Actual angular derivative readings retain a common positive floor in one low-data neighborhood | Existing `Installation.UniformMargins.finiteWindowReserve` | Independent audit |
| NB07-AUX-A1 | A nonzero analytic germ has a unit ray and first nonzero finite derivative order | Mathlib Taylor series, diagonal evaluation | Definitions / reuse |
| NB07-AUX-A2 | One nonzero reading on a preconnected analytic host gives a nonzero germ at each mark | Mathlib analytic identity principle, A1 | Definitions / reuse |
| NB07-AUX-A3 | Joint finite smoothness implies continuity of the actual frozen-parameter angular derivative | Iterated Fréchet derivatives, A1 line identity | Definitions / reuse |
| NB07-AUX-C1 | Compact guards admit a finite actual direction/order menu with a common positive floor | A1/A3, open finite subcover | Independent audit / definitions |
| NB07-AUX-H1 | A linear coordinate equivalence transports actual Haar outer measure by a fixed positive finite factor | Mathlib uniqueness of Haar measure | Proof |
| NB07-AUX-H2 | Construct product coordinates for a prescribed nonzero direction, preserving its actual speed | Mathlib complementary subspaces, H1, S1 | Proof |
| NB07-AUX-M1 | Mixed zero/positive-order menus have one positive cutoff and one positive-denominator exponent | S1, finite subadditivity, zero-order value floor | Independent audit |

All regularity, interval, dimension/order, positivity, separation and threshold
assumptions remain explicit. The distinguished set is the actual set
`{x in Icc lo hi | abs (f x) <= t}`. No field of an input record assumes its
measure estimate. The packing lemmas use outer measure and do not require
measurability. Fubini consumers will state measurability explicitly.

## Reuse inventory

The unchanged root lakefile already imports Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679` and the prior parallelizable export
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. All ten dependency checkouts were
compared with the pinned manifest and matched. Lean 4.35.0 reports compiler
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.

Mathlib supplies Lagrange interpolation, polynomial derivatives, one-dimensional
Rolle, finite tuple sorting, packing and covering numbers, and Lebesgue interval
measures. The new files import these implementations rather than copying them.
Existing `Installation.UniformMargins` and `Stress.Phase1.TopologyChecks` supply
the compact uniformity producer. The previous export's MomentCoefficients uses
Lagrange bases but supplies no corresponding smooth-function divided-difference
or sublevel theorem. The project REUSE.md records JanetCartan and SphereEversion;
neither its local embedding endpoint nor the old parallelizable endpoint is used
as a substitute for the global critical-dimension theorem.

## Verification and remaining boundaries

Record exact commands, exits, source hashes and printed axiom closures in this
directory's build receipts. New modules must pass strict standalone compilation
and their explicit Lake target, as well as a root build. A root build still only
checks the current public target proposition; it is not evidence of Theorem 1.

The general selection of finite angular witnesses is now included through A1–C1.
Producing the actual geometric analytic host and its nonvanishing inputs,
physical continuation and uniform mixed-determinant measure remains with the
original owners. None is discharged by a generic conditional estimate here.
There are exactly three direct agents and no descendant agents or scheduled
work. Checked leaf completion or upload is not a stopping condition.

## Next graph slice (separate from the 62-declaration first packet)

These signatures and boundaries were agreed among the same three agents before
assembling the next slice; they do not alter the public unfrozen DAG.

| Node | Exact next obligation | Inputs | Owner |
|---|---|---|---|
| NB07-AUX-B1 | Inscribe an actual compact directional box inside a neighborhood, with the mark in its interior | H2, product neighborhoods | Proof |
| NB07-AUX-B2 | Prove a local actual sublevel bound on that fixed box | B1, S1, H1 | Proof |
| NB07-AUX-G1 | Nonzero analytic germs on a compact set give one actual global sublevel power bound | A1, B2, M1 | Definitions / reuse |
| NB07-AUX-PB1 | Fix one coordinate box and its constant before quantifying over functions/parameters | H1, S1, explicit constant | Proof |
| NB07-AUX-PC1 | A finite parameter-window/space-window cover yields constants independent of the parameter | FiniteCover, M1, compact product cover | Independent audit |
| NB07-AUX-G2 | A jointly smooth family with nonzero analytic angular germs on a compact product has one uniform actual sublevel bound | A3, PB1, PC1 | Definitions / reuse |
| NB07-AUX-R2 | A continuous positive multiplier $ρ$ on $P₀×K$ has a common $m>0$. If the actual $f(p,·)$ sublevels have bound $Ct^β$ for $0<t<ε$, the actual $ρ(p,·)f(p,·)$ sublevels on the same $K$ and measure have bound $(C m^{-β})t^β$ for $0<t<mε$, uniformly for every $p∈P₀$. | Persistence.compact_radial_sublevel_subset, product compactness, monotonicity of measure and real powers | Independent audit |
| NB07-AUX-W2 | Push an actually bounded density forward by `x ↦ b + r • x` and bound the resulting measure by the density bound times the inverse volume scaling | Mathlib `withDensity_mono`, `map_mono`, `map_addHaar_smul`, translation invariance | Proof |
| NB07-AUX-N1 | For one angular signal family on an open host, derive a uniform small-sublevel power estimate for the product of the signal with a positive multiplier under a continuously weighted Haar measure. The parameter space carries only its topology. | ContinuousParameterSublevel (local germs and actual jointly continuous angular jets), PositiveMultiplierSublevel (signal lower bound), WeightedSublevel (upper bound for sampling density) | Definitions / reuse |

In G2, neither `∀ parameter, ∃ constant` nor parameterwise pointwise positivity
may be silently turned into `∃ constant, ∀ parameter`. Both compactness and the
actual joint reading continuity are required and consumed. Parameterwise
analyticity is only angular; no material analyticity is added.

W2 accepts a nonzero real scale. A density bound on a source guard is
applied to the restricted source measure. The coefficient is uniform over
target sets and includes `abs ((r ^ finrank ℝ E)⁻¹)`. Original window 8
retains the cubature, sampling and mixed-event constructions in Q02.

The multiplier acts on the tested signal and has a positive minimum on the compact product guard. The sampling density acts on the measure and may vanish. The signal estimate gives an order bound before either rescaling. Its exponent applies to all guarded parameters after both operations. Analyticity is needed for the original angular germs. Constructing the actual quadratic signal, host and sampling law remains with their geometric producers.
