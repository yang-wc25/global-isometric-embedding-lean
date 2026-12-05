# Independent check of the prescribed residual and quantitative Gram tails

The source is Theorem 1 of `critical-dimension-prescribed-metric.tex` at
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, especially lines 3662–3686.
The continuation belongs to the B09 claim in Issue 1. Its local graph assigns
GS3.9, GS3.10, GS3.11, GS3.11b and GS3.11c to the coordinate residual,
chart restriction, generic price and its two physical applications. GS4.3
checks their statements and kernel dependencies.

## The chart and the given metric

`targetRestrictedGramBuffer` takes a chart buffer meeting its center and
shrinks it inside the intersection with the open chart target. The returned
buffer contains that center and its compact closure lies inside the target.
`PhysicalGramBuffer.mono_open` proves that each within-derivative on the
smaller open set agrees with the ordinary derivative there, so all uniform
limits restrict on the same map. The material finite-block version uses the
supplied native representatives of the one physical family at its fixed
scales. A local statement for every chart center entails no numerical bound
for a specified global atlas until the finite covering and norms are chosen.

`originalResidual_maximalChart_tail` takes the independently specified
smooth Riemannian metric $g$. It transports both arguments of $g$ through
the derivative of the same inverse chart as each Gram, at every observation
point in the target. It bounds the difference between the **actual** original
residuals of $F+\sum_jU_j$ and $F+\sum_{j\in s}U_j$ in the operator norm of
that physical chart. The bound includes the derivative of the reference and
the norms of all omitted derivatives. `originalResidual_finiteBlocks_chart_tail`
constructs one observing window by intersecting the priced window with the
chart target, for every finite prefix on that window. The inherited estimate
compares two residuals. A vanishing limit residual requires additional control
of the original-metric residual on the actual finite iterates.

`originalResidual_jet_difference` first identifies the difference of the two
residual **fields** on that whole window. Its common pulled-back metric cancels
at each point before differentiating. Its order-$k$ jet is the jet of the
prefix Gram minus the jet of the limit Gram. `finiteBlocks_originalResidualJetTails`
takes the norm of exactly this jet of the residual difference and uses symmetry
of the norm under reversal. This cancellation uses the given $g$ twice in the
same chart. It supplies a quantitative bound for the distance between residuals;
the absolute residual of the limit can still be positive.

## The ordered product and its two omitted strips

Let $a_m(i)\ge0$ be a summable bound for the order-$m$ jet of term $i$.
For physical history the reference is term zero. Stage $l$ therefore uses
$s=t=\{0,\ldots,l\}$ for the augmented derivative series. At fixed derivative
order $k$, the Leibniz price of a single ordered pair $(i,j)$ is

$$
  \sum_{d=0}^{k}\binom{k}{d} a_{d+1}(i)a_{k-d+1}(j).
$$

The complete complement of $s\times t$ is the disjoint union of
$(\mathbb N\setminus s)\times\mathbb N$ and $s\times(\mathbb N\setminus t)$.
The first missing slot may pair with an early or a late second slot.
The remaining missing pairs have an included first slot and an omitted
second slot. The bound uses the absolute mass before any cancellation.
The nonnegative scalar majorants and the finite number of Leibniz terms
justify the sums in this order. `tensorGramSeries_jet_tail` bounds the
difference of the actual order-$k$ jets of the complete tensor sum and the
finite rectangle, at every point of the same buffer with a common price.

`finiteBlocks_physicalTensorJetTails` applies the estimate after choosing a
single precompact window for all derivative orders. On that same open set it
identifies the infinite tensor sum pointwise with the Gram of the derivative
of the actual chart expression for $F+\sum_j U_j$. The square truncation is
the Gram of the derivative of $F+\sum_{j<l} U_j$ there. Equality on this
open set identifies their within-jets. The resulting scalar price converges
to zero along the same physical stages for each fixed order. It depends on
the chart center and derivative order, while the observing window is common
to every order and stage.

There is an exact one-dimensional regression test. Take the initial
derivative $1$, a single omitted derivative $\varepsilon>0$ and all other
increments zero. The physical Gram change is $(1+\varepsilon)^2-1$
$=2\varepsilon+\varepsilon^2$. Dropping the interaction with the reference
would give only $\varepsilon^2$. At order zero the genuine two-strip price
with reference and positive increment is exactly the true change.

One more first-order check explains the derivative shift in the price. In
one real coordinate take $F(x)=x$ and $U(x)=x^2/2$. The omitted first
derivative is zero at the origin, but the derivative of the Gram difference
there is $[(1+x)^2-1]'_{x=0}=2$. The $a_2$ factors at order $k=1$ account
for this contribution. Dropping those factors cannot give a pointwise
first-order estimate from the values of the two slopes alone.

A search of the original `CriticalEmbedding/Convergence` and
`CriticalEmbedding/Endpoint` Lean sources found the single-pair estimates
`gramPair_jet_le` and `crossGram_jet_le` in `Smoothing/PhysicalTransport.lean`.
The first B09 packet supplies summable all-order majorants, uniform local
convergence, and an explicit order-zero tail estimate. The continuation
retains the explicit binomial price through summation over the omitted pairs.

## Kernel results

`ContinuationChecks.lean` imported all five producer files and ran as a
separate Lean process with `-j 1 -DwarningAsError=true`. It exited zero in
5.92 seconds. The independent transcript comparison matched every public
declaration in the five files and all four regression declarations, giving
23 expected and 23 observed axiom reports. The only dependencies in the
union were `propext`, `Classical.choice` and `Quot.sound`. The report compares
the source hashes of the five imported files with the hashes used in their
successful builds. The transcript SHA-256 is
`ff617a608cb951c6722f9a024ce82363d589d743e9bbb16a2bc48225e8ae4fd2`.
[Raw signatures and kernel output](Logs/continuation-dag-first/ContinuationChecks.log) ·
[Independent name, hash and axiom comparison](Logs/continuation-audit-all.json).

The preceding failed attempts remain in `Logs`. The quantitative tail proof
needed an explicit finite-sum derivative order, the correct subtype for the
two omitted strips, and a complete codomain for its private general
remainder lemma. Its public tensor-valued result requires only the normed
source and real inner-product target stated there. The final contraction
takes values in real-valued forms, whose operator spaces supply completeness.
An intermediate residual-jet check used an unavailable derivative-subtraction
lemma name. Its failed output includes Lean's recovery constant. The final
source uses `iteratedFDerivWithin_sub_apply`, and the independent strict
transcript above contains the actual kernel reports for both residual-jet
declarations. [Build attempts](Logs/tensor-tails-fourth.log) ·
[Failed residual-jet check](Logs/originalmetric-jet-identity-second.log) ·
[Final producer and consumer process receipts](Logs/continuation-dag-first/receipts.json).
