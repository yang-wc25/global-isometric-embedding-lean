# Independent check of the finite material chart transfer

The source is Theorem 1 of `critical-dimension-prescribed-metric.tex` in
`yang-wc25/global-isometric-embedding` at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`.
Lines 3520–3569 transfer the correction to the true iterate. Lines 3573–3587
select the block threshold. Lines 3646–3659 describe the exit, and 3662–3675
take the physical limit. The B09 adapter consumes the outgoing full-tensor
estimate and the block-entry budget. Their producers remain upstream.

## Tensor and chart quantifiers

Fix the given metric $g$, the same physical history $F_j$, and
$R_j=\mu^{-2}(g-\gamma(F_{j+1}))$. At a point $x$, the fixed receiving chart
is $d=\mathrm{chartAt}(x)$. An individual step can use an available $e_i$
belonging to the fixed finite family, with $x$ in its actual source. Both
charts are in the maximal atlas, $d(x)$ is in the target of $d$, and
$d^{-1}(d(x))=x$. For this step the transition from receiving coordinates
to material coordinates has derivative $J_i=D(e_i\circ d^{-1})(d(x))$.
The tensor in $d$ is the tensor in $e_i$ composed with $J_i$ in both slots.
This is the existing transition theorem for the same section evaluated at
the same point. The full operator norm pays $\lVert J_i\rVert^2$. Evaluating
it at two unit basis vectors has no additional factor. The finite, pointwise
sum $P(x)=\sum_i\lVert J_i\rVert^2$ pays for every allowed choice of $i$.
This permits the index to vary with $x,j$. The target endpoint permits its
constant to depend on $x$. No global chart derivative bound is required.

For an empty material family $P(x)=0$. If there is an observation point,
the premise that eventually some chart contains it cannot then hold. The
empty source imposes no such obligation. In source dimension zero there
are no basis slots to estimate.

## Which operation pays

Write $q=65/32$, $\delta=1/64$ and let $r$ be the block containing update
$j$. Then $\mathrm{entry}(r)\le j<\mathrm{entry}(r+1)$. The recurrence
$h_{j+1}=h_j^q$ and $0<h_0<1$ imply $h_j\le h_{\mathrm{entry}(r)}$. Thus
the entrance budget $C_r h_{\mathrm{entry}(r)}^\delta\le1$ absorbs the
actual coefficient $C_r h_j^\delta$. The bound in the fixed chart for
$R_j$ is $P(x)C_r h_j^{q+\delta}$ at the two unit vectors. The existing
`fixedChartResidualBounds_of_outgoing_estimates` divides by $h_{j+1}$ and
shifts the index to the outgoing state. The input field already contains
$\mu^{-2}$. The result concerns all sufficiently large state indices. It
does not require a bound on the initial residual from the first operation.
This conditional normalization theorem quantifies over all real $\mu$.
Lean defines $0^{-1}=0$, so at $\mu=0$ its divided residual is identically
zero for every $F$. Application to the actual geometric iteration uses the
fixed positive $\mu$ of the construction and the corresponding endpoint
hypothesis.

The boundary case $j+1=\mathrm{entry}(r+1)$ matters. Spending the next
block's budget instead could produce $C_{r+1}h_j^\delta>1$ even for a
perfectly legal next entrance. For $C_{r+1}=h_{j+1}^{-\delta}$ the product
at its own entrance is $1$, whereas the premature charge is
$h_j^{(1-q)\delta}>1$. The Lean regression reads both sides of the actual
stage boundary, using the existing `stageIndex`.

## Counterexamples to weaker chart and budget assumptions

Take any $n\ge3$ and the flat torus $T^n$ with the product metric $g$.
Put $F_j=2F_{\rm std}$, where $F_{\rm std}$ is the product of the unit
circle embeddings. This is a smooth embedding into $\mathbb R^{2n}$, and
the coordinate inclusion embeds it into the prescribed critical space
$\mathbb R^{n(n+1)/2}$. Set $\mu=1$, take all physical increments equal
to zero, and take $h_j=h_0^{q^j}$ with $0<h_0<1$. The actual metric
residual is $-3g$ at every stage.

* If each step may use an arbitrary new chart, rescale the local angular
  coordinates by $e_j=h_j^{-(q+\delta)/2}\theta$. The outgoing tensor in
  that chart has norm $3h_j^{q+\delta}$, so a uniform coefficient $3$
  suffices. Choose $h_0$ sufficiently small for $3h_0^\delta\le1$. In any
  fixed chart, the normalized residual is $-3g/h_j$, and a nonzero diagonal
  coefficient diverges. These expanding charts violate the fixed finite
  material-family assumption.
* With the angular chart fixed, take one operation per block and let
  $C_j=3h_j^{-q-\delta}$. There is a finite coefficient at every step and
  the outgoing estimate holds with equality. Its normalized bound is
  $C_j h_j^\delta=3h_j^{-q}$, which grows without bound. This violates
  the entrance budget.

The examples test the necessity of the two formal hypotheses. The
manuscript fixes its physical atlas and chooses the block thresholds. These
examples therefore give no counterexample to its theorem.

## Boundary with the finite correction

In the source, the transfer of the correction to the unsmoothed map uses
the term $-2G(d(W-S_bW),dV)$ for the very displacement $V$ used at the
comparison. In one coordinate, take at a point $\mu=1$, derivatives
$\bar F'=1$, $F'=2$, $V'=1$ and $g=7$ with $hD=h\bar D=3$. The comparison
residual there is zero, while the updated true residual is $7-3^2=-2$,
the value of that cross term. The adapter starts after this transfer, with
the actual map $F_{j+1}$. It cannot manufacture the correction, its absolute
placement, or the required block-uniform bounds from the frozen residual.

## Build attempts

The first explicit Lake run stopped at `FiniteMaterialCharts.lean`, before
the check module ran. Its only producer error concerned elaboration of
nonnegativity for the operator norm of a chart tensor. The revised source
uses the continuous linear map's `opNorm_nonneg` lemma directly. The first
attempt contributes no axiom checks. [First process receipt](Logs/transfer-first/receipts.json) ·
[First build log](Logs/transfer-first/lake.log).

The second Lake run built both transfer producers and the normalized-table
adapter. Its boundary regression failed because the arithmetic tactic treated
`entry r.succ` and `entry (r+1)` as separate arithmetic atoms. The revised
test states the type of the strict inequality using precisely the expression
in the goal. The failed check module's output is retained separately from a
successful kernel transcript. [Second receipt](Logs/transfer-second/receipts.json) ·
[Second build log](Logs/transfer-second/lake.log).

The third run at main `503412ca3a8185d22246ae2d2cffee9ab0a7abe5`
completed 3,874 Lake jobs in 17.71 seconds and then compiled each of the
five source modules in a fresh strict Lean process. All six processes
exited zero. Their recorded SHA-256 hashes match an independent read of
each raw log. All five source hashes match the frozen sources, and every
process reported that the sources remained unchanged. The strict runs took
3.85, 3.91, 2.81, 3.41 and 2.36 seconds in dependency order.
[Third receipt](Logs/transfer-third/receipts.json) · [Lake log](Logs/transfer-third/lake.log).

The independent check matched each exact declaration name and its source
line in the Lake log against the corresponding fresh Lean output. The 13
queries in `Checks` and the single query in `NormalizedChecks` cover seven
new producer declarations, three regression statements and four reused
exports. Each of the 14 reports exactly `propext`, `Classical.choice` and
`Quot.sound`. The two strict check logs have SHA-256 hashes
`dc3834690fd0152bdd7563d9bf26b66e8659e23d95a6c5f47b34c12a0861e225` and
`32055bd380430c94b97b95661f125cb515362d6caabdb5aad149a0c30a64a4a9`.
[Block and chart checks](Logs/transfer-third/strict-Checks.log) ·
[Normalized check](Logs/transfer-third/strict-NormalizedChecks.log) ·
[Independent receipt](Logs/transfer-audit.json).
