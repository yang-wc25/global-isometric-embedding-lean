# Independent review of the fixed finite atlas

The application is the physical limit in Theorem 1 of
`critical-dimension-prescribed-metric.tex` at revision
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, lines 3662–3686.
The fixed finite cover and the limit of the actual atlas norm are claims
GS3.12a–c. The inputs are the smooth physical reference $F$, the family of
increments $U_m$, and the stated graded finite-block estimates on that family.

## What the cover observes

At each center $x$ the earlier estimate provides a single window $W_x$ and
one family of prices $a_x(k,m)$, valid for every derivative order $k$ and
every physical stage $l$. Its compact closure is contained in the target
of the chart $e_x$. The physical neighborhood is
$e_x.\mathrm{source}\cap e_x^{-1}(W_x)$. The inverse image by itself
could include points outside the source, where a partial homeomorphism has
no chart interpretation. The intersection is open and contains its center.
These sets cover $M$, so compactness selects a finite set of centers $I$.
The same $I$ and $W$ occur before the quantifier over $j$ and the limit in
$l$ in `finiteBlocks_originalResidual_finiteAtlasCjNorm_tendsto`.

For each selected center the observable field is precisely the chart tensor
of $R_g(F+\sum_m U_m)$ minus the chart tensor of
$R_g(F+\sum_{m<l}U_m)$, where $R_g(P)=g-\gamma(P)$. The same given $g$,
inverse chart, physical increments and finite-prefix indexing occur on both
sides. At stage $l$, the augmented Gram uses side length $l+1$ because $F$
is term zero. Openness of $W_i$ identifies its within-jet with the ordinary
jet there, as required by the original atlas norm. Price nonnegativity
follows at each selected center by evaluating the local norm estimate at
that center. This argument has no need to choose a point of an empty chart
index type.

## What the norm measures

The pinned export `Initialization.Assembly.AtlasCjNorm` defines the norm as
the maximum of the observed chart norms with a zero inserted. Each chart norm
is the sum over $0\leq k\leq j$ of the suprema of the actual iterated derivative
norms. Each supremum also has an inserted zero, covering an empty window.
The quantitative bound takes the finite sum of every selected chart price
at every order through $j$. Nonnegativity bounds each individual chart price
by that sum. Every constituent tends to zero for fixed $i,k$. Finiteness of
$I$ and the finite order range give convergence to zero for the exported
norm. An empty manifold permits an empty covering family. Its literal atlas
norm vanishes at every order. For $j=0$, the chart supremum measures function
values and the price still sums the chart contributions for order zero.

This establishes convergence on the fixed finite atlas selected from these
observations. For a separately imposed atlas its derivatives would have to
be transported to the selected windows. Even on a fixed atlas the residual
difference may vanish identically while the residual remains nonzero. For a
unit-slope reference, zero increments and prescribed coefficient $4$, both
residuals have coefficient $3$ at every stage. The upstream correction and
decay of the finite original residual are still needed to identify the limit
metric with $g$.

## Kernel results

`AtlasLimitChecks.lean` imported the three atlas modules in a separate
`-j 1 -DwarningAsError=true` Lean process. This exited zero in 2.86 seconds.
Its 18 axiom reports cover all ten public producer declarations, four
declarations of the original norm package and four independent regressions.
Independent comparison of the actual output with the requested fully
qualified names found exactly those 18. The axiom union consists solely of
`propext`, `Classical.choice` and `Quot.sound`. The source and log hashes
match their strict process receipts. The raw transcript SHA-256 is
`1751537aaa46385a852c64cca68ec0a4669656c3ca40190757bf0c2e16d06d73`.
[Raw signatures and kernel output](Logs/continuation-dag-first/AtlasLimitChecks.log) ·
[Independent declaration and axiom comparison](Logs/continuation-audit-atlas.json) ·
[Original norm dependencies and quantitative norm build](Logs/atlas-limit-first/receipts.json).
