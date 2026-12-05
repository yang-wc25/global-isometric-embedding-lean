# Independent audit of the actual original-metric update

## The metric and the map

Let `H(F)` denote the existing `Convergence.chartHistoryTensor g μ F` in the
identity chart on the Euclidean material domain. At tangent vectors `v,w` it
is `(g(v,w) − ⟨DF v, DF w⟩)/μ²`. The independently prescribed smooth metric
`g` occurs at both maps. The actual update is `F+μN`; the normality, absolute
shape rows and image equation defining `N` belong to the comparison map
`Fbar`. The given identity `F−Fbar=μWerr` connects these maps everywhere.

For two derivatives `A,B`, write `cross(A,B)(v,w)` for
`⟨A v,B w⟩+⟨B v,A w⟩`. The original normalized transfer then gives

```
H(F+μN)−H(F) = −cross(DFbar,DN)/μ − cross(DWerr,DN) − Gram(DN,DN).
```

Closed support inside the open window supplies global smoothness and the
identity `cross(DFbar,DN)/μ=−W` for the same finite displacement. Hence
`H(F+μN)−H(F)−W+cross(DWerr,DN)=−Gram(DN,DN)` at every point and every
pair of slots. This calculation uses `μ≠0`. For negative `μ` the coefficient,
its comparison strain and the identity use that same signed scale. The
uncompensated residual difference still contains the historical cross term.
[Original transfer](../Correction/Phase1/TransferChecks.lean) ·
[Original chart residual](../Convergence/MetricHistory.lean) ·
[Global strain](Normal/SupportedNormalStrain.lean).

## A realized test of the history term and the scale

In critical dimension for `n=2`, take `Fbar(t,s)=(t,s,t²/2)` in `ℝ³` and
one column `U(t,s)=(−t,0,1)`. Its pairings with the two tangent vectors
of `Fbar` vanish throughout the plane. The pairing with `∂tt Fbar` is one,
and its pairings with the two other second derivatives are zero. At `μ=2`
the actual normalized row is `dt⊗dt/2`. Choose `W=dt⊗dt`, `O=ℝ²`.
The row map is injective, `W` lies in its range and the equation `2Sc=W`
gives `c=1`. Therefore the canonical displacement is `N=U`. Its support
buffer is the entire plane. Set `Werr(t,s)=(−t,0,0)` and `F=Fbar+2Werr`.

At the origin, the derivatives of `F`, `Werr` and `N` on `−∂t` are all the
first ambient unit vector. The derivative of `F+2N` there is three times
that vector. For any original metric value `g₀`, the divided difference of
the actual residuals is `((g₀−9)−(g₀−1))/4=−2`. The prescribed forcing
has value one on the two chosen slots, the historical cross has value two
and the self-Gram has value one. Thus the compensated residual is `−1`.
Dropping the historical cross gives `−3`. Multiplying the self-Gram by a
second factor of `μ²` gives `−4`. The anonymous Lean consumer reads these
actual ambient velocity vectors with `orderedGram` and keeps `g₀` arbitrary.
The geometric realization above identifies the row and canonical field.

## Quantities controlled by the budget

For a positive window scale `δ`, the grade-`J+1` position table for this
same field gives its whole derivative a grade-`J` price `P/δ`. The full
ordered self-Gram then costs `2^J(P/δ)^2`. Equality of functions extends
this price, including regularity, to the entire compensated residual. Both
regularity and observation sets in the conclusion are the whole material
space. At grade zero one derivative of the position remains necessary.

In the strengthened finite frame, the two frame tables and the actual row
and forcing tables are required through grade `J+1`. The positive lower
floor is for the full-form map `normalRowSynthesis`. Its comparison with
the actual Euclidean reading retains that floor. The order-zero row table
supplies the upper class, and the explicit entry operator norm `√n` gives
the coefficient price used by the global position estimate. The finite
row family, forcing, comparison map and resulting displacement in that
estimate are identical to those in the metric update. Empty windows,
zero columns and zero-dimensional domains can be used whenever these
actual floor, support and image conditions hold. In particular zero
columns force zero forcing throughout the window by the image condition.
[Global position budget](Normal/InImageVelocityBudgets.lean) ·
[Full-form floor](Normal/ShapeFloorCoefficients.lean).

The result concerns the identity Euclidean material chart. A quantitative
bound for the history cross in an uncompensated update, transfer to other
charts and the geometric construction of the required common numerical
floor and forcing remain separate inputs to the paper's iteration. This
identity alone neither makes the residual vanish nor constructs an embedding.

## Kernel evidence

The consumer requests complete types for the three new theorems and six
axiom reports, including the original transfer, `chartHistoryTensor` and
the velocity/self-Gram estimate. The first build stopped on the unqualified bundle metric and atlas names.
After these scope fixes, the second build reached the negated tensor budget
and stopped on a type mismatch involving the curried form instances and
pointwise negation. The proof now pins the original tensor norm instances and
identifies the negation of the same function. In the third attempt, Lake
completed and all three producer processes passed. The strict consumer
rejected three unnecessary simplifier arguments in the unit-vector regression.
Removing only those names from that call preserved the regression and left
the warnings-as-errors check enabled. Each failed attempt retains its exact
four source snapshots and the original driver.
[First attempt](Logs/metric-effect-first/receipts.json) ·
[Second attempt](Logs/metric-effect-second/receipts.json) ·
[Third strict diagnostic](Logs/metric-effect-third/strict-OriginalMetricUpdateChecks.log).

On the fourth attempt Lake completed 3,926 jobs in 11.13 seconds. Four fresh
strict source checks ran for 14.45, 7.39, 6.87 and 4.64 seconds. All five
processes exited zero. The validator matched the original combined outputs
and exact runner and source snapshots of all four attempts. It also matched
the three complete explicit types and all six axiom reports in the strict
consumer against their source lines in the successful Lake output. Each
reported exactly `propext`, `Classical.choice` and `Quot.sound`. The three
new public theorems and one anonymous realized-velocity test account for
the new source surface. The strict consumer log has SHA-256
`91a61d1c06fcda4bcded3de063f67d8961dbdba2911866184339521daed79714`.
[Successful receipt](Logs/metric-effect-fourth/receipts.json) ·
[Actual strict consumer](Logs/metric-effect-fourth/strict-OriginalMetricUpdateChecks.log) ·
[Validator](Verification/validate_metric_effect.py) ·
[Audit](Logs/metric-effect-audit.json) · [Source scan](Logs/metric-effect-source-scan.json).
