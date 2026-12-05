# W6f: full finite metric of actual observation multipliers

This contract was independently reviewed before source implementation.
Its unique source path is `ObservationMultiplierFamily.lean`, owned by root.
The existing W6 plan already reserves the finite-family consumer of its
actual velocity table. This refinement records its exact two endpoints.

## Inputs and output functions

Let E be a real normed space and V a real inner-product space. Let O be an
open subset of E and x belong to O. Fix a positive common packet width d
with d <= ell. There are finite label sets S,T, centers p(i),q(j), actual
Schwartz profiles f(i),g(j), and scalar functions a(i),b(j) of class k+1
on O. Their actual slow derivative tables through k+1 at x are bounded by
prices A(i),B(j): `ell^r * norm(D^r(a(i))(x)) <= A(i)`, and analogously
for b(j). These are scalar input tables, not bounds on the desired metric.

The two actual positions are

`F(y) = sum i in S, observationPosition d (p i) (a i) (f i) y`,

`G(y) = sum j in T, observationPosition d (q j) (b j) (g j) y`.

Both endpoints differentiate `nativeMetricPairOn O F G u v` itself using
`iteratedFDerivWithin` on the same open buffer O. They include every ordered
cross term. The derivative scale in the existing W3 theorem is exactly d.

## Separated endpoint

The public name is `observation_metric_sums_jet_le`. For natural K,L,k set

`priceA(i) = 2^(k+1) * A(i) * schwartzPacketPrice (K+L) (k+1) (f i)`,

`priceB(j) = 2^(k+1) * B(j) * schwartzPacketPrice L (k+1) (g j)`.

It proves

`d^k * norm(D_O^k(nativeMetricPairOn O F G u v)(x))
 <= sum i in S, sum j in T,
   [2^k * (priceA(i)*priceB(j)) * (norm u*norm v)] /
   [W(d,p(i),q(j))^L * W(d,x,p(i))^K]`.

The proof applies `observationMultiplier_velocityWithin_jet_le` for each
selected scalar/profile, then directly applies the published
`separated_nativeMetric_sums_jet_le`. The product smoothness is proved for
the same literal positions. No new Leibniz estimate is introduced.

## Uniform normalized shell endpoint

The public name is `observation_metric_sums_jet_le_of_shell_counts`.
Use nonnegative uniform scalar prices A,B and profile prices P,Q. The first
profile ceiling is at decay K+L and the second at decay L. Give the same
explicit normalized shell data as `packetWeight_shell_pair_sum_le`:

- `alpha >= 0`, `beta >= 0`, `M_A >= 0`, `M_B >= 0`;
- `n < K`, `n < L`;
- the first labels are counted in shells around x with normalized mass alpha;
- for every first label i, the second labels are counted in shells around
  p(i), with normalized mass beta.

Then the complete metric jet, multiplied by alpha*beta, is bounded by

`4 * 2^k * ((2^(k+1)*A*P) * (2^(k+1)*B*Q))
 * (norm u*norm v) * M_A * M_B`.

Zero masses and empty families are allowed. There is no division by either
normalizing mass and no replacement of the second center counts by counts
about x. Label multiplicity stays in these full-family count assumptions.

## Dependency order and boundaries

| Node | Direct reuse | Output |
| --- | --- | --- |
| W6b | Original Installation `JetBudget.smul`, W4 Schwartz prices | Actual scalar-multiplied velocity prices, including Da |
| W6f.1 | W6b within convention, published W3 native finite pairing | Complete separated finite metric derivative |
| W6f.2 | The same W6b/W3 pairing with capped input prices, and published W3 pair-shell sum | Same actual derivative with both shell masses |

The uniform endpoint applies the profile ceilings to the two velocity
tables before the same W3 call. This permits factoring a single nonnegative
constant out of the pair sum. It does not repeat a derivative rule or assume
the final metric bound.

The latest claim audit covered all 214 Issue comments through 7442357715.
B09's physical-series convergence and finite observation-atlas norm limits
remain theirs. This source proves no infinite convergence, phase projection,
mean-response identity, chirp, covector-before-normal reconstruction, or
matrix reconstruction. It is an observation-scalar consumer on the actual
given finite positions. W6b must have an actual strict successful compiler
receipt before this dependent source is compiled or counted as proved.
