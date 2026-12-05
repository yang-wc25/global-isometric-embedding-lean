# W6: fixed sampled coefficients and actual observation multipliers

This plan precedes implementation. It preserves the original Correction
owners' phase, response, global-mean and reconstruction responsibilities.
The fixed manuscript is commit 60a95780, blob c823daa54a9eac94ac2c2fc5926082c84ab415ab.

## Variables and reuse

At TeX 2982–2985 and 3094–3099 the sampled coefficient is evaluated at the
fixed site z. Its derivative with respect to the observation x is zero.
Center derivatives at TeX 3011–3017 are a separate operation. Genuine outer
observation cutoffs appear at 3022–3024. A derivative of a variable scalar
multiplier includes its derivative; none of these claims removes that term.

`map_smul_eq_mul` applies directly to the finite supremum seminorm defining
`schwartzPacketPrice`; no scalar Leibniz reproof is needed for a fixed site
coefficient. `centeredPosition d p (c • f)` is exactly
`fun x => c • centeredPosition d p f x`.

For a real observation-dependent scalar, the original
`Installation.NativeAccelerationJets.JetBudget.smul` already proves the
full same-scale scalar/vector product estimate. Use it with the singleton
observation set and the d-scale input tables. The bound d<=ell converts the
slow scalar table to that scale. The profile price is divided by the positive
observer weight and multiplied back after the product estimate. Mathlib's
actual iterated derivative of fderiv raises the required position grade by
one. This does not create a second Leibniz theorem or a new jet model.

## Nodes and owners

| Node | Owner/file | Precise output |
|---|---|---|
| W6a | reuse_bridge / SampledPacketPrices.lean | Exact scalar homogeneity of the existing finite Schwartz price; equality of literal scalar-weighted positions; fixed-site nonnegative root square and price adapters. |
| W6b | theorem_proof / ObservationMultiplierJets.lean | For actual P(x)=a(x) • centeredPosition d p f x, derive weighted position and velocity jets from actual slow scalar and Schwartz tables, using the original JetBudget product. |
| W6d | reuse_bridge / SampledDiagonalJets.lean | A full actual sum of self-pair metric jets with sampled coefficients, normalized by one shell population, preserving the sampled intensities and weights. |
| W6e | independent_audit / MultiplierChecks.lean | Actual examples distinguish a fixed site coefficient from an x-dependent field, preserve the Da term, and distinguish the diagonal from the full Gram. Exhaustive axiom queries. |

## W6b signature contract

Let E,V be real normed spaces (V a real inner-product space where needed),
O an open subset of E, x in O, 0<d<=ell, k,K natural numbers, f a true
Schwartz profile and a:E->R of class k+1 on O. Assume every slow derivative
through k+1 satisfies `ell^i * norm(D^i a x) <= A`. Put
`B=schwartzPacketPrice K (k+1) f` and W=packetWeight d x p.
For the literal P above, the output velocity price is

`W^K * (d^k * norm(D^k(fderiv R P) x)) <= 2^(k+1) * A * B`.

Within-domain versions must use the actual open buffer and its native
derivatives. The k+1 input grade is mandatory. The profile position already
has amplitude d; no second width factor is inserted. The proof pays the
Da term in the actual derivative of P. Full finite sums can consume this
table through the already-published W3 native metric theorem; all ordered
cross terms and both normalization masses remain present.

## W6d signature contract

For a finite family i in S, fixed centers p(i), true profiles f(i), sampled
intensities t(i)>=0 and weights omega(i)>=0, put

`P_i(x) = (sqrt(mass) * sqrt(t(i)*omega(i))) • centeredPosition d (p(i)) (f(i)) x`.

The displayed diagonal is
`Hdiag(x) = sum i in S, nativeMetricPairOn univ P_i P_i u v x`.
It is an actual function, differentiated after the sum. Homogeneity gives
the literal coefficient `mass*t(i)*omega(i)` in every self-pair. A single
shell count `mass*card(shell j)<=M*(2^n)^j`, exponent K>n, uniform intensity
and weight ceilings, and the relevant two profile prices give a bound with
the single factor 2*M and the usual 2^k, tangent-slot and profile factors.
The constants and signs must be displayed explicitly in the final source.

This is not the Gram of the sum of the P_i. It is also not by itself the
paper's phase-projected Hermitian mean. Those identities require the original
phase selection and real/complex conversion. A full absolute two-family sum
still costs the two shell normalizations from W3; a square-root site mass
does not pay two independent population counts. No physical uniformity is
claimed by silently cancelling a missing mass.

## Verification

All W5 sources remain a separate checkpoint while W6 develops. Only proved,
strictly compiled W6 statements enter its receipts. Every public declaration
is queried for its transitive axioms, and the final finite consumers keep the
actual positions, coefficients, centers and derivatives unchanged.

## W6d2 grouped angular weights

This interface precedes implementation in `WeightedSampledDiagonalJets.lean`.
Let `I : Finset ι` be the packet labels, `J : Finset κ` the chart/window/site
buckets and `bucket : ι → κ` a map taking each selected label to J. The bucket
type has decidable equality. Each bucket b has a center `p b : E` and a
shell `shell b : ℕ` at the fixed observer x. Several buckets may have the
same center. The family has one positive width d. Assume nonnegative mass
and M, `n < K`, and for b in J, `2^(shell b) ≤ packetWeight d x (p b)`.
For each integer j the single population assumption is
`mass * card(J.filter (fun b => shell b = j)) ≤ M * (2^n)^j`.
For i in I the given angular weights are nonnegative, and for every b in J
the sum of these weights over `I.filter (fun i => bucket i = b)` is at most one.
Neither cardinal bound nor angular-weight ceiling is imposed on that fiber.

1. `packetWeight_shell_sum_le_of_bucket_weights` takes these data and proves
   `mass * ∑ i ∈ I, angularWeight i / packetWeight d x (p (bucket i))^K ≤ 2*M`.
   Its numerical proof regroups by the supplied bucket map and uses
   `packetWeight_shell_sum_le_twice` on J. Both finite sets may be empty.
2. `sampled_metric_diagonal_jet_le_of_bucket_counts` additionally takes a
   real inner-product target V, actual Schwartz profiles `f : ι → 𝓢(E,V)`,
   fixed directions u,v, and nonnegative ceilings T,A,B. The intensity data
   at each label obey `0 ≤ t i ≤ T`. The grade k+1 Schwartz prices of f i
   with decay powers K and 0 are bounded by A and B on I. With the exact
   `P i = sampledPacketCoefficient mass (t i) (angularWeight i) •
   centeredPosition d (p (bucket i)) (f i)`, the theorem proves
   `d^k * ‖D^k (fun y => ∑ i ∈ I, nativeMetricPairOn univ (P i) (P i) u v y) x‖
   ≤ (2*M)*2^k*T*(A*B)*(‖u‖*‖v‖)`.
   W6a's sampled coefficient identity, W2's actual packet-pair and finite
   derivative bounds, and the first W6d2 inequality give this estimate.
   The angular normalization stays inside each bucket before the spatial
   shell count. No bound on the cardinality of an angular fiber enters the
   final constant.

The label and bucket distinction follows the chart, site, window and
angular-stratum labels at TeX 2801–2807. The nonnegative mass at fixed nodes
is a finite input from the cubature construction discussed at 2808–2826.
The W6d2 output concerns the sampled real self-pair diagonal from W6d. The
phase-selected mean, the full Gram cross terms and angular-node selection
retain their existing dependencies.
