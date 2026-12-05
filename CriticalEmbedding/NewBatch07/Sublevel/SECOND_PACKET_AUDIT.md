# Independent review of the parameter-dependent estimate

This review checks the public statements and their proof terms against the angular argument at TeX 1963–1965, 2416–2425 and 2866–2880. At the time of this source review the second-packet strict build and complete kernel axiom report were **pending**. Build status and exact checked hashes belong in the verification receipts. A source review alone establishes no successful compilation.

## Public hypotheses

| Entry point | Parameter and angular regularity | Slice measurability |
|---|---|---|
| `exists_uniform_sublevel_of_continuous_angular_jets_on_open_host` | The parameter space has only a topology. On the open host, each angular slice is smooth at its marked angle. For each fixed natural order and direction, its scalar angular derivative varies continuously with the pair of parameter and angle. | No measurability premise on the original family outside the open host. |
| `exists_uniform_sublevel_of_continuous_angular_jets` | The same topological parameter and angular hypotheses. | The original angular slices must be measurable on their whole angular space for guarded parameters. |
| `exists_uniform_analytic_sublevel_bound_of_open_host` | A real normed parameter space and joint smoothness on the open host suffice for the angular hypotheses. | No global measurability premise. |
| `exists_uniform_analytic_sublevel_bound` | The same joint smoothness hypothesis. | The guarded slices are globally measurable. |

All four statements require compact parameter and angular guards, their product inside the open host, and nonzero analytic angular germs at the guarded pairs. The angular space is a nontrivial finite-dimensional real normed space with its Borel measurable structure. The measure is a fixed additive Haar measure on that space. No measure on the parameter space enters the conclusion. The compact guards may be empty. The germ is taken in the neighborhood filter of the ambient angular coordinate space at the mark. A ray may leave the compact guard while staying in the open chart near its origin. This is consistent with the paper’s use of the full ambient ordinary host.

Among these four statements the first gives the weakest parameter requirements. Its continuity assumption ranges over every order and every fixed direction. The proof uses the particular order and direction elected at each mark and finitely many of them after taking a compact subcover. Continuity as the direction itself varies is unnecessary. The compactness hypothesis concerns the full parameter–angle product; covering only a graph of correlated pairs would leave some tested fibers uncontrolled. A caller who already has local witness estimates may use `exists_uniform_sublevel_of_local_witnesses` directly. The paper's low-data stability argument must still produce the relevant actual readings for its installed family.

## What is differentiated

At $(p,x)$ the scalar test is the order-$a$ derivative at $t=0$ of $t↦f(p,x+te)$. Varying $t$ fixes $p$. Joint continuity of the resulting scalar as $(p,x)$ varies makes its strict nonzero value persist on a product neighborhood. No derivative with respect to $p$ appears in the topological-parameter statement. The joint-smooth wrapper verifies continuity by evaluating the full derivative on repeated vectors $(0,e)$, and verifies slice smoothness by inserting the fixed parameter. Neither derivation estimates a high material derivative or asks for high material jet closeness. If one interprets $p$ directly as a material variable, joint smoothness is a stronger sufficient hypothesis of that wrapper. The topological-parameter interface retains the distinction made by the paper. For a concrete separation, the family $f(p,x)=x²-|p|$ is not differentiable in $p$ at zero. Its angular slices are polynomial, and its value and all fixed-direction angular derivative readings depend continuously on $(p,x)$. The topological-parameter hypotheses allow this family.

## Localizing without changing the angular germ

For an open host $U$, let $U_p$ consist of the $x$ with $(p,x)∈U$. This is open for every fixed $p$. Taking order zero and direction zero in the scalar-reading hypothesis gives joint continuity of the actual values of $f$ on $U$. The helper `exists_localized_measurable_family` constructs a single function $g$ equal to $f$ on $U$ and zero on its complement. The restriction of each $f(p,·)$ to $U_p$ is continuous. Its extension by zero is measurable on the entire angular space. No behavior of the original function off $U$ is used to prove that claim. The proof asks for measurability only of angular slices.

For each $(p,x)∈U$, $U_p$ is a neighborhood of $x$. Consequently $g(p,·)$ and $f(p,·)$ agree throughout a neighborhood of $x$. For any fixed direction $e$, the affine ray $t↦x+te$ tends to $x$ at zero. Composing the neighborhood equality with this ray yields equality of the real functions near zero. The proof applies `Filter.EventuallyEq.iteratedDeriv_eq` to that equality, separately for each $a$. This transfers the actual order-$a$ ray reading at every host pair and therefore transfers its joint continuity on $U$. The same angular neighborhood equality transfers smoothness and analyticity. If the localized germ were zero on a neighborhood, transitivity would force the original germ to vanish there, contradicting the guarded nonvanishing premise. Equality of the values at just one point would support none of these derivative transfers.

The measurable-slice estimate is applied to this particular $g$, on the original guards, with the original measure. Since $P₀×K⊆U$, for all tested $p$ the sublevel of $f(p,·)$ on $K$ equals that of $g(p,·)$ pointwise. The final proof uses the inclusion needed for its upper bound. Thus the exported inequality applies to the given $f$ and the same $K$ and $μ$.

The analytic-germ hypothesis applies to the angular chart function before a merely smooth positive radial rescaling. Smoothness of the multiplier alone need not preserve analyticity at a point. A positive compact lower bound for the multiplier transfers the sublevel estimate by the threshold change proved in the first packet. Its Leibniz result also preserves the first nonzero angular order and permits a new cover of the smooth readings. Neither route requires claiming that the rescaled function is analytic.

## The order of constants and parameters

Each positive-order product neighborhood uses one angular direction and a single compact product box. Its coefficient is fixed by its Haar conversion, transverse measure, derivative order and floor. It works for every guarded parameter in the neighborhood. The zero-order case uses the actual value floor. Covering $P₀×K$ by interiors of the local rectangles gives finitely many rectangles independent of the tested parameter.

`exists_parametric_finite_menu_bound` takes the sum of all positive-order coefficients, the maximum of one and all selected orders, and the minimum of one and the strict applicable thresholds. For a particular $p$, inactive rectangles contribute the empty set. Active zero-order rectangles exclude the sublevel when the threshold is strictly below their value floor. The same finite sum and exponent then apply for every guarded $p$. If the sum is zero, `exists_uniform_sublevel_of_local_witnesses` may replace it by one to present a positive coefficient. The public order is one choice of $C>0$, $ε>0$, and positive natural $A$, followed by every $p∈P₀$ and every $0<t<ε$.

The example $f(p,x)=px$ on $(0,1]×[0,1]$ shows why individual estimates with coefficient $1/p$ would not justify exchanging quantifiers. The genuine compact example $f(p,x)=x²-p$ on $[0,1]×[-1,1]$ retains its double root at $p=0$. Its second angular derivative is two at every point. In the direct scalar estimate this gives exponent one half with the explicit coefficient `sublevelConstant 2 2`, equal to $4√6$. At the double root parameter $p=0$, the measured length is exactly $2√t$ when $0<t≤1$. Its separate compact-family consumer tests the exported existential-order statement. The mixed determinant additionally requires an attained physical host and a uniformly nonzero Hessian quadratic at the first sampled direction.

## Declaration inventory for the second packet

All 21 public declarations below use the namespace `CriticalEmbedding.NewBatch07.Sublevel`. The inventory is separate from the first packet’s 62 queries.

| Module | Public declarations for kernel axiom queries |
|---|---|
| LocalizedFamily | `exists_localized_measurable_family` |
| AdaptedBoxes | `exists_compact_box_in_nhds`, `exists_local_sublevel_estimate_of_directional_floor` |
| ParametricBoxes | `exists_parametric_compact_box_in_nhds`, `exists_uniform_directional_box_constant`, `exists_parametric_local_sublevel_estimate_on`, `exists_parametric_local_sublevel_estimate` |
| ParametricCover | `exists_parametric_finite_menu_bound`, `exists_uniform_sublevel_of_local_witnesses` |
| AnalyticSublevel | `exists_compact_analytic_sublevel_bound`, `exists_compact_analytic_sublevel_bound_on_preconnected`, `exists_compact_analytic_sublevel_bound_of_open_host` |
| ContinuousParameterSublevel | `exists_uniform_sublevel_of_continuous_angular_jets`, `exists_uniform_sublevel_of_continuous_angular_jets_on_open_host` |
| UniformAnalyticSublevel | `exists_uniform_analytic_sublevel_bound`, `exists_uniform_analytic_sublevel_bound_of_open_host` |
| UniformAudit | `shifted_square_curvature`, `uniform_sublevel_for_coalescing_roots`, `shifted_square_half_power_sublevel` |
| WeightedSublevel | `withDensity_sublevel_le_of_ae_bound`, `exists_compact_density_sublevel_factor` |

The source has three private proof helpers. Each is used in a public theorem whose recursive kernel axiom closure is queried.

| Module | Private helper | Direct public consumer |
|---|---|---|
| AnalyticSublevel | `exists_window_of_analytic_germ` | `exists_compact_analytic_sublevel_bound` |
| ContinuousParameterSublevel | `exists_product_window_of_analytic_slice` | `exists_uniform_sublevel_of_continuous_angular_jets` |
| UniformAnalyticSublevel | `angular_slice_contDiffAt_of_joint` | Both public theorems in the module |

These links identify where a nonstandard axiom in a private helper would surface. Only the actual `#print axioms` results can establish the closures.

### Subsequent positive-multiplier extension

The additional module `PositiveMultiplierSublevel` contributes two public queries, `positive_multiplier_sublevel_bound` and `exists_uniform_sublevel_of_positive_multiplier`. These are additional to the original nine-module inventory above. For the tested positive continuous multiplier on the full compact product, the first statement produces one actual floor $m>0$. It applies the original estimate at $t/m$ and gives coefficient $C m^{-β}$ and cutoff $mε$ with the same angular measure and exponent. The second statement carries the very same positive natural order through an existential family estimate. Continuity and positivity on the compact product suffice for this signal rescaling. The separate weighted-measure result scales the measure by its density bound and retains the original cutoff.

The additional module `AffineDensity` contributes `map_restrict_withDensity_affine_le` and `map_withDensity_affine_le`. Its restricted-source statement forms the measure with density after restricting the source measure to the guard. The dilation can be negative but must be nonzero. Translation contributes no volume factor. `NormalizedFamilySublevel.exists_normalized_family_sublevel_bound` combines the open-host analytic result for the raw signal, positive rescaling of the signal, and bounded weighting of the angular measure. All three operations retain the same guarded parameter. At this stage these three additional modules and the original nine account for 26 public queries.

## Subsequent independent kernel verification

The strict runs of 2026-12-05 supersede the pending build status at the start of this review. The two aggregate checks ran using Lean 4.35.0 with one worker and warnings treated as errors. An independent parser read the raw output and compared the fully qualified declaration names with the public declarations in the source. Each reported closure was exactly `Classical.choice`, `Quot.sound` and `propext`. No declared result was missing and there were no unregistered closures.

| Strict check | Exit | Distinct queried declarations | SHA-256 of the raw output |
|---|---:|---:|---|
| ChecksSecond | 0 | 26 of 26 in the twelve second-packet modules | `2efa70f6094dbf77011b8975ce14f3e10cb15d3b98833faa8b0fde19ef265d45` |
| AllChecks | 0 | 88 of 88 across both packets | `13a953056771e391c4da53726884c9435a9ace32f433d02d8caf49b0dc288029` |

The independent checksum pass covered all 31 top-level Lean module and check files in the packet directory. The 16 first-packet modules and their Checks file matched all 17 SHA-256 hashes in the frozen summary. The twelve second-packet modules and the two aggregate check files matched all 14 of their individual strict-build SHA-256 values. Each of those 14 records had exit zero and reported unchanged input. This includes the coalescing-root consumer, the signal-rescaling coefficient and cutoff, the chart-localization proof at every angular order, and their combined normalized-family consumer.

The second packet’s standalone proofs and recursive axiom closures have passed. These receipts establish the local checked declarations. The explicit Lake targets, publication comparison and remote readback are recorded separately by the coordinator.
