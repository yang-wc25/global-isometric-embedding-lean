# Correction #8: full finite-grade transfer and finite polynomial curl

This checkpoint continues commit `5905863e4965a1c71124fc7900d1d6e15b833a0a`.
The earlier 37-theorem manifest records that historical snapshot and is not
rewritten. The current source base was synchronized to actual main
`49ec7818c12d39b8daed48c854fc9d4acdd0cf43`: all 307 intervening changed files
were fetched at that commit and checked against their Git blobs. Before
publication the additional 244 changed files at
`11a446c42aa3e3f0478be46a86e91dfe835e2d30` were synchronized and independently
checked in the same way, followed by Foundations' 46 changed files at
`84fb1f0627186052588e09b84fd6b19a1d57de97`. The final publication-parent
build is recorded separately from the 35-command source verification.
No file
outside `CriticalEmbedding/Correction/` is part of this publication.

The paper remains fixed at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`.
All declaration names below have namespace `CriticalEmbedding.Correction.Phase1`.
The public entry, Lake configuration and root DAG are unchanged.

## Same position and complete residual at finite order

| Module | Proved interface and its actual operands | Fixed TeX |
| --- | --- | --- |
| `NativeMetricBridge` | `nativeVelocityOn_comp_chart`, actual Gram/cross component identities, all finite-order jet identities, and their weighted bounds. Derivatives are of actual positions on an open buffer. A general material chart contributes its actual derivative in both tensor slots. | 2511–2514, 2575–2585 |
| `NativeQuarticTail` | `weighted_nativeQuarticTail_jet_le`, `materialQuarticRemainder_eqOn_tail`, and `materialQuarticRemainder_jet_eq`. The full degree-five through degree-eight remainder is estimated from the four velocity tables. | 3252–3275 |
| `NativeFiniteReturnBounds` | `materialQuartic_velocity_and_comparison_bound` puts exactly the same `W := quarticPosition t A B C D` in a velocity estimate at order `k+2` and the complete comparison-residual estimate at order `k`. | 2597–2614, 3252–3275 |
| `QuarticLowDefectBounds` | `materialQuartic_return_bound_of_four` reduces the low-order input to four actual bilinear defect coefficients when `h=t²`. It does not assume a bound for the desired complete residual. | 3103–3108, 3252–3275 |
| `AffineMaterialJets` | Actual affine source derivatives, centered positive-order jets, and physical-increment jets. `weighted_physical_increment_jet` includes order zero and the exact physical weight. | 2511–2514, 3278–3288; global normalization 3518–3540 |
| `PhysicalHistoryCross` | `weighted_smoothed_history_cross_jet_le` evaluates the actual `W-SbW` and `V`. The whole physical `s⁻² Cross(s Werr,s V)` pulls back to the native cross, including all finite-order derivatives. | 3278–3288 |
| `PhysicalDefectBounds` | `smoothed_iterate_displacement_difference` supplies `F-Fbar=μ(W-SbW)` from the actual iterates. `weighted_updated_physical_defect_jet_le` estimates the true post-update metric defect of the same `sF+sμV`, with the original independently supplied metric. | 3278–3288 |

The low defect consists of these four entire bilinear coefficients:

```
- L A
T - (L B + Gram A)
- (L C + Cross A B)
- (L D + Cross A C + Gram B).
```

The high tail contains every remaining product:

```
t^5 (Cross A D + Cross B C)
  + t^6 (Cross B D + Gram C)
  + t^7 Cross C D + t^8 Gram D.
```

At order `k`, the high-tail price has the explicit factor `2^k` from the
Leibniz sum, and each symmetric cross has its factor two. Coordinate
vectors are held fixed while differentiating the scalar component; the
actual chart differential in a pulled-back tensor still varies with the
base point. The arbitrary-manifold tangent spaces are not assigned an
unjustified global norm or frame.

The physical transfer first proves equality on the entire common open
buffer. Its finite-order estimate then adds the low-frequency discrepancy
price `d`, comparison price `r`, and the derived true-history price
`2 * 2^k * a * b * ‖u‖ * ‖v‖`. The comparison and history use the same
positions and source chart throughout. For closed output buffers, these
derivatives are taken in their open neighborhoods and then restricted.

For `x=a+s y`, the centered order-`j+1` jet has factor `s^j`. The physical
increment `sμ V(s⁻¹(x-a))` has positive-order factor `μ(s⁻¹)^j`.
The all-order weighted identity is

```
(|s| δ)^k ‖D^k [sμ V(s⁻¹(x-a))]‖
  = |sμ| δ^k ‖D^k V(s⁻¹(x-a))‖.
```

These are tensor identities for the actual functions, including the
zero-order physical increment. They do not substitute for the construction
of the installed atlas or for uniform coefficient estimates on that atlas.

The new `Convergence.Smoothing.weighted_bilinear_jet_norm_le` at the latter
main commit reconstructs a complete continuous bilinear jet norm from its
uniform fixed-slot scalar bounds. The Correction scalar-within estimates
can feed it after identifying the same actual continuous bilinear chart
field and using the open-buffer identity between within and unrestricted
derivatives. That identification and uniform atlas aggregation are not
silently supplied by the scalar estimate. The Convergence proof is reused
as an upstream leaf; no copy of it is counted here.

## Actual finite Hermite and curl operators

| Module | Proved content | Fixed TeX |
| --- | --- | --- |
| `OccupationConjugation` | Negative-carrier multipliers, the same diagonal inverse under conjugation, and equality of its actual infinite weighted square sums. | 2708–2709 |
| `PolynomialCurl` | Actual multivariate differential and creation operators, normal ordering with the Kronecker term, Hermitian curl matrix, and `polynomialCurl_trace_formula` with the full trace and `i*m` factor. | 2661–2666, 2681–2686 |
| `GaussianPolynomialRows` | Complex-linear row operators with both `sqrt(2*m)` factors; commuting directional derivatives; actual curl factor and trace formulas; compatibility of the same corrected forcing rows. | 2651–2659, 2681–2708 |
| `HermitePolynomialChecks` | Actual one-variable Hermite differentiation/creation, commutator, finite span, and linear independence. | 2661–2666 |
| `HermiteOccupationSynthesis` | Normalized `H_n/sqrt(n!)`, actual finite synthesis, both ladder identities, and the equivalence between degree at most `D` and synthesis through `D`. | 2661–2666, 2740–2777 |
| `HermiteTensorSpan` | Tensor products span exactly `restrictTotalDegree`; the finite-cutoff and full families are linearly independent. The index type may be empty. | 2661–2666, 2770–2777 |
| `HermiteTensorOperators` | True multivariate partial derivatives, creation, occupation numbers, and the complete shifted curl eigenvalue in coordinates where the actual curl matrix is diagonal. | 2661–2666, 2681–2691 |
| `HermiteFiniteCurlInverse` | A single constructed complex-linear `K:T_D→T_D`; `physicalCurl_finiteDiagonalCurlInverse` proves the actual Gaussian curl composed with `K` equals the identity on the full cutoff space. The same `K` makes the original two corrected rows compatible. | 2681–2708; finite branch 2740–2777 |

The finite inverse requires nonzero shifted eigenvalues only for occupations
of total degree at most its cutoff. It assumes neither the infinite
Diophantine condition on an open patch nor an existing solution to the curl
equation. In zero coordinate dimension its nonresonance hypothesis correctly
fails on the constant vacuum.

Five evaluation lemmas were added to the previously published division and
ladder modules. Those actual definitions are exposed using Lean's module
interface, so downstream files can inspect the intended operators. These
changes were needed by real importing consumers; a definition which can be
reduced only within its defining module does not supply that downstream API.

## Validation and replay

The 17 selected sources contain 81 explicit public theorem queries: 74
new statements and seven previously published statements rechecked after
the operator API was exposed. All 35 commands in
`validation/continuation2-prepublication-49ec7818.log` exited zero: default
build, 17 explicit Lake targets, and 17 independent source checks with
warnings treated as errors. The 81 printed closures use only the standard
three axioms. The source scan, after stripping nested Lean comments,
found no `sorry`, `admit`, custom `axiom`, `unsafe` or `native_decide`.

`continuation2-manifest.json` records the exact source hashes, public axiom
queries and raw receipts for this batch. `CONTINUATION2_AUDIT.md` records the
independent mathematical review. Failed development rounds remain separately
named or explicitly delimited in their logs; they are not counted as proofs.

The pinned runtime is Lean 4.35.0, compiler
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`, and globalEmbedding
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. Existing dependency checkouts and
their caches are reused. No root Lake files were edited.

From the repository root, with the pinned `lake` on `PATH`:

```sh
python CriticalEmbedding/Correction/Phase1/verify_continuation2.py \
  --head <actual-synchronized-or-published-commit> \
  --log CriticalEmbedding/Correction/Phase1/validation/continuation2-replay.log
```

The script first runs default `lake build`, then every named module as an
explicit Lake target, then each source with `lake env lean -j 1
-DwarningAsError=true`. It records source hashes before and after each
command and checks every explicit axiom query against the standard set
`{propext, Classical.choice, Quot.sound}`. After publication the same script
with `--skip-targets` rechecks every published source and default build.

## First unclosed inference and continued work

Q04 still lacks the producer at TeX 2597–2614 and 3103–3275: starting from
the original independently prescribed tensor, construct actual global
`A, B=Y+P, C=Z+R, D=U` on the installed manifold, with their placement
bounds, velocity tables through all required orders, and the four low
defect estimates on one common physical atlas. Their constants and scale
losses must obey the stated order of choices. The final loss allowance
`1/40` is a total price for each complete term, including both factors of a
product; it is not available separately to each factor. Uniformity across
all points, charts and lower orders, together with the position supremum,
is still needed to obtain the manuscript's norm estimate. No completed
full-residual estimate was added as a substitute hypothesis.

The current finite curl inverse is in diagonal curl coordinates. The next
finite algebraic gap is the correctly intertwined complex unitary change
of occupation representation. Substituting complex coordinates into real
physical `Y` does not prove it. Gaussian orthogonality, completeness, the
Schwartz identification and the required uniform smooth parameter bounds
also remain open. The finite algebraic branch and the physical estimate
branch continue independently of these missing analytic identifications.

The default public entry still imports the target proposition, not a proof
of it. Fixed Theorem 1 remains unproved: an absolute integer threshold
before `M,g`, every closed smooth manifold including empty, disconnected
and nonorientable ones, independently specified positive smooth `g`, and
one smooth embedding into exactly `R^(n(n+1)/2)`. This checkpoint does not
weaken those quantifiers or declare the global task complete.
