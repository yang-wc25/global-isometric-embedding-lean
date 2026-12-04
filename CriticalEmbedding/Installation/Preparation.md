# I04 continuation: one prepared graph and actual H5/H6 leaves

This increment contains 87 proved theorems in 17 isolated modules, with 30
data declarations queried separately. The explicit check target is
`PreparationChecks.lean`. It does not change the public import root, Lake
configuration, or unfrozen shared DAG. The complete Theorem 1 is still open.

The source baseline is `f4df7a0906e9ad65e3eaf9b00fa2869b379adcef`. The
previous 84-theorem packet at that commit has now had all 122 changed files
read back in full, followed by 25 strict source compilations and two actual
Lake builds. All 27 commands exited zero; the explicit I04 build had 3914
jobs, and the default build had 2608. Its complete receipt is
`logs/i04-postpublication-validation.json`; the raw log SHA256 is
`55049837e7d2a76a425ac18a044d1e7705e25f3eefd80208db8a730b4bee06e6`.
Those are completed checks of the earlier packet, not checks of Theorem 1.

All TeX references below use paper commit
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`, in
`papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`.

## One geometry before the installation data

`exists_initialGraph_for_fourPartDebit` in `FourPartInitialGraph` proves
the following order of choices, using the independently prescribed metric:

1. From `g`, choose the actual height embedding `b`, positive `δ`, the
   reserved metric `g′`, the original height margins `cb,db`, a genuine
   finite physical chart cover, a chart choice at every point, a positive
   whole-ball radius, and common first-jet constants `B,a`.
2. Only then quantify over all five finite-data index types and the actual
   four-part scalar data `D`. Its smoothness means smoothness of the named
   scalar functions, not an assumption about the final metric estimate.
3. Construct a positive relative bound `L` for `D.family A` in that same
   `g′`, before the horizontal approximation, amplitude and radius.
4. Given one horizontal C¹ realization and its H2 approximation contract,
   obtain an amplitude threshold and shrink it to enforce
   `L * A^2 ≤ 1/4`. This inequality is no longer an additional input to the
   new theorem. One explicit threshold is
   `min A₀ (min 1 (1/(4*(L+1))))`.
5. For the chosen `A`, fixed positive `μ`, and tolerance `ε`, choose one
   H2 precision `η` and one smooth `u`. The actual map is
   `F = initialCriticalGraph hn δ u b` in the exact critical dimension.
6. After that same `F`, quantify over every finite grade `J` and choose a
   common positive base radius. Every smaller base radius, every positive
   ratio at most one, every material point and every point of its closed
   native unit ball use this same `F`, `g`, `g′`, `D.family A` and chart choice.

The conclusions retain smoothness, embedding, injective differential,
original height margins, the full original-metric bilinear residual, both
strict bounds by `ηg′` and `ηg`, and all requested native residual jets.
No nonempty, connected, orientable or parallelizable hypothesis was added.
The coordinate inventory hypothesis `7 ≤ n` is not the absolute threshold
of the main theorem.

The strengthened order in step 2 was checked after an independent review:
the first version stated the result for a previously supplied `D`, although
its proof already chose the geometry from `g` alone. The final source moves
the types and `D` behind all the geometric constants. Both actual versions'
compiler records are retained; only the final source hash is in the manifest.

## Coupled shape and position scales

For `s = Rτ` and stage slope `Aτ`, the physical normalization is `A/R`.
`InitialShapeRadius`, `InitialShapeScale` and `InitialPositionScale` use the
actual inverse chart and actual normal projection of `dF`, not a substitute
frame or a modeled second fundamental form. They prove the exact identities

\[
 \frac{\|D_y^j\mathrm{II}_{\mathrm{native},s}(y)\|}{A\tau}
 =\frac{s^j\|D^j\mathrm{II}_{\mathrm{chart}}(c+sy)\|}{A/R},
 \qquad
 \frac{\|D_y^{j+2}F_{\mathrm{native},s}(y)\|}{A\tau}
 =\frac{s^j\|D^{j+2}(F\circ e^{-1})(c+sy)\|}{A/R}.
\]

The identities hold for every positive ratio. The restriction `τ ≤ 1` is
used for a uniform upper bound; no positive lower bound on `τ` is imposed.
When comparing the estimate at `Rτ` with that at `R`, both sides observe the
same physical point `z=c+Rτy`. The proof recenters the larger-scale estimate
at `z` and evaluates it at zero.

`UniformInitialShape` combines these estimates with the same H2 graph from
`UniformInitialNativeBalls`. It keeps the initial slow metric discrepancy
divided by the fixed, previously chosen `μ²`. Its zero-order part was paid
by H2, and cannot be made small solely by shrinking the coordinate radius.
In particular, the statement does not replace that fixed `μ²` by every
smaller `(Aτ)²`.

Independent consumers use an empty finite chart menu and an actually empty
manifold. They retain positive radii, and the selected cover of an empty
source is itself empty. No hidden nonempty index choice was used.

## Actual tangent lift and complete metric remainder

`TangentLift` uses the published `freeGramRightInverse` on the actual first
jet and the Riesz vector of the actual covector. Its output lies in the old
tangent range, pairs correctly with every old tangent vector, and satisfies
`‖Jξ‖ ≤ ‖ξ‖/a` on the common first-jet class. Its finite-jet price is selected
before the actual field and defect scale.

`TangentPrimitive` constructs `Y = sin θ · Jp` from the same old map `P`.
The exact mixed strain is the fast tensor

\[
 \cos\theta\,(d\theta\otimes p+p\otimes d\theta)
\]

plus the slow term, on two slots `v,w`,

\[
 \sin\theta\big((Dp[v])(w)+(Dp[w])(v)\big)
       -2\langle D^2P(v,w),Y\rangle.
\]

The Hessian contraction only uses its projection to the old tangent range.
It does not vanish because the old normal second fundamental form is small.
An independent real example `P(x)=exp x`, constant covector `dx` and
`θ=π/2` gives mixed strain exactly `−2` at zero.

`InitialTangentBounds` uses the full graph `P+μZ+μ²Y`. After dividing its
increment relative to `P+μZ` by `μ²`, it keeps the two ordered products of
`DZ` and `DY` with coefficient `μ`, and the self-Gram of `DY` with coefficient
`μ²`, as well as the fast and slow old-graph strain. This identity and the
pointwise remainder bound hold for every `μ>0`. For `Z=Y`, the quadratic
contribution is exactly `(2μ+μ²)γ(Y)`.

`TangentGramJets` bounds the full operator-valued remainder through every
prescribed native grade. Its simplified `O(μ)` bound explicitly uses
`0<μ≤1`. `TangentProfileBudget` produces the required `C^(J+1)` budget of
the real `Y` from the actual old-graph and covector jets and the actual
physical phase, rather than taking the final correction's budget as input.

`NativeTangentConnection` then consumes the actual initial graph's coupled
position bounds. For the rescaled physical covector `p(c+Rτy)` it obtains

\[
 |\mathrm{slowStrain}(v,w)|
 \le 2\tau\left(R\|Dp(c+R\tau y)\|
        +A\varepsilon\|p(c+R\tau y)\|/a\right).
\]

This is an initial-graph, zero-order strain estimate. It does not claim the
corresponding finite-grade estimate on every later oscillating old graph.

## Full native phases and genuine formal means

`NativePhaseJets` uses the uncentered phase
`θ_s(y)=φ(c+sy)/s`. Its positive derivatives are exactly
`D^(k+1) θ_s = s^k D^(k+1) φ(c+sy)`. The zero-order angle may be unbounded.
For any smooth periodic profile, compactness of its periodic derivative
ranges and a composition estimate give one finite-grade bound independent
of the angle shift and all `0<s≤1`.

`NativeCharacterJets` evaluates genuine integer rows on
`AddCircle (2*π)`. All rows read the same physical slow map. The common
derivative bound precedes all mode shifts, the common torus origin, center
and radius. Equal, opposite and zero rows are retained, as are distinct
labels carrying equal rows.

`FourierMeanDebit` constructs the complete trigonometric Gram polynomial
with finitely supported coefficients, proves that its evaluation equals
the actual bilinear Gram, and extracts its cosine zero coefficient. The
general formula keeps every equal-row and opposite-row ordered pair.
Only its diagonal corollary assumes distinct rows without opposite pairs.
Its four-mode primitive has actual second derivative equal to the given
acceleration and actual velocity energy

\[
 \frac12\sum_{a=1}^2
       \frac{\|A_a\|^2+\|B_a\|^2}{a^2}.
\]

The same-axis theorem first sums all site cutoffs and then squares that
sum. Its independent two-slot consumer, with overlapping site values `1,2`
and slot values `2,3`, gives debit `27`. Another consumer has constant
physical angle and physical value zero but formal mean `1/2`: no physical
equidistribution or orbit average is used as a premise.

## The H5 tensor before H2, and one ordinary H6 step

`SlowDebit` constructs the real tensor `Σ cᵢ dφᵢ⊗dφᵢ` on the original
tangent fibers. Its smoothness is proved in the existing Hom bundle.
Compactness applied to the tensor and its negative gives a positive
relative absolute bound in the caller's actual metric. Signed weights and
repeated potentials are permitted.

`FourPartDebit` constructs the ordinary, pulse, residual and master H5
summands from their actual scalar functions. A master axis uses
`z_i=Σχ_σ`, and the third primary is the actual sum `u_l+v_l`. The resulting
`D.family A = A² · D.base` is smooth and has one relative `L A²` price.
That `L` is for this fixed `D`; it is not asserted to be common to an
arbitrarily varying family of slow data. Identifying the supplied pulse
energy with a genuine smooth pulse average remains a separate obligation.
The pulse is not assumed to have finite Fourier support.

For TeX 2034–2041 and 2150–2176, `NativeCircleStage` constructs the actual
native displacement `Z=−μa(e cos θ+p sin θ)` and proves its full velocity
and metric identities using the same old `P` and actual old normal pair.
The error retains the old projected Hessian paired with both unused normal
units and all three slow derivatives (amplitude and two frame vectors).
With genuine preceding-scale first-derivative bounds it obtains the
pointwise estimate

\[
 |\gamma(P+Z)-\gamma(P)-\mu^2a^2(d\theta)^2|
 \le \mu^2 K(e_{\rm old}+s/r_{\rm prev}),\quad
 S=R+2R^2,\quad K=4R+2R^2S+S^2.
\]

This allows zero material phase differential and even `μ=0`. It is the
pointwise metric leaf, not the simultaneous finite-grade shape-and-metric
conclusion of the complete H6 stage.

## Exact reused sources and local build evidence

The existing external pins are unchanged: Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679` (Apache-2.0), and the published
parallelizable export `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` (no root
LICENSE at the pin; component licenses and THIRD_PARTY notices are recorded
in `Reuse.md`). No parallelizable endpoint theorem is imported as a solution
of the present global target.

| Actual reuse | Exact source blob | Evidence and interface |
|---|---|---|
| Export `freeGramRightInverse`, its specification and smoothness | `4f3af343033c50dd3842b36ab7a6a6f731c8972b` | `logs/tangent-lift-proof.log`; acts on the true injective Euclidean first jet and Riesz covector. |
| Export `actual_freeGramRightInverse_slow_jets` | `a39da6d5fbd719f0a4c4ba13d1e5e4834e28fdcb` | Same log; common finite jets on the actual compact first-jet class. |
| Export `iteratedFDeriv_centered_rescaling` | `6f2ee96b8c6a3aa290261c6144e87381f7d87e6f` | `logs/native-phase-jets-proof.log`; exact positive-order change of variables. |
| Mathlib `Function.Periodic.compact_of_continuous` | `0193e983030ef37e427a8e6cd9393e2ba504f923` | `Topology/Instances/Real/Lemmas.lean`; periodic derivative ranges, not bounded raw angles. |
| Mathlib `norm_iteratedFDerivWithin_comp_le` | `adac59ccb38760300d506eba9cd68b9e6b9ee483` | `Analysis/Calculus/ContDiff/Bounds.lean`; actual open-domain derivative composition. |
| Same-repository `physicalIntegerCharacter` | `78d455a77596b52515fb2fa95d6d67ffddec5591` | `Coefficients/Continuation/PhysicalCharacterReadings.lean`; genuine period-2π torus and one common physical map. |
| Mathlib `Finsupp.linearCombination_single` | `b2f10b42abe6248a281a8479a270c323730b38d6` | `LinearAlgebra/Finsupp/LinearCombination.lean`; formal Fourier evaluation. |
| Mathlib `Finsupp.lsum_single` | `7202a99b4cb0898079bf868a6a2e12d80b62abb9` | `LinearAlgebra/Finsupp/LSum.lean`; zero coefficient and complete Gram polynomial. |

`logs/fourier-mean-debit-proof.log` also records why the existing
`Stress.fourHarmonicColumn_hasDerivAt` and the export's `PlanarOrbitFourier`
do not supply the missing formal zero-character identity. The latter was
compared, not imported or copied. Exact same-repository and external
definitions used by the other modules appear in their imports and raw
compiler receipts. Every listed new producer has been actually compiled;
the explicit batch verifies the combined import and axiom closure again.

## First open producers and the next actual proofs

The first unresolved source-order installation implication remains TeX
1971–1993: one smooth jointly elected section on the actual material,
pulse and torus parameter space must simultaneously provide the held data,
fixed energies, masks, buffered full-strength donors, all-mark rank,
signed ordinary windows, angular derivative tests and both physical weak
speed floors. The shared carrier is not frozen, and no checked Lean
declaration currently supplies this whole section. Separate witnesses
cannot be substituted for it.

On the initial graph route, the exact remaining input is a producer of

```lean
∃ f : M → E (2*n-1),
  Reference.Draft.c1Realizes g' f ∧
  Reference.Draft.approximationContract g' f
```

for the same actual reserved `g′`, with the intended absolute dimension
range. The new theorem constructs neither this producer nor a replacement
hypothesis for the final target. `FourPartData` still has to be produced by
the joint geometric election and identified with all physical means.

The finite-grade ordinary row, velocity and full Gram estimates are being
proved in separate new files. The pulse construction and its full H6
shape estimate, complete terminal H7, one actual global finite stage list,
uniform prepared atlas, and the complete signed moving-window record
remain open. In particular no absolute `n₀`, final isometric embedding, or
axiom query for a proved Theorem 1 is claimed by this packet.

## Reproduction and receipts

The final prepublication batch actually completed all 20 commands with exit 0:
the explicit target (4095 jobs), all 18 strict source recompilations, and the
unchanged default target (2608 jobs). All 117 queried declarations have only
the three standard axioms listed below. Source blobs before and after each
recompilation equal the manifest. The receipt is
`logs/preparation-prepublication-validation.json`; the raw log SHA-256 is
`fa9edf86e380b812b8c5755d209d9b8c8062bc0ec588d0e0948212c3af8d8baf`.

Independent consumers additionally instantiate the strengthened graph theorem
on an explicitly constructed empty 7-dimensional model manifold, including
its horizontal realization and approximation contract, with two different
menus after the same reserve. A nonempty-compatible test constructs the
actual phase `T ∘ b` and an index type depending on the already chosen δ.
The corresponding logs are `four-part-initial-graph-empty-audit.log` and
`four-part-initial-graph-height-audit.log`; neither supplies general H2.

`PreparationValidation.json` lists all final source blobs, names and counts.
`logs/preparation-combined-axiom-audit.json` checks all 117 new queries
against `propext`, `Classical.choice` and `Quot.sound`. The original failed
and interrupted attempts are retained separately from successful runs.

With the pinned toolchain and packages installed, run from the repository:

```sh
python CriticalEmbedding/Installation/Verification/verify_preparation.py
```

For the shared execution environment, the same script accepts the explicit
`--lake` binary and existing `--packages` override recorded in the raw
command receipts. It builds the explicit preparation target, strictly
recompiles all 18 manifest sources, and finally runs the unchanged default
Lake target. Publication uses an exact expected main SHA and `force=false`;
full remote content/blob readback and postpublication recompilation are
recorded separately after the update actually succeeds.
