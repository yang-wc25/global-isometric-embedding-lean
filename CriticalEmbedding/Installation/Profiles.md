# Actual profiles, prescribed-metric debits, and ordinary physical stages

This is the next isolated proof packet of window **#7/10**, based on main
`63b9bea3214627f7e748c430a89ce6a1db8ee07d`. It extends the already published
`Preparation.md`; it does not replace the original ledger. The fixed paper
is `60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
`papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`.
Primary source range: 1968–2507, with the actual numerical election at
1157–1185 retained as a dependency.

The packet contains **137 public proved theorems**, in 23 producer modules,
and **63 queried data declarations**, including five named typeclass
instances in `TerminalHaar`. `ProfileChecks.lean` is the 24th source.
All 200 declarations have already passed the combined axiom query with
only `propext`, `Classical.choice`, and `Quot.sound` (or no axioms).
The full prepublication batch actually completed all 26 commands with exit 0:
explicit Lake target (4122 jobs), all 24 strict source recompilations, and
the unchanged default target (2608 jobs). The public import root, Lake configuration, and shared
DAG are unchanged. **Theorem 1 remains unproved.**

## The same original metric, reserve, debit, and initial map

`TerminalFourierData.exists_initialGraph_for_terminal_means` consumes the
geometry-before-data result of the preceding packet. The order remains:

1. The independently prescribed smooth positive original metric `g` fixes
   the same height embedding `b`, height coefficient `δ`, reserved metric
   `g′`, physical chart cover, ellipticity bounds and uniform initial margins.
2. The subsequent finite index types, slow integer readings, actual Fourier
   acceleration coefficients, cutoffs, masks and pulse input are selected.
   `TerminalFourierData.install` replaces the terminal phase and energy
   placeholders with the actual values from that single data set.
3. A price relative to that same `g′` is obtained before the amplitude.
   The positive amplitude threshold pays the full four-part debit.
4. The explicit horizontal H2 realization and approximation contract are
   then used once to choose `η,u,F`. The same actual initial embedding `F`
   satisfies all finite-grade initial radius statements and the strict
   prescribed-metric errors. It is not reselected for a grade or a profile.

`PreservesEnergy` permits later changes of the residual cosine/sine
coefficients with the same weighted energy. The theorem's quantifiers put
these changes after `η,u,F`, and its error conclusion retains the original
map. Smoothness of discarded placeholder fields is not required.

`PulseDebit.withPulseEnergy` additionally replaces the pulse energy by

```lean
fun x => PulseCompanion.energy τ (fun θ => K (x, θ))
```

from the same actual joint pulse. The theorem
`PulseDebit.smoothInputs_from_joint_pulse` proves the energy regularity field
required by `TerminalFourierData.SmoothInputs`; its hypotheses list the
surviving ordinary, pulse amplitude/phase, mask, cutoff and Fourier
regularity. It has no hypothesis asserting regularity of the discarded
energy placeholder. The pulse replacement commutes with terminal
installation. `withPulseEnergy_isometry` proves equality of the entire
resulting data, not merely equality of one error estimate.

The exact general nonempty-manifold input still lacking is:

```lean
∃ f : M → E (2*n-1),
  Reference.Draft.c1Realizes g' f ∧
  Reference.Draft.approximationContract g' f
```

The new lemmas do not produce this input. An instance on an empty manifold
was already checked in the preceding packet; that does not discharge this
producer for arbitrary nonempty closed manifolds. The height producer is
available from `Reference.Draft.heightExists_of_compact`, as recorded in
the preceding packet.

## Terminal profiles and the actual zero character

**TeX 1979–1993, 2067–2097.** The same real map `T.slow` supplies all
integer characters at the physical reading `Ψ(x)/s`. The material
covectors are derivatives of the actual scalar readings. Coefficient
vectors may live in different inner product fibres at different points.

| Module | Proved connection |
|---|---|
| `FourPartMean` | Actual leading master/residual velocities, complete two-slot Gram polynomials, and both terminal pieces of the same installed four-part tensor. |
| `FourPartMeanInitialGraph` | Smooth installed inputs, formal mean value, energy-preserving variations, and the same initial global graph and original `g/g′` errors. |
| `TerminalHaar` | Formal zero coefficient equals the normalized Haar integral on the genuine period-`2π` torus; physical quotient-angle evaluation equals real evaluation at `Ψ(x)/s`. |

The master amplitude on one axis is the complete sum of site cutoffs
before squaring. Its cross terms are retained. Zero code coefficients are
removed only from that axis's active label set. Different axes may reuse
integer rows. The full residual mean keeps every ordered equal/opposite
pair until the elected separation hypothesis is applied. Cross-axis
orthogonality with the other master axes and the weak normal is still a
condition to be supplied by the actual joint installation.

For a finite coefficient pair `p`, `TerminalHaar.torusPolynomial_integral`
has the precise form

```lean
(∫ θ, TerminalHaar.torusPolynomial p θ ∂TerminalHaar.torusHaar P)
  = formalTrigMean p
```

The half-period shift is chosen from a nonzero integer row, so primitive
integer rows are not required. This integrates over the angular torus,
not over material points. The paper itself defines mean as formal zero
character extraction; Haar identification strengthens that finite
interpretation and is not a claim of a defect in the paper.

Independent consumers use the nonlinear slow map `(x₀²,x₁²+1)`, the
nonprimitive row `(2,0)`, repeated groups on distinct axes, and equal and
opposite rows. The two-slot outputs contain respectively
`(p+q)(r+s)/2` and `(p-q)(r-s)/2`. The old global graph remains the same
after an energy-preserving cosine/sine exchange.

## Separation from the same actual numerical election

**Global dependency: TeX 1157–1185; local use: 2088–2091.**

`ElectedHarmonics.oldRows_independent` consumes the actual
`ElectedOldRowTests.fullMinor`. The row set is
`Fin (2*n) ⊕ Fin (2*n)` and its register is `Fin (n/20)`. At `n ≥ 40`,
every pair of distinct rows is independent, giving uniqueness of all
nonzero signed integer harmonics. This includes orders one and two but
does not arbitrarily truncate their proof. The proof retains the original
integer matrix, scales, named template equations and shift tests in
`with_common_election`.

An arbitrary feasible window `W` does not by itself imply separation of
master primaries. `MasterSeparationWindow` proves the missing refinement
on the actual graph of the named-row template. For distinct elementary
slots on a given active axis, its genuine real coordinate linear forms
have nonzero sum/difference walls. Removing these finitely many walls
from the open template slice leaves a nonempty open `W′ ⊆ W`.
`elect_separated_rows` then invokes the same actual
`commonNumericalElection` once, preserving the original window, templates,
old-row tests and directed shifts while obtaining `RowSeparation`.

The two actual family registers have width `(n/20)/5` and are embedded in
the same `Fin (n/20)` torus. At `n ≥ 100` there is a coordinate on which to
test the real linear forms. The canonical public/private elementary-slot
construction has an explicitly proved public-slot injection. These
numbers are local interface thresholds, **not** a proof of the target's
absolute `n₀`.

The consumer actually elects at `n=100`: two width-one family registers
inside the common five-coordinate torus, four public groups, private
slots, and all 400 old rows. Its initial real master rows are all zero;
the open-window refinement, rather than an assumed separated seed,
produces separation. A separate consumer proves that binding `u=v` to
one elementary slot makes the wall identically zero. The remaining
layout obligation is to connect the paper's entire support/code menu and
geometric feasible seed to these actual slots and family assignments.

## Real one-spare profiles and uniform numerical margins

**TeX 2043–2065.** `PulseWindows.profile` constructs, for every `m : ℕ`,
actual scalar profiles indexed by `Fin m`. The construction uses smooth
flat transition windows at separated positive and negative locations of
`3*(m+1)*sin θ`. Each profile is smooth, period `2π`, changes sign under a
half-period shift, has normalized mean zero, is nonzero, and has strictly
positive mean square. Their topological supports are pairwise disjoint.
The empty family is allowed.

`PulseWindowAcceleration.acceleration` is the literal paper expression

\[
K=p+\sum_j\omega_j\left(-\frac{a_j^2}{d_j}p+a_jv_j\right),
\qquad d_j=\operatorname{periodMean}(a_j^2)>0.
\]

Only an active nonzero-weight `v_j` must be a unit orthogonal to `p`.
The theorem does not choose a global weak-normal unit. At an angle there
is at most one active window, giving an exact single-window expression.
It proves smoothness in the angle, genuine period mean zero when the
weights sum to one, and exclusion of the entire nonpositive `p` ray.

`PulseWindowReserve.exists_uniform_reserves` chooses positive `c,B,η`
**before** the inner product space, marked material fibre, weights,
normal units and angle. The weights need only have absolute value at most
one for this estimate. Its explicit choices are

\[
C=\sum_j d_j^{-1},\quad c=(1+C)^{-1},\quad B=2+C,
\quad \eta=\frac{c^2}{2B^2}.
\]

For the same actual acceleration it proves simultaneously

\[
\forall t\le0:\ c\le\|K-tp\|,\qquad
\|K\|\le B,\qquad
\eta\le1+\frac{\langle p,K\rangle}{\|K\|}.
\]

The final inequality uses the distance estimate at `t=-‖K‖`, together
with the actual upper norm bound. It is not obtained by assuming an
already uniform pointwise floor. A fresh consumer uses two actual
windows in `ℝ²`, opposite weak units, and all weights `(λ,1-λ)` for
`λ∈[0,1]`, including both endpoints, with one triple `c,B,η` for all
weights and angular values.

## Literal primitives, slow energy, and actual frame transport

`PulsePrimitive` starts with the genuine weighted integral

\[
L_T f(\theta)=T\int_0^1 t\,f(Tt+\theta)\,dt,
\qquad \langle f\rangle_T=\int_0^1 f(Tt)\,dt.
\]

For continuous period-`T` inputs, `T≠0`, it proves
`(L_T f)'=f-⟨f⟩_T`. For a zero-mean input, `U=L_T(L_T f)` has the same
period, zero mean, `U′=L_T f`, and `U″=f`. Smooth input gives smooth
primitives. Both factors of `T` are retained in the twice primitive.
No Fourier expansion and no supplied antiderivative are used.

`PulseCompanion` defines the same actual speed and its energy, then

\[
H=-\frac{a^2}{2}L_T\bigl(|U'|^2-\langle|U'|^2\rangle_T\bigr).
\]

The derivative equation `2H′=-a²(|U′|²-energy)` and the two-slot leading
Gram cancellation are proved from this integral. `PulseDebit` identifies
that purchased term with the literal pulse summand of its updated
four-part data. This is a statement about actual derivatives of the
primitive, not an arbitrary scalar carrying the name energy.

`PulseParameter` and `PulseEnergy` prove joint smoothness on the actual
material manifold times the angle, smooth energy on the material
manifold, and smooth evaluation at any actual smooth material phase.
They use the existing product chart structure, even when the material
manifold is not parallelizable. No bound on the raw angular value is
required. The input is one given jointly smooth acceleration; gluing
the local weak-unit inputs into that global joint object remains part of
the joint-election/installation obligation.

`PulseTransport` proves that the same fibre isometry commutes with both
actual primitives and preserves the speed energy, scalar companion and
two-slot Gram. `PulseNativeTransport.native_polar_preserves_pulse`
instantiates it with the normal polar determined by two actual maps,
one actual maximal chart and the actual projection gap. Only a fibre
inclusion at the marked point is needed.

Independent consumers check `K(θ)=sin(sin θ)` at period `2π`, prove its
mean zero and strictly positive speed energy, verify both derivatives
with the physical scale factors, and test two different slots `(2,-3)`.
A further consumer uses the jointly varying profile
`(1+ℓ(x)²)*sin θ` and phase `ℓ(x)²+7`. It proves smooth installed inputs
with an arbitrary discarded energy function, equality of installed data
for two such placeholders, and equality under the actual reflection
isometry. These are recorded in `logs/pulse-primitive-audit-nonlinear.log`
and `logs/pulse-data-consumer-r1.log`.

## Ordinary physical H6 estimates and their present limit

**TeX 2151–2178.** The existing actual circle position is used throughout.
The new finite-grade chain is
`NativeCircleRowJets` → `NativeCircleJets` → `NativeCircleTensor` →
`NativePhysicalCircleJets`.

It bounds the actual full bilinear tensor

\[
\gamma(P+Z)-\gamma(P)-\mu^2a^2\,d\theta\otimes d\theta
\]

and every spatial derivative through an arbitrary finite `J`, in its
true operator norm, by `μ² C(eOld+s/rPrev)`. The constant is chosen before
the old graph, normal pair, scales and signed `μ`, after fixing the phase,
compact physical block, grade and raw coefficient budget. The phase is
literally `φ(c+s*y)/s`. The estimate retains both ordered mixed Grams,
the slow velocity self-Gram, and the old normal strain. It allows a
stationary material phase and signed or zero `μ` in the metric estimate.
Actual old-row budgets and the unused normal pair are explicit inputs.

`NativeCircleAcceleration` gives the actual two-derivative formula. Its
principal radial term is `μ*a*dθ(v)*dθ(w)*Rrad`; all four angular slow
terms and both ordered product Hessian terms are retained.
`nativePhase_hessian` proves the actual factor `s*D²φ`.
`NativeCircleAccelerationCost` derives the slow Hessian estimate
`|μ|*(10 U³+8 U²)*t` from raw value/first/second derivative bounds.

`NativeCircleLeakage` uses the original physical tangential coordinate
Hessian with `rPrev*‖oldTangential‖≤H`. Its new normal projection, divided
by `L*`, costs `(3/b)*R*H*(s/rPrev)`. The old full raw Hessian is never
declared to be `O(μ)`.

`NativeCircleShapeStep.physical_radial_shape_step` then proves, at grade
zero and for the same real `G=P+Z`, the estimate against the actual normal
polar of the old model plus the new radial term:

\[
\frac{\|II_G-\operatorname{polar}(M+B_{rad})\|}{\mu}
\le \frac3b RHt+e_{old}+(10U^3+8U^2)t
  +\frac4b R(A+2U^4)\mu.
\]

Here `μ>0`, the stated ellipticity/projection hypotheses, old-model bound
and genuine old unused normals are retained. This does not assert the
complete finite-grade shape recurrence. Independent consumers include
a true nonzero radial principal term, a stationary phase with nonzero
Hessian, and distinct metric slots where deleting either ordered mixed
term would change the result.

## Exact reused declarations and revisions

External pins remain unchanged. Mathlib is
`56a005855ea17e0b0958f73ec801ae140b0a1679`, Apache-2.0. The parallelizable
export is `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`; it has no root
LICENSE at this pin, and the previously recorded component/THIRD_PARTY
license boundaries remain applicable. Its parallelizable endpoint is
not used as a substitute for the global critical-dimension target.

| Actual reuse | Exact source blob | Interface and actual evidence |
|---|---|---|
| `planarPeriodicPrimitive_hasDerivAt`, `planarPeriodicPrimitive_average_zero` | `33efc7eb21f4481a24f93f6de1bc74cc7984af56` | Pinned export `PlanarOrbitPrimitive`; continuous Banach-valued period-one input and literal integral. Actually compiled in `pulse-primitive-r1.log`. |
| `contDiffOn_compact_parameter_integral` | `00041e55b5f1b47e4ccc1b8c05efe9d97ec3ab8c` | Pinned export `MatrixSmoothCompactParameterIntegral`; actual finite/infinite-grade normed parameter integral. Same actual build log. |
| `contMDiff_compact_parameter_integral` | `f328f16487e368f9fe1883da33227a01cb7d9db1` | Pinned export `MatrixManifoldCompactParameterIntegral`; actual manifold charts, same build and the pulse parameter/energy consumers. |
| `LinearIsometry.intervalIntegral_comp_comm` | `19593e8be9597a78d5679bfc2d13c222abbd74d2` | Mathlib `IntervalIntegral/Basic`; full primitive transport, not only norms at one angle. |
| `Real.expNegInvGlue` and smoothness | `e4e83840422098d39f2666790b5c982f97f40f4e` | Mathlib `SmoothTransition`; actual disjoint angular windows, strict source and fresh consumer logs. |
| Actual `commonNumericalElection` | `96336fab3d17cac216b4a51202dea94411fd9870` | Same repository `Coefficients/Continuation/CommonNumericalElection.lean`; exact open window, named templates, old integer rows and shifts. |
| `bilinear_jet_coefficient` | Same-repository source in `Convergence/Smoothing/TensorJetEvaluation.lean` | Exchanges actual spatial differentiation with two fixed tangent slots, followed by three genuine operator-norm estimates. |

Other high-fan-out reused declarations are imported by name in each
producer and retain the preceding packet's pins: the real Gram inverse,
actual chart rescaling, actual normal polar, and true first-jet projection
estimates. Earlier local critical-dimension/SphereEversion searches and
their found/missing results remain in the original reuse ledger; this
increment does not invent new reuse from those libraries.

## Remaining first open nodes

The source-order first open installation implication is still **TeX
1971–1993**: one elected smooth joint section must simultaneously supply
the held/pulse/terminal data, genuine local normal geometry and gluing,
buffered donors, all-mark rank, signed windows, complete angular tests
and both physical weak-speed floors. The numerical separation leaves and
pulse profiles remove specific sub-obligations, not that whole producer.

The full arbitrary-manifold horizontal H2 producer displayed above is
also missing. Further installation steps still require the full finite-
grade ordinary shape recurrence, the complete actual pulse map with its
old dual-tangent companion and finite-grade shape/metric remainders,
the full terminal H7 estimate, and one globally coherent finite stage
list with the complete signed moving-window record. The shared public
carriers and DAG remain unfrozen. No new assumption or custom axiom was
added to stand in for any of these producers.

## Reproduction and publication receipts

`ProfileValidation.json` records exact source blobs, all 200 queried
names, and the distinction between theorems and data. The combined
closure receipt is `logs/profile-combined-axiom-audit.json`, with raw log
SHA-256 `59d33ade786eb12dc01ca3ef794a21e5a2c7a2c3bb37f086801e4de019d90891`.
Original failed compiler attempts are retained as failures; they are
not counted as successful proofs.

With the pinned dependencies installed, run from the repository root:

```sh
python CriticalEmbedding/Installation/Verification/verify_profiles.py
```

The successful full prepublication raw log has SHA-256
`77982249be6e77f7037ae9a7ba96541b875d75e68a02f8e9bff82e3e313bf814`;
`logs/profile-prepublication-validation.json` checks every source blob
before/after compilation against the manifest and every one of the 200 queries.

The actual environment supplies the pinned `--lake` and `--packages`
arguments recorded in the log. The complete batch runs the explicit
ProfileChecks Lake target, 24 strict source recompilations, and the
unchanged default Lake target: 26 commands. The unchanged default root
still contains a target proposition, not a proof of Theorem 1.

Publication will use the then-current actual main as `expected_sha`, with
`force=false`. Full per-file remote text/blob readback and the same actual
postpublication recompilation are recorded only after they occur. The
previous packet's 113-file readback and 20 successful postpublication
commands are archived in `logs/preparation-published-readback.json` and
`logs/preparation-postpublication*`.
