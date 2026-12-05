# CP21: the adjoint of the actual Hölder multiplication operator

This single-node plan is frozen before implementation. The source baseline is
main 76c54a399448c57ae01f35382b5da9eb8a97722d. All 336 Issue 1 comments through
7444286032 were reviewed. The intervening 191-path B08/B10 comparison changes
no shared root, dependency pin, existing B03 source or target dependency.
Thirty-three nonhistorical files were synchronized with exact published Git
blobs. All three B03 agents independently checked reuse and ownership.

## Exact single public signature

Only CompactParametrix/LpMultiplierAdjoint.lean will produce a theorem:

    theorem adjoint_holderL_mul {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
        (μ : MeasureTheory.Measure α) (f : MeasureTheory.Lp 𝕜 ∞ μ) :
        (((ContinuousLinearMap.mul 𝕜 𝕜).holderL μ ∞ 2 2) f).adjoint =
          ((ContinuousLinearMap.mul 𝕜 𝕜).holderL μ ∞ 2 2) (star f)

The namespace is CriticalEmbedding.CompactParametrix. This is one theorem,
zero new multiplier definitions, and no alternative Lp construction.
The actual bounded operator is literally Mathlib's holderL, matching B04's
sphereSymbolMultiplier definition before its continuous-symbol composition.
No finite-measure, sigma-finite, probability, nonzero-measure, topology,
nonempty-space, boundedness-certificate or candidate-adjoint premise is added.
The RCLike scalar supplies its genuine inner product and completeness.

## Reuse and proof graph

Pinned Mathlib remains 56a005855ea17e0b0958f73ec801ae140b0a1679 with Lean 4.35.0.

- Analysis.Normed.Operator.Mul supplies the actual scalar multiplication CLM.
- MeasureTheory.Function.Holder supplies holderL and coeFn_holder.
- MeasureTheory.Function.LpSpace.Basic supplies Lp.coeFn_star.
- MeasureTheory.Function.L2Space supplies MeasureTheory.L2.inner_def.
- MeasureTheory.Function.LpSpace.Complete supplies the actual L2 completeness.
- Analysis.InnerProductSpace.Adjoint supplies eq_adjoint_iff.

The proof graph is the two actual holder representative identities plus the
actual star representative identity, then integral_congr_ae through the L2
inner product, then uniqueness of the genuine Hilbert adjoint. Its scalar
identity is inner(star(f(a))*x(a), y(a)) = inner(x(a), f(a)*y(a)).
The cited sources and the current project contain no direct theorem already
identifying this holder multiplier's adjoint; the similarly named lpHolder
file concerns sequence spaces and is not substituted for quotient Lp.

## Independent consumers and division of work

The same proof agent owns the single producer. The reuse agent owns only
LP_MULTIPLIER_REUSE.md, including the exact B04 boundary and existing APIs.
The independent reviewer owns LpMultiplierAdjointChecks.lean and the audit.
The root alone runs bounded compilation and publishes after full verification.

Three independent examples will check:
1. Real-valued L-infinity symbols on an arbitrary measure give a self-adjoint
   multiplier, without a finite-measure assumption.
2. On Unit with its actual Dirac measure, the continuous constant i symbol
   gives an actual multiplier whose adjoint is its negative. This checks the
   conjugation direction and does not replace the operator by a guessed map.
3. On a compact Borel space with an actual finite measure, the continuous-symbol
   map ContinuousMap.toLp identifies star(toLp g) with toLp(star g); applying
   the theorem gives the exact form needed by B04's later sphere consumer.

The check file prints axioms of the one public theorem. Its three example
proofs are independent consumers, not three additional public declarations.
No source, compilation result or axiom closure is counted before it exists.

## Ownership and remaining obligations

B04 M5 owns the actual sphere multiplier, Hardy projection, Toeplitz norm,
coordinate intertwining, and later mixed-symbol/completion arguments.
Original window 6 keeps compact calculus, Fredholm sectors and index.
This node proves only the general L-infinity/L2 adjoint equality. It does
not add a sphere-specific producer, a second projection theorem, a generic
compact-limit wrapper, an alternative multiplier, or a full Toeplitz theorem.
Theorem 1 and its concrete analytic/geometric dependencies remain open.

