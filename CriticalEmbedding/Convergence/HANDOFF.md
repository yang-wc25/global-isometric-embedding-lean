# Window 9: concrete freeze and continuation handoff

This supplements the phase-one packet published at
`7c99b985a69323ae05c52f1eee903bcb1fd18e6b`. It does not freeze a public
interface, assert an analytic producer, or prove the global theorem.

## Same-map endpoint already available

Foundations commit `88a480c880f0e77c33557b1231b2a0d4f98f9d0a` is an ancestor
of that packet. The declarations in `Foundations/Phase1/Interfaces.lean`
were read directly and their actual argument order was checked:

| Convergence output | Exact existing consumer |
|---|---|
| Original metric equality for the actual limit `F` | `CriticalEmbedding.Phase1.mfderiv_injective_of_prescribed_metric g F hGram x` |
| `hF`, value injectivity `hinj`, and `hGram` for that same `F` | `CriticalEmbedding.Phase1.embedding_and_injective_mfderiv_of_prescribed_metric g F hF hinj hGram` |
| Physical differential convergence `hD` and original residual convergence `herr` | `CriticalEmbedding.Phase1.prescribed_metric_of_derivative_limit g seq F hD herr` |

Set `F x = F0 x + tsum (fun j => Uph j x)` and take the metric argument in
the already compiled export series theorem to be
`fun x => (g.inner x).toLinearMap₁₂`. Its smoothness and metric conclusions
then match the first two consumers without introducing another map.
Height separation still has to prove `hinj`. The third consumer writes
the residual as `inducedMetric (seq j) - g`; the paper uses the opposite
sign, so negate its established limit if using this alternate route.

`givenMetric_isSmoothSymmetricTensor` and `metric_fiber_isSymm` in
`Foundations/Phase1/TensorInterfaces.lean` cover the supplied metric.
They do not prove that the constructed smoothing operator preserves
symmetry; L01 must still prove that construction-specific fact.
No JanetCartan or new Lake dependency is required by this handoff.

## Incoming installation and correction interfaces now on main

The subsequent main `ad2fb41de8064a1d616b522da573d1b0b495a679` includes the
Reference, Correction and Installation phase-one packets. The 117 newly
fetched files were checked against their individual Git blobs before the
local snapshot was synchronized; none was edited by this window.

`CriticalEmbedding.Installation.originalResidual g F x` is exactly the
original global bilinear tensor `g - inducedMetric F`. Its `nativePosition`
is a centered coordinate representative divided by `s`. The
`Candidates.terminalIdentityAt` identity uses the original target on the
left; its `reducedTarget = target - heightGram` belongs only to the debit
accounting on the right. Thus `g_*` in TeX 2298 must be explicitly bound
to `s⁻² c_s^*g_ph`, not to the reduced target or to the reference Gram.
The initial weighted defect bound and this tensor-transport identity are
still producer obligations.

`CriticalEmbedding.Correction.Phase1.comparisonResidual h μ D F V` has
one displacement in both terms:
`h • D - μ⁻¹ • metricCrossTerm F V - inducedMetric V`.
At a physical-map use site its displacement argument is `s • V`, because
the actual physical update is `μ • (s • V)`. Use `Dbar_ph`, `Fbar_ph`,
and `s • V` together, then apply `s⁻² c_s^*` to obtain the native tensor.
A native `V` and a physical `Fbar_ph` cannot be mixed in this call.
The definition is not the Q04 existence theorem: the same displacement
must still have the undifferentiated placement, velocity and full tensor
estimates with the prescribed uniformity and threshold order.

Installation's `WeightedJetBound` is a pointwise full-derivative predicate
on a set with a positive scale. Its type does not supply `s ≤ 1`, material
atlas bounds, or equivalence with `iteratedFDerivWithin` on buffers.
These facts remain explicit transfer obligations in the L01/L04 consumers.

## Height consumer and its numerical margin

The existing proved declaration
`CriticalEmbedding.Reference.Phase1Check.stable_height` can finish the
value-injectivity argument after the actual bounds have been constructed.
Take `b = π ∘ Fstar_ph`, the height of the already installed reference,
and `e = π ∘ Finfty - b`, with one fixed ambient projection `π`. This
charges only the later physical increments to `e`. The earlier height
expenditure belongs in the remaining chord and separation constants for
`b`, so it is not paid twice.

That checked declaration requires the within-component perturbation bound
`‖e x - e y‖ ≤ (cb/2) * d x y` and the pointwise bound `‖e x‖ < db/3`.
The paper's final budgets at 3705–3707 are the less restrictive
`L < cb` and `2η < db`. There are two concrete review choices: prove a
generalized form of the same norm-triangle argument with those strict
slacks, or reserve the half/third budgets by shrinking `ρ` at its earlier
choice, after establishing suitable uniform positive residual margins.
The displayed paper inequalities alone do not imply the half/third bounds.

The missing geometric inputs remain a finite positive intrinsic distance
within each component, the installed height chord and separation bounds,
and the actual `C¹/C⁰` bounds for this `e`. The derivative bound must be
integrated along curves for the same auxiliary metric to obtain the
Lipschitz premise. `Draft.heightMargins` is a definition of the point-pair
properties, not a producer of them. Empty and single-component cases must
avoid taking a minimum over an empty family of pairs.

Once `stable_height` proves injectivity of `π ∘ Finfty`, apply `congrArg π`
to any equality of `Finfty` values to obtain injectivity of `Finfty` itself.
The Foundations endpoint consumer can then be applied to that same map.

## Incoming exponent: actual operation index, then block index

The fixed TeX lines 3474–3497 and 3646–3653 specify the following table.
The exceptional initialization is **global operation `j = 0`**, not every
operation in block `r = 0`.

| Transition into an operation | Incoming exponent | Estimate used |
|---|---|---|
| Global first operation | `B = 0`, `u = 1` | `h₀ ^ (0 : ℝ) = 1` |
| Old block `p` is retained | `B = (a p + 2 * βp) / q` | `1 / q = 32 / 65 ≤ 64 / 129` |
| Enter block `p + 1` | `B = (a p + 2 * βp) / q` | `(a p / a (p+1)) / q = 64 / 129` |

Here `q = 65/32`, `a 0 = 1/32768`, and `a (r+1) = (129/130) * a r`.
In the last row `βp` is the parameter of the **old, already executed**
correction. The current call to `blockScaleMargins` separately uses the
current block's parameter for its `hβ0` and `hβ` premises. These parameters
must not be identified when switching blocks.

The following are proposed signatures for the remaining arithmetic/index
bridge. They have been checked mathematically against the source, but are
not newly compiled declarations in this packet:

```lean
-- Local notation for the following candidate statements:
-- a r := (1 / 32768 : ℝ) * (129 / 130 : ℝ) ^ r
-- q := (65 / 32 : ℝ)

previousExponentBound {p r : ℕ} {βp : ℝ}
    (step : r = p ∨ r = p + 1)
    (hβp : 2 * βp ≤ a p / 4096) :
    (a p + 2 * βp) / q ≤
      a r * ((64 / 129) * (1 + 1 / 4096))

carryWidth {h A : ℝ} (hh : 0 < h) :
    (h ^ (65 / 32 : ℝ)) ^ (A / (65 / 32 : ℝ)) = h ^ A
```

Prove `0 < a r` and `a r ≤ 1/32768` from the actual recursion or its
closed form. Then the first candidate supplies exactly `hB` of the
compiled `blockScaleMargins`; the second identifies the exponent with
the actual carried width `u_next = v`. Both can be applied to an attained
finite transition. They do not require a global future block-index or
future parameter sequence before the finite-exit construction.

## Small-L1 kernel: narrower reuse candidate

The pinned `MomentKernelExistence` constructs each finite-order kernel
with all required moments, support and integrability. Its fixed equally
spaced dilation nodes do not come with the uniform estimate
`integral |K| ≤ 1 + 2^(-M)`. The triangle inequality for those Lagrange
weights gives `2^(r+1)-1` at moment order `r`; this is an upper bound from
that proof, not a lower bound on the norm of the actual kernel.

The existing scalar declarations `momentCoefficient_power` and
`momentCoefficient_sum` already accept arbitrary distinct nodes. An
additional candidate for L01/kernel is to fix all but the first positive
node, then send the first node `t` to zero. At `t = 0` the Lagrange
evaluation weights are `(1,0,…,0)`. Their continuity away from colliding
nodes yields a positive `t` for which the sum of their absolute values
is at most `1 + 2^(-M)`. Positive mass-preserving dilations of one
nonnegative normalized bump then give the desired L1 bound by finite
subadditivity, while the existing interpolation theorem gives every
required moment. Choosing all nodes below one preserves support.

This route is a proposed proof adaptation, not a proved consequence of
the fixed-node existence theorem. The general positive-dilation integral,
homogeneous-moment, smoothness and compact-support lemmas are already in
the pinned source. The changed-node coefficient continuity, quantitative
selection and assembly are still formal obligations. The original
small-bump/finite-moment correction route remains in PROOF_ANALYSIS.

## Decisions requested from the coordinator

1. Approve the same global physical maps, original metric, and native
   tensor transport `s⁻² c_s^*` already specified in the interface packet.
2. Approve the refined order: scales, actual residual identity and
   propagation, block quota/prolongation/boost/exit, global sum, metric,
   and height-based embedding. An undivided L02-before-L03 edge is too coarse.
3. Freeze the actual correction certificate with one `V`, both estimates,
   symmetry preservation, and uniform choice order. Do not substitute
   unrelated existential corrections or assume an infinite legal history.
4. Retain the existing pinned Lake dependencies unless a concrete reviewed
   interface requires otherwise. The two endpoint consumers above fit them.

The unproved analytic inputs are listed in BLUEPRINT and dependencies.json.
The first absent producer remains the original-metric attained reference
and standardized class at 3333–3351, followed by the uniform actual
correction certificate. This is the current Lean dependency boundary;
the packet does not assert a mathematical counterexample to the paper.

The coordinator review at main `597f92354a6b87351ebf1dbcca299c3e05ab342f`
was read after synchronization. It agrees on these actual-map and symmetry
contracts and explicitly keeps Phase 1. Its alternate commuting-dilation
scalar-kernel construction is another candidate for the same missing bound;
none of the scalar candidates alone supplies the manifold smoothing estimate.
