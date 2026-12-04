# Quantitative finite-moment kernel: proved isolated leaf

Fixed paper: `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX 3424–3440.
The common DAG remains under coordinator review. This result is in `Checks/`
and is not imported by the public theorem entry point.

## Exact result

`CriticalEmbedding.Convergence.Checks.exists_uniform_moment_kernel` in
[UniformMomentKernel.lean](Checks/UniformMomentKernel.lean) proves, for every
`d M : ℕ`, existence of one `K : EuclideanSpace ℝ (Fin d) → ℝ` with:

- `ContDiff ℝ ∞ K` and compact support inside the open unit ball;
- Lebesgue integral equal to one;
- every coordinate monomial of positive total degree at most `M + 2`
  having zero integral against `K`;
- `∫ x, |K x| ≤ 1 + ((1 : ℝ) / 2) ^ M`;
- integrability of the norm of every fixed iterated derivative and of
  every absolute coordinate moment.

Every conjunct concerns the same constructed function. There is no geometric
reference, metric, atlas, nonemptiness assumption or unproved coefficient
existence among the theorem's inputs. Dimension zero and moment parameter zero
are covered by the displayed natural-number quantifiers.

## How the proof works

Set `r = M + 2`. For `i : Fin (r + 1)`, use the translated nodes

\[
  \lambda_i(t)=\frac{i+t}{r+1}.
\]

At every parameter, distinct indices have distinct nodes: their difference is
`(i-j)/(r+1)`, independent of `t`. At `t=0`, evaluation of a polynomial at zero
selects the first Lagrange coordinate. The actual weights defined by the pinned
export therefore equal `(1,0,…,0)` at that limiting parameter.

Each weight is a finite product with constant nonzero denominator and continuous
numerator. Thus `cost t = ∑ i, |momentCoefficient (λ t) i|` is continuous and
`cost 0 = 1`. Given any positive `ε`, choose `0<t<1` with `cost t < 1+ε`.
All selected nodes are strictly positive and at most one. The existing
`momentCoefficient_power` supplies the exact scalar moments at those same
nodes. [NearUnitMoments.lean](Checks/NearUnitMoments.lean) formalizes this
argument, including `r=0`, in `exists_near_unit_moment_dilations`.

Choose the native nonnegative normalized smooth bump `κ` with inner radius
`1/4` and outer radius `1/2`. With the actual positive dilation operator

\[
 D_\lambda\kappa(x)=\lambda^{-d}\kappa(\lambda^{-1}x),
\qquad
 K(x)=\sum_i w_i D_{\lambda_i}\kappa(x),
\]

the fixed export's Haar change-of-variables lemmas give mass preservation and
the multiplier `λ^k` on every degree-`k` homogeneous moment. The finite scalar
moment equations consequently give mass one and all the required zero moments
for `K`. Positive scales at most one keep the support inside the closed
half-unit ball, hence inside the open unit ball.

[WeightedKernel.lean](Checks/WeightedKernel.lean) proves the actual finite-sum
identities and the norm estimate. Each dilated bump is nonnegative and has
mass one, so finite subadditivity and monotonicity of the integral give

\[
 \int |K|\le\sum_i |w_i|\int D_{\lambda_i}\kappa
 =\sum_i|w_i|\le1+\varepsilon.
\]

Every integral exchange and comparison uses integrability already proved from
smoothness and compact support. Set `ε = (1/2)^M` in the final module.
The derivative and absolute-moment integrability conclusions follow from
continuity and compact support of this same `K`.

This replaces the missing quantitative step in the fixed-node export; it does
not assume that the old equally spaced positive nodes already satisfy the
small-L1 bound. The alternative Gram-correction, convolution and commuting-
dilation routes discussed in the earlier review are no longer needed to prove
this scalar leaf. They remain valid candidate descriptions, not extra Lean
dependencies of this proof.

## Verification

Lean 4.35.0, compiler revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`,
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, existing export
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`.

All three sources compiled with `lean -j1 -DwarningAsError=true`. The first
final-module invocation rejected the deprecated spelling `if_neg`; replacing
that spelling with `ite_eq_right` produced exit 0. The original failed log is
retained separately. The final successful module took 3.291 seconds.

The independent reviewer rebuilt all three modules from source into a separate
output root, then compiled the final module against those newly generated
predecessors. The three commands returned 0 in 2.463, 2.613 and 3.099 seconds.
All eight new public theorem queries list only `propext`, `Classical.choice`
and `Quot.sound`. The [independent raw log](Checks/uniform-kernel-independent.log)
contains the commands, source SHA256 values, outputs and exit statuses.

## Remaining boundary

The scalar bound is proved. The material-chart smoothing construction at
3440–3455 still needs the cutoff and partition derivatives, tensor-coordinate
transport, support buffers, symmetry preservation and the uniform `C³`
operator estimate. High derivative constants may depend on `M`; the low
constant must be uniform in both `M` and `s`. No actual finite correction,
infinite geometric sequence, or global Theorem 1 is concluded by this leaf.
