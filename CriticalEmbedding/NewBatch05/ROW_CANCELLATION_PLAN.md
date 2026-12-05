# Actual row kernels for the finite cancellation chain

This plan refines the existing S04a support leaves. It does not replace the
original Stress claim or manufacture the required full held epimorphism.
The target is the actual kernel of that same epimorphism, not an abstract
bundle assumed to be cancellable. The three existing direct agents remain
the complete team.

## Reuse checked before implementation

- `Phase1.bundleMetricFlat` and `contMDiff_bundleMetricSharp` already provide
  the genuine smooth inverse Riesz map for the prescribed metric and the
  original fiber topology.
- Mathlib `ContinuousLinearEquiv.equivOfRightInverse` already constructs
  `V ≃L (R × ker L)` from a genuine continuous linear right inverse. The
  algebra of this splitting will not be reproved.
- `bundleKernelPrebundle`, `bundleKernelSubtype_contMDiff`,
  `bundleKernel_param_contMDiff_iff` and `bundleKernelCodRestrict_contMDiff`
  supply the actual kernel atlas and its inclusion/regularity criteria.
- `euclideanKernel_domRestrict_contMDiff`, `nestedKernelTotalDiffeomorph`
  and `nestedKernelRiemannianMetric_pair_joint` already compare the nested
  kernel with the same joint-row kernel and preserve the ambient metric.
- `bundleKernelRiemannianMetric` restricts the original metric to the true
  kernel. `bundleKernel_finrank` supplies its exact rank.
- UT6 imports B10's published transverse-complement equivalence; UT7
  composes two instances of that same equivalence after an actual election.

## UT8: one actual scalar row, one canonical stable splitting

Owned implementation: `RieszRowSplitting.lean`, existing theorem agent.
Input: a genuine finite-dimensional smooth bundle `V`, a prescribed smooth
positive Riemannian metric `g`, a smooth scalar row `L_x : V_x ->L R`, and
surjectivity of each same row. General manifold-with-corners bases are
allowed; neither compactness nor a global frame is an input.

Set `u_x = (bundleMetricFlat g x).symm (L_x)` and
`r_x = (L_x u_x)^(-1) * u_x`. Positivity proves `L_x u_x > 0` and
`L_x r_x = 1`. The same `r` is a smooth actual section. Compose Mathlib's
right-inverse equivalence with the product swap to obtain
`split_x : (ker L_x x R) equivL V_x` with literal formulas

- `split_x(w,a) = w + a * r_x`;
- `split_x.symm(v) = (v - (L_x v) * r_x, L_x v)`.

The output must include genuine forward and inverse total-space regularity
for the constructed kernel atlas, and agreement with these same fiber
equivalences. No separately supplied right inverse, kernel trivialization,
inverse regularity, or Hilbert norm on an ordinary product is allowed.

## UT9: prefixes of the same named finite row table

Owned implementation: `HeldRowPrefixes.lean`, root coordinator.
For `H : V ->L EuclideanSpace R (Fin q)` and `j <= q`, construct the actual
prefix by coordinate restriction to the first `j` named rows. Its right
inverse on the finite target extends coordinates by zero. Prove:

1. full surjectivity implies surjectivity of every prefix;
2. for `j < q`, the next actual row restricted to the prefix kernel is onto;
3. the kernel after that restriction is identified, on the same ambient
   vectors, with the next prefix kernel;
4. the zero prefix has the full ambient kernel and the full prefix has
   exactly `ker H`; all zero-index cases are included;
5. composing a smooth actual Hom section with these fixed target maps
   preserves the required smoothness; rank is inherited from the existing
   kernel-rank theorem, not assumed independently.

The finite coordinate identities do not prove that the manuscript's chosen
held table is onto. That original geometric input remains explicit.

## Subsequent integration, not yet a proved node

For the manuscript application set `A = M x Angle` and use pulse base
`A x I`. The reference row `H_ref = H_00` is the manuscript's same held
row at one fixed pulse and one fixed angle, over the material manifold
`M` (TeX 1538). It is first pulled back from `M` to `A`. It must not be
replaced by the varying zero-pulse family `H(x, angle, 0)`.

On the pulse base use `S_j = ker(prefix_j H)` and on `A` use
`T_j = ker(prefix_j H_ref)`. Every `T_j` retains the actual restricted
ambient metric and is pulled back again to the pulse base. Start with the literal
ambient identity at `j=0`. UT8 produces each real next-row splitting;
UT7 cancels its named line, and the existing nested-kernel comparison
identifies the result with `S_(j+1)` and `T_(j+1)`. The final step `j=q`
must identify the original held kernels. All ranks, bundle instances,
pullback identifications and the finite induction remain to be constructed
and checked. None is replaced by a general cancellation typeclass.

This is a proof plan written before either UT8 or UT9 implementation.
