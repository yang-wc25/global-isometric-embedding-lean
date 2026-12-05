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

## UT10: a thin inherited-metric instance bridge

Owned implementation: `KernelRiemannianStructure.lean`, root coordinator;
this is subsequent to the fixed UT6--UT9 verification packet.

Input: a source bundle with its actual normed inner-product fibers and a
proved `IsContMDiffRiemannianBundle` structure, plus the same smooth onto
row used by the existing kernel atlas. First package the existing `innerSL`
as a `ContMDiffRiemannianMetric` without changing any norm or topology.
Smoothness comes from the original class's bilinear witness; its equality
with `innerSL` is proved pointwise. The metric unit ball is the ordinary
norm unit ball.

Then consume the already published `Phase1.euclideanHeldKernelMetric`.
Its form is the same ambient pairing restricted twice to actual kernel
subtype vectors, even after the existing Euclidean model change. Produce
`IsContMDiffRiemannianBundle` for that genuine Euclidean-model kernel atlas
using the inherited subtype norm and inner product. No new metric, polar
decomposition, direct-sum inner product or kernel atlas is constructed.

This is only the route where the ambient Riemannian structure is already
compatible with the actual norm. An independent prescribed metric on an
arbitrary original norm requires the standard `RiemannianBundle`
construction and consistent local norm/inner instances. UT10 does not
silently identify those two norms, or claim that the physical stress
metric has already been instantiated on its original quotient norm.

## UT11: the actual kernel atlas under pullback

Owned implementation: `PullbackKernelAtlas.lean`, the same theorem agent;
this follows the frozen UT6--UT9 packet. The reuse scan includes original
`contMDiff_pullback_bundle_row`, the pointwise
`bundleMetricProjection_pullback`, the two existing kernel parameter
smoothness criteria, and Mathlib's actual pullback trivializations. No
kernel atlas or pointwise metric projection is reimplemented.

First prove the smooth pullback parameter criterion: for a smooth map
`f : B -> A` and a map `p : Y -> TotalSpace F (f * E)`, smoothness of `p`
is equivalent to smoothness of its actual base projection and of the
actual `Pullback.lift f` into `TotalSpace F E`. The same pullback chart
coordinate is used in both directions. This is a regularity criterion,
not a new topology or bundle structure.

For a smooth onto bundle row `L` over `A`, its actual pulled-back row is
`L (f b)`. Compare the existing native kernel atlas of this row over `B`
with the actual pullback of the original Euclidean-model kernel atlas.
The fibers on both sides are literally `ker (L (f b))`; the forward and
inverse total-space maps preserve both `b` and the same ambient vector.
The two distinct model types make the two already constructed total-space
topologies explicit. Prove a genuine total-space diffeomorphism by applying
the original kernel smoothness criteria to the same ambient inclusion,
using the pullback parameter criterion above. No supplied smooth inverse,
global frame, norm equality, or kernel-pullback compatibility is an input.

This leaf will let the actual reference Riesz splitting over the fixed
material row be pulled to the pulse base. It neither constructs the full
held epimorphism nor replaces the fixed reference row by a varying slice.

## UT12: the same ambient kernel in different row presentations

Owned implementation: `HeldPrefixAtlas.lean`, root coordinator; subsequent
to the frozen UT6--UT9 packet. The reuse scan found the original
`bundleKernelTotalInclusion_contMDiff`,
`bundleKernel_param_contMDiff_iff`,
`euclideanKernel_param_contMDiff_iff`, and
`nestedKernelTotalDiffeomorph`; none is reimplemented. Mathlib's
`LinearIsometryEquiv.ofEq` already supplies the fiber map whenever the
actual ambient submodules agree.

First compare the two already constructed kernel atlases of any two smooth
onto rows with the same ambient source bundle and pointwise equal kernels.
The rows may have different target models. Give a genuine total-space
diffeomorphism whose fiber action is exactly `LinearIsometryEquiv.ofEq`;
prove both smooth directions by the common ambient inclusion criterion.
No continuity of the comparison is a new premise.

Then consume UT9 to identify the zero prefix kernel with the same ambient
bundle, the full prefix kernel with the actual kernel of the original
held row, and the original nested-kernel construction at one successor
with the next actual prefix kernel. The successor is a composition of
the original nested comparison and the same-kernel comparison above.
All maps retain the same base point and original ambient vector. This
includes the zero-row case and adds no dimension or nonempty hypothesis.
The actual full held epimorphism remains an explicit input.

## UT13: pull back the same actual stable equivalence

Owned implementation: `PullbackStableEquivalence.lean`, the existing
reuse agent after freezing UT7. Read-only inventory found no competing
producer in the pinned dependencies or the published project. Reuse
Mathlib `FiberBundle.Prod.isInducing_diag`,
`inducing_pullbackTotalSpaceEmbedding`, `Pullback.continuous_proj`,
`Pullback.continuous_lift`, and `Bundle.Trivial.homeomorphProd` directly.

For a continuous map `f : B -> A`, take one actual family
`J_a : (U_a x R) equivL E_a` with continuous forward and inverse actions
in its original total spaces. Prove that the same family `J_(f b)` and
its same inverse act continuously between the actual product
`(f * U) x_bundle trivial R` and the actual pullback `f * E`. The proof
builds the original stable total-space map from the two actual product
components and checks the target by the pullback inducing map. The
inverse uses the same primitives in the reverse order. A separately
given homeomorphism between a product of pullbacks and a pullback of a
product is not an input. The result is purely topological; it needs no
compactness, metric, global frame or smoothness premise.

This supplies the reference stable map in the recurrence from the
already constructed Riesz split of the same fixed reference row. It
does not construct that split or change the reference table.

## UT14: finite cancellation of the actual split sequence

Owned implementation: `FiniteLineCancellation.lean`, root coordinator,
after UT7 and UT13 pass. This is separate from the fixed UT6--UT9 packet.
The input sequence is indexed by `Fin (q + 1)`, with each transition
indexed by `Fin q`. The actual source bundles `U_j` live on the pulse
cylinder and the actual smooth Riemannian reference bundles `E_j` live
on its compact boundaryless base. Their model spaces and actual
total-space topologies may vary with the index.

At every transition the data consist of literal stable fiber equivalences
`J_j : U_(j+1) x R equivL U_j` and
`K_j : E_(j+1) x R equivL E_j`, each with proved forward and inverse
total-space continuity. An initial actual equivalence
`D_0 : U_0 equivL p*E_0` has the same continuity data. The rank bound is
`dim(base) + 1 < rank(E_j)` at every transition.

Use ordinary `Fin.induction`. At a successor form the same stabilized
map `J_j.trans D_j`, pull back the same `K_j` with UT13, and call UT7 to
construct `D_(j+1)`. No cancellation conclusion, unit homotopy or
auxiliary direction is assumed for the next step. Retain the same
fiber equivalence and its two actual total-space maps, and return their
base-preserving homeomorphism at the final index. When `q = 0` the
construction consumes only the supplied initial comparison.

This proves the finite recurrence on actual supplied split maps. Its
specialization to the held kernels must still construct every `J_j` and
`K_j` from UT8/UT12, derive the ranks from the full held epimorphisms, and
derive `D_0` from the original ambient identity. Those are explicit
application obligations, not silently discharged assumptions.

## UT15: produce each actual held-prefix stable split

Owned implementation: `HeldPrefixStableSplitting.lean`, the same theorem
agent after frozen UT11. Inputs are the original smooth onto held table
`H`, its actual finite-dimensional smooth source bundle, its independently
given smooth positive metric `g`, and an index `j < q`. Both prefix
kernels use their existing Euclidean-model atlases.

Let `l_j` be the same next scalar row restricted to the actual preceding
prefix kernel. Its smoothness and surjectivity are already supplied by
original Foundations and UT9. Let `g_j` be the original
`euclideanHeldKernelMetric`. Define the fiber map from the successor
prefix times the scalar line by precomposing UT8's same Riesz splitting
with `(heldPrefixNestedIsometry H j).symm` on the kernel component and
the identity on the scalar component.

For actual total-space continuity, compose UT12's successor
diffeomorphism with original `recoordTotalHomeomorph` on the successor
kernel. Its inverse takes the Euclidean successor kernel to the native
iterated kernel, on the same physical vector. Extend both directions
across the unchanged scalar line using the actual product inducing
maps, then compose UT8's smooth forward and inverse maps. This produces
the two continuity fields required by UT14 rather than assuming them.

Expose the ambient formulas `R_j(w,t) = w + t*r_j` and
`R_j.symm(v) = (v-l_j(v)*r_j, l_j(v))`, where the same UT8 lift satisfies
`l_j(r_j)=1`. No stable equivalence of the source and reference towers,
metric compatibility with the initial norm, global frame, or dimension
inequality is an input to this local transition producer.

## UT16: construct the actual full held-kernel comparison

Owned implementation: `HeldKernelComparison.lean`, the existing reuse
agent after frozen UT7 and UT13. This application is outside the frozen
UT6--UT9 packet and outside the independent UT10--UT15 audit scope. The
claim scan through Issue comment 7443305144 and main
`7bc329d760d57ccbd41e2f7ea2b3a3688fbacb55` found no other producer of this
finite nontrivial reference-kernel comparison. B10's actual tangent
stable cancellation and normal-section representation remain separate.

Inputs are a compact Hausdorff smooth boundaryless base A with model G,
the actual pulse cylinder B = A x I, a finite-dimensional smooth bundle
E over A with Hilbert model F, an independently prescribed smooth
positive metric g on E, a smooth onto held row H on the actual pullback
of E to B, and a smooth onto reference row R on E. Their common target
is EuclideanSpace R (Fin q). The only dimension bound is
`finrank R G < finrank R F - q`. No initial kernel comparison, stable
split sequence, auxiliary section, or norm compatibility is an input.

Construct all original moving and reference prefix kernel atlases first,
using the existing prebundle structures and original norms. UT15 supplies
each actual stable split and its two continuity proofs. Restrict g to
each reference prefix with the original `euclideanHeldKernelMetric`.
At the finite cancellation call, explicitly install the official
`RiemannianBundle` norm and inner-product instances for this restricted
metric, while retaining each already constructed topology and atlas.
Mathlib's metric construction retains the old topology definitionally;
it does not assert equality with the old norm. Before the full assembly,
a real Lean diagnostic must check that the same pre-existing continuous
linear equivalences and their actual continuity proofs still elaborate
under these explicit metric-induced instances. Do not reconstruct a
kernel atlas after changing a local norm instance.

For the initial comparison use UT12's zero-prefix diffeomorphisms,
converted between the original native and Euclidean models by the
published recoordination homeomorphism, and the ordinary actual pullback
inducing criterion. This gives the literal original ambient identity in
both directions. Each successor rank inequality follows from the
Euclidean model rank, j < q and the one stated bound. UT14 then supplies
the finite comparison. At the final index use UT12's full-prefix maps
and the same actual recoordination/pullback criteria to reach the
original kernels of H and R.

Output one family `D_b : ker (H b) equivL ker (R b.1)`, with continuous
forward and inverse maps in the existing Euclidean-model kernel total
spaces, and the same base-preserving homeomorphism with literal fiber
actions. The model dimension is retained in its actual expression
`finrank R F - finrank R (EuclideanSpace R (Fin q))` unless an explicit
transport proves the simplified q expression. Empty bases and q = 0
remain included. A smooth upgrade can subsequently consume the already
published qualitative smoothing theorem; it is not counted before its
actual proof succeeds.

The manuscript specialization must still produce the original held row
and the same fixed material H_00, first pulled from M to M x Angle.
The theorem's generic reference input must never be instantiated by the
varying zero-pulse slice. The original physical stress metric is
independent of its quotient norm, so a proof only for a compatible
ambient norm would be a separately labelled partial result, not this
independent-metric application.
