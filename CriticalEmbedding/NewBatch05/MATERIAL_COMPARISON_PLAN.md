# Fixed material kernel: actual pullbacks and the constructed comparison

## Ownership and checked boundary

NewBatch05 only. The existing theorem agent owns UT21 after freezing
UT20 and, after UT21 was checked, continues with UT22's single source.
This internal handoff replaces the initial root implementation assignment;
the root retains UT19, dependency validation, integration and publishing.
The existing independent auditor keeps the current UT16--20
scope separate from these later consumers. No additional agent or
compiler queue is created.

The claims inventory was read through Issue 1 comment 7444075086;
UT21--22 were subsequently registered in comment 7444122538.
Main `90cdafb3ad620b7bfffa44d2221b8705de9a9507` was synchronized from
the published B05 commit `5141253d4fad314a0e434eb17ea376110eb2055b`:
27 other blobs matched exactly, with no existing Lean, shared root,
Lake configuration, dependency pin or owned path change. Searches of
the published Stress and new-batch modules found no producer of the
two actual comparisons specified below.

| Node | Owned source | Incoming checked interfaces | Output |
| --- | --- | --- | --- |
| UT21 | `IteratedMaterialKernelPullback.lean` | UT20 material-kernel parameter criterion; UT11 pullback parameter criterion | The actual iterated reference-kernel pullback compared with the material kernel pulled along the composite |
| UT22 | `FixedMaterialKernelComparison.lean` | UT17 fixed-mark rows; UT19 constructed smooth comparison; UT21 actual reference-atlas comparison | One smooth fiberwise linear comparison to the kernel fixed on M at both marks |

These are consumers. The original geometric smooth onto row H, the
manuscript's actual angular smooth structure and the final global
embedding remain incoming obligations owned by their original nodes.

## UT21: an iterated pullback of the native material-kernel atlas

Retain UT20's complete ambient hypotheses. M, X and B are charted
manifolds with their stated, possibly boundary-bearing models IM, IX
and IB. F is a finite-dimensional real inner-product model; W is a
real inner-product model, without an extra finite-dimensional typeclass.
V is the original smooth real vector bundle with model F, its original
fiber norms and its original total-space topology. Its row is

`L : (m : M) -> V m ->L[R] W`,

with hL the actual smooth Hom-section condition into the trivial W
bundle, and ho asserting surjectivity at every m. The two maps are

`p : ContMDiffMap IX IM X M infinity`,

`s : ContMDiffMap IB IX B X infinity`.

Write Q for `EuclideanSpace R (Fin (finrank R F - finrank R W))`.
Install the original Euclidean-model kernel prebundle of L on M and
the original Euclidean-model kernel prebundle of `x |-> L (p x)` on
the actual pulled source `p*V` and trivial target W over X. Derive the
latter row's smoothness by UT17, exactly as in UT20; no target-atlas
definitional equality is assumed. Let K(m)=ker(L(m)) with the former
atlas, and N(x)=ker(L(p(x))) with the latter atlas.

For every charted parameter Y with its stated corners model J and
every `u : Y -> TotalSpace Q (s*N)`, prove

`ContMDiff J (IB.prod selfQ) infinity u`

if and only if the same base points and the same kernel vectors,
regarded in `TotalSpace Q ((p.comp s)*K)`, are ContMDiff. Apply UT11
to s, UT20's actual kernel criterion to the lift over X, and UT11 to
p and p.comp s. The intermediate smooth base map is obtained from
`s.contMDiff.comp`; it is not supplied as an additional hypothesis.

Package these literal maps in both directions as a Diffeomorph. The
four public declarations, with ordered arguments `F W V L hL ho p s`,
are frozen as:

1. `iteratedMaterialKernelPullback_param_contMDiff_iff` (followed by J,u).
2. `iteratedMaterialKernelPullbackDiffeomorph`.
3. `iteratedMaterialKernelPullbackDiffeomorph_apply`.
4. `iteratedMaterialKernelPullbackDiffeomorph_symm_apply`.

The last two identities are respectively `(b,v) |-> (b,v)` and its
inverse in the two actual topologies. There is no metric, compactness,
rank inequality, nonempty-base or preselected-comparison input.

## UT22: both marks fixed on the material base

Let M and Theta be compact Hausdorff smooth boundaryless manifolds
modeled on finite-dimensional real normed spaces GM and GT. No
connectedness, orientation or nonempty M is assumed. Give V the same
original finite-Hilbert-model smooth vector-bundle structure over M,
and an independently specified smooth positive Riemannian metric g.
Let q be a natural number, W=`EuclideanSpace R (Fin q)` and
Q=`EuclideanSpace R (Fin (finrank R F - finrank R W))`.

Use the genuine closed interval I with its existing half-space
manifold model. Set Z=(M x I) x Theta, A=M x Theta and B=A x I.
The original actual row is

`H : (z : Z) -> V z.1.1 ->L[R] W`.

Its hH is the actual smooth Hom-section condition for the source
bundle pulled from M to Z and the trivial target W over Z. Require
`forall z, Function.Surjective (H z)`. Choose literal marks
`d0 : I` and `theta0 : Theta`, and require exactly the cancellation
bound `finrank R GM + finrank R GT < finrank R F - q`.

The material row and the rows used by cancellation are fixed as

`L(m) = H((m,d0),theta0)`,

`R(m,theta) = L(m)`,

`Hmove((m,theta),d) = H((m,d),theta)`.

Use UT17 to derive the smoothness and onto property of these same
rows. Let p:A->M and s:B->A be the first projections. Pull the same
metric g to p*V. Use the proved `modelWithCornersSelf_prod` equality
to convert the product of the two boundaryless models to the self
model required by UT19; do not assert a definitional equality.
The equality `finrank (GM x GT)=finrank GM+finrank GT` converts the
stated rank bound without changing it.

Call UT19 once on Hmove and R. It produces the same smooth family S,
its same inverse and an actual total-space diffeomorphism from the
original Euclidean kernel atlas of Hmove to s*(ker R). Use UT21 on
the same L,p,s to identify this target with `(p.comp s)*(ker L)` in
the actual atlas of the kernel fixed over M. Compose these actual
diffeomorphisms once.

The single public theorem `exists_fixed_material_kernel_comparison`
returns a family

`S : (b : B) -> ker(Hmove b) equivL[R] ker(L(b.1.1))`

and a Diffeomorph from the actual Euclidean-model kernel total space
of Hmove to `TotalSpace Q ((p.comp s)*(ker L))`. Its forward action
is `(b,v) |-> (b,S_b(v))`; its inverse action is
`(b,w) |-> (b,S_b.symm(w))`. Thus the same fiberwise linear family,
with its actual inverse, is smooth in the original source and final
material target atlases. Neither S nor a reference-atlas comparison
is an input. The smoothing need not preserve the continuous family
pointwise and does not claim to be an isometry.

The q=0 case keeps this theorem's uniform rank bound. Empty M is
allowed. Fixing only d0 and leaving the angle variable does not give
L and cannot be substituted. The output is over the explicitly
reordered base B; any return to the original order Z requires its
own actual base and kernel-atlas comparison before being claimed.

## Validation sequence

Freeze successful UT16--20 sources and their original scopes first.
Then compile UT21 and UT22 individually with the existing strict
warning gate, run native axiom queries and audit their same-vector,
same-map formulas. Preserve every failed elaboration and its exact
source snapshot. No new declaration is counted by the fourth or
fifth packet's already fixed reader scope.
