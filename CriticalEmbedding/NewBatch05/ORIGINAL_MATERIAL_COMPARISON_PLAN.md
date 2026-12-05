# Return the constructed material comparison to the original parameter order

## Ownership and dependency boundary

UT24 is the root coordinator's single source
`CriticalEmbedding/NewBatch05/OriginalMaterialKernelComparison.lean`.
The three existing direct agents retain UT22, UT23 and the independent
checks. Claims were read through 7444448294. Main
`c3d6c9fa51784459d99e52f9c9dc6fd025bea538` was synchronized with all
419 changed other blobs matching and no existing Lean, shared control
or owned path changes. This is a consumer of this window's constructed
comparisons, not a replacement for the original geometric held-table
producer or the remaining enlarged-endpoint construction.

The dependency graph is UT17 (same fixed material row) and UT22
(the constructed comparison over the reordered base), together with
UT23 (actual parameter-order transport) and UT20 (actual pullback
composition), followed by UT24. No new cancellation, smoothing,
metric selection or kernel atlas is introduced.

## Complete mathematical interface

Keep precisely UT22's hypotheses: compact Hausdorff boundaryless
smooth M and Theta, finite-dimensional real normed models GM and GT,
the actual smooth real bundle V over M with finite-dimensional Hilbert
model F and its original fiber norms and total-space topology, and
an independently specified smooth positive Riemannian metric g on V.
The interval I carries its genuine Mathlib manifold-with-boundary model.
Let q be a natural number, W=EuclideanSpace R (Fin q), and
Q=EuclideanSpace R (Fin (finrank R F - finrank R W)).

On Z=(M x I) x Theta let

`H : (z : Z) -> V z.1.1 ->L[R] W`

be the actual Hom section from pZ*V to the trivial W bundle. Require
its actual smoothness hH in that Hom atlas and pointwise surjectivity
ho. The fixed marks are d0:I and theta0:Theta; define the same material
row L0(m)=H((m,d0),theta0). Its smoothness and surjectivity are derived
from UT17. The sole cancellation bound is

`finrank R GM + finrank R GT < finrank R F - q`.

The public theorem is
`exists_original_material_kernel_comparison H hH ho d0 theta0 g hdim`.
It installs the original Euclidean-model kernel atlas of H over Z
and that of L0 over M and returns

`exists S : (z : Z) -> ker(H z) equivL[R] ker(L0(z.1.1)),`

and one actual Diffeomorph from the former kernel total space to
`TotalSpace Q (pZ*(ker L0))`. Both total-space models are the original
base model `((selfGM.prod halfSpace1).prod selfGT).prod selfQ`.
The forward formula is `(z,v) |-> (z,S_z(v))`; the inverse formula is
`(z,w) |-> (z,S_z.symm(w))`. Thus the same selected linear family and
its same inverse are smooth as maps of the actual total spaces over
the original Z. No additional final-Hom-section result is claimed
without a separate checked derivation.

No connectedness, orientation, nonempty M, global frame or existing
kernel isomorphism is an input. The specified theta0 supplies the
only needed angular point. The q=0 branch retains this theorem's
uniform rank bound. This theorem does not itself produce H or claim
that the selected comparison is an isometry.

## One selection and two actual changes of order

Put A=M x Theta and B=A x I. Let sigma:Z->B be
`((m,d),theta) |-> ((m,theta),d)`, and p:A->M, s:B->A the first
projections. Invoke UT22 exactly once, retaining its selected S_B,
its inverse and its diffeomorphism Psi_B to `(p.comp s)*(ker L0)`.
Use the proved `modelWithCornersSelf_prod` equality wherever the
boundaryless product model must be rewritten; no definitional
identity of the different corner models is assumed.

Let Ksigma be UT23's actual kernel diffeomorphism from H/Z to Hmove/B.
Let A0 be UT23's ambient material-order diffeomorphism applied to the
actual kernel bundle ker L0. Its target is s*(p*(ker L0)); compose A0
with UT20's pullback-composition diffeomorphism to get C0 from
pZ*(ker L0) to `(p.comp s)*(ker L0)` over the changed base.
Define the final total map by

`Ksigma.trans (Psi_B.trans C0.symm)`.

Define S_z to be that same S_B at sigma(z). The two public evaluation
formulas of UT23 and UT20, and the two formulas returned by the one
UT22 invocation, prove that this total map and its inverse act by
S_z and S_z.symm while returning to the original base point z.
There is no independent second choice of S, reference row or marks.

## Verification and remaining manuscript edge

Prepare the candidate only within the registered source, and compile
only after UT22 and UT23 have true strict successes. Preserve exact
failed source snapshots and raw output before correction. Run the
native axiom query for the one public theorem and independent
same-map consumers with the other material-comparison leaves. These
sources stay outside the fixed fifth UT16--20 scope.

After this comparison, TeX 1546 still needs the actual smooth
surjection from the material kernel W00 to the manuscript's E, its
extension through the actual moving-kernel projection, a uniform
surjective floor, and angular polynomial approximation. Those
geometric and approximation steps are not hypotheses smuggled into
this theorem and are not declared solved here. The global prescribed-
metric embedding theorem remains open.

