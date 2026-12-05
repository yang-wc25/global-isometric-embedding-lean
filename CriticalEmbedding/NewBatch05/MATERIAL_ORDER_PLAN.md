# Original-order material transport

## Ownership and reuse boundary

UT23 is owned solely by the existing reuse/bridge agent in
`CriticalEmbedding/NewBatch05/MaterialOrderTransport.lean`.
The root retains publishing and integration; the existing theorem agent
continues with UT22 after freezing UT21. No new team, compiler queue,
branch, background schedule or descendant agent is introduced.

Claims through 7444122538 were read before this plan. Main
`c84f8c4112ddd864677eb3af7bdbe5b2c76f29e3` was synchronized from
`90cdafb3ad620b7bfffa44d2221b8705de9a9507`: all 86 other blobs matched,
with no existing Lean, root, configuration, pins or own path changes.
The published repository and pinned Mathlib do not provide these two
actual base-changing total-space comparisons. The base permutation
itself is assembled from Mathlib's existing product equivalences and
smooth coordinate projections. UT20 already
supplies pullback composition over one fixed base and remains the
unique producer of that part.

The first actual strict compilation exposed a pinned-API restriction:
`Diffeomorph.prodAssoc` and the relevant `prodCongr` declaration share
one model vector-space parameter across the second and third factors.
They cannot directly instantiate arbitrary interval and angular models.
Keep all original model quantifiers: use `Equiv.prodAssoc/prodCongr`,
the applicable product commutation map and the already proved smooth
projection/product lemmas to establish both directions of this exact
permutation. This is a library signature limitation, not an added
same-dimension hypothesis or a mathematical counterexample. The first
failed source snapshot and raw compiler output are retained.

## Exact parameter permutation

Let M,D,Theta have their stated charted spaces and real models with
corners IM,ID,IT. Put Z=(M x D) x Theta, A=M x Theta, B=A x D.
Let pZ:Z->M, p:A->M and s:B->A be the actual first projections,
with their composite smooth map structures. Write

`sigma((m,d),theta)=((m,theta),d)`

and use its actual smooth inverse with the same coordinate formula.
The source base model is `(IM.prod ID).prod IT` and the target model
is `(IM.prod IT).prod ID`. Their models are not treated as equal.
The identity `pZ = p compose s compose sigma` retains the same
material point in every fiber.

## UT23a: original ambient material pullback

For a real normed model F, original topological fibers V over M and
`FiberBundle F V`, construct

`materialOrderAmbientDiffeomorph F V`

from `TotalSpace F (pZ*V)` to `TotalSpace F (s*(p*V))`, with the two
base models above, each multiplied by the self model of F. It sends
`(z,v)` to `(sigma(z),v)` and its inverse sends `(b,v)` to
`(sigma.symm(b),v)`. No smooth vector-bundle, metric, rank, compactness
or mark input is added. The normed model supplies a zero, so fiber
nonemptiness follows from the existing `FiberBundle.surjective_proj`
without a nonempty-base assumption.

First compare pZ*V with `(p.comp s)*V` over the changed base by UT11's
actual pullback parameter criterion. On both sides the material lift
is literally the same vector in V. Compose with the inverse of UT20's
`pullbackCompositionDiffeomorph` over B to obtain the stated nested
pullback target. The base permutation and the actual total-space
regularity are both proved; fiber equality alone is insufficient.

Expose only this definition and its two evaluation theorems
`materialOrderAmbientDiffeomorph_apply` and
`materialOrderAmbientDiffeomorph_symm_apply`.

## UT23b: original held-kernel atlas

Retain the original finite-dimensional Hilbert model F and smooth
real bundle V, with its original fiber norms and topology. Let W be
an inner-product model; no separate finite-dimensional W hypothesis
is added. Given the actual row

`H : (z : Z) -> V z.1.1 ->L[R] W`,

its smooth Hom-section condition hH on pZ*V into the trivial W bundle,
and `ho : forall z, Surjective (H z)`, define the exact reordered row
`Hmove(b)=H(sigma.symm(b))` on s*(p*V). Derive its actual Hom smoothness
using UT17. This does not require a globally chosen point of D or
Theta: a pointwise use of UT17 may choose the coordinates of the
point being checked, or use its material-lift criterion directly.
Surjectivity is ho at the same original point.

Construct

`materialOrderKernelDiffeomorph F W V H hH ho`

from the original Euclidean-model kernel atlas of H over Z to the
original Euclidean-model kernel atlas of Hmove over B. Both fiber
models are `EuclideanSpace R (Fin (finrank R F - finrank R W))`, but
the base models and actual atlases remain those stated above. Apply
the original `euclideanKernel_param_contMDiff_iff` at each end and
UT23a to the original ambient vector between them. The forward and
inverse maps keep exactly that vector and use sigma or sigma.symm
on the base. Expose the same two `_apply` and `_symm_apply` formulas.

Thus UT23 has six public declarations. No metric, cancellation
inequality, fixed marks or selected kernel comparison is an input.
Its actual kernel transport is distinct from the smooth equivalence
constructed by UT22: it only changes parameter order.

## Subsequent composition and verification

Applying UT23a to the actual fixed kernel bundle over M gives the
base-changing target comparison. UT20 then converts its nested B
pullback to the direct composite pullback used by UT22. Conjugating
UT22 by these actual source and target diffeomorphisms can return to
Z, preserving one selected family S at sigma(z) and its same inverse.
That final composition is not a claimed theorem of this six-item leaf.

Compile the actual source with strict warnings, inspect every native
axiom query and independently check both parameter orders and physical
vectors. Keep failed runs as failures and preserve their source
snapshots before corrections. Keep this scope separate from UT16--20
and from the UT21--22 material-target packet.

