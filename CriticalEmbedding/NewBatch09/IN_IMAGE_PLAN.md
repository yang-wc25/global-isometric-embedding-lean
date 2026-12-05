# In-image coefficients for the actual finite normal shape rows

This graph is fixed before implementation. Intake read all 307 Issue #1
comments through 7443787126, including the B08 forcing-supported cutoff
registration 7443786361. Main is the fully read-back B09 publication
`120685f9871f2ea2749b47fc8d7c8286dee0f8dc`. Every output below stays in
`CriticalEmbedding/NewBatch09/`. The five FR sources remain in their own
finite verification batch; their success is not assumed by this plan.

The manuscript steps are TeX 2521–2526, 2586–2595 and 3055–3058 at the fixed
source commit. The limited objective is to produce the actual coefficient
field and complete normal strain when the forcing genuinely lies in the
image of the actual normalized shape rows. Producing that image condition
or uniform inverse budgets remains with the geometric/Q04 owners.

## Existing assets and nonoverlap

* `GlobalEmbedding.Paper.frame_gram_inverse_identities`, source Git blob
  `4a80c1e315f31fed761aeaf7d51d5e7bb4c42e05`, already supplies the actual
  Gram left inverse and range projection. Reuse it directly.
* `GlobalEmbedding.Paper.smooth_frame_gram_coefficients`, source blob
  `a658accdd330ad2938cc5dc1b8fa8c99f552b7f8`, supplies arbitrary-order
  smoothness of that actual inverse on the pointwise injective locus.
  There is no new pseudoinverse or smooth-inversion proof.
* Mathlib `EuclideanSpace.equiv`, continuous evaluation and
  `LinearMap.BilinForm.ext_basis` give the complete ordered-slot reading
  and its injectivity. Existing `PhysicalResidualBounds` (blob
  `7eff55c7f5992afb8a093f0bf3e90a8384e088e0`) already uses the same basis
  expansion. Do not reprove matrix reconstruction.
* FR1's `normalizedNormalShapeRow` is the actual absolute divided row;
  FR2's `finite_normal_strain_eqOn` supplies the full literal normal field
  identity with factor minus two.
* Original `free_smooth_pairing_lift` solves the adjoint pairing equation,
  and Installation.TangentLift concerns the actual tangent lift. Neither
  is renamed as this finite normal-row synthesis problem.
* B08 retains its covector cutoff, forcing support and row-coefficient
  interfaces. SignedPencils retains its general true-kernel normal lift.
  Original Q01/Q03/Q04, mean inversion, global localization and frame
  production are untouched.

## Frozen graph and sole file owners

| Node | File / owner | Exact mathematical contract |
|---|---|---|
| IL1 | `Normal/BilinearEntries.lean` / reuse | A continuous linear reading of every ordered pair of Euclidean basis vectors; prove the reading injective, including n=0. |
| IL2 | `Normal/ShapeRowSynthesis.lean` / root | Form the actual continuous linear synthesis from coefficient space E q to the complete tensor, then compose IL1. Derive regularity of this operator field from the actual row regularity. |
| IL3 | `Normal/InImageCoefficients.lean` / proof | Apply the existing Gram inverse to define the half coefficient, prove exact reconstruction and uniqueness only on the actual image, and produce arbitrary-order coefficient regularity. |
| IL4 | `Normal/InImageNormalStrain.lean` / root | Instantiate IL3 with the actual IL2 operator and the actual forcing tensor. Produce its coefficient field and the same finite normal displacement, then prove its full normalized strain equals minus that forcing. |
| IL5 | `Normal/InImageChecks.lean`, `IN_IMAGE_AUDIT.md` / independent audit | Exact signatures, actual queries for every public declaration, empty dimensions/families, same-field/sign checks, and explicit limits of image and uniformity assumptions. |

Edges: Mathlib -> IL1; FR1 + IL1 -> IL2; pinned Gram identities/regularity ->
IL3; IL1/2/3 + FR2 -> IL4; all actual declarations -> IL5.
The original three direct agents continue. Only the root runs the finite
shared compiler queue. No descendant, new team, branch, schedule or timer.

## IL1–2 fixed definitions

Write Form n := E n →L[R] E n →L[R] R and
Entries n := EuclideanSpace R (Fin n × Fin n).

```text
bilinearEntries n : Form n →L[R] Entries n
(bilinearEntries n T) (i,j) = T (single i 1) (single j 1)
Function.Injective (bilinearEntries n)
```

Public names are `bilinearEntries`, `bilinearEntries_apply`, and
`bilinearEntries_injective`. This is a faithful linear reading, not an
isometry from the operator norm or a declaration of a Hilbert structure on
Form n. Its target has the actual existing Euclidean inner product.

For U : Fin q -> E n -> E p, use the existing actual rows S_i:

```text
normalRowSynthesis mu F U x : E q →L[R] Form n
normalRowSynthesis mu F U x e = sum_i e_i • normalizedNormalShapeRow mu F (U i) x
normalRowEntryMap mu F U x =
  (bilinearEntries n).comp (normalRowSynthesis mu F U x)
```

IL2 public names are `normalRowSynthesis`, `normalRowSynthesis_apply`,
`normalRowEntryMap`, `normalRowEntryMap_apply`, and
`contDiffOn_normalRowEntryMap`. The last result takes a genuine
`ContDiffOn R k` hypothesis for each actual row on O, for any k : Nat-infinity-omega.
It produces the regularity of the whole actual operator field; it does not
assume that regularity as its conclusion. A finite-dimensional coefficient
domain does not require any nonempty index type.

## IL3 fixed public signatures

Let E be a finite-dimensional real inner-product space and H a complete
real inner-product space. The parameter X is any real normed space.

```text
halfFrameCoefficient A w :=
  (1/2 : R) • ((A.adjoint.comp A).inverse (A.adjoint w))
```

`twice_map_halfFrameCoefficient A w hA hw` has hA : Injective A and
hw : w in range A, and concludes 2 • A (halfFrameCoefficient A w) = w.

`halfFrameCoefficient_unique A w hA hw he` concludes
e = halfFrameCoefficient A w from he : 2 • A e = w.

`contDiffOn_halfFrameCoefficient` takes A and w of class k on O and
pointwise injectivity of A on O, and proves the actual displayed coefficient
field of class k on O. Here k : Nat-infinity-omega is unrestricted. No open-set
hypothesis or image hypothesis is needed for this regularity statement.
The image condition is essential for exact reconstruction, not for defining
or differentiating the chosen Gram formula.

## IL4 actual generated displacement

Define `inImageNormalCoefficient mu F U W x` to be IL3 evaluated at
`normalRowEntryMap mu F U x` and `bilinearEntries n (W x)`.
Its public regularity theorem is `contDiffOn_inImageNormalCoefficient`.
The inputs are the actual row regularities, W regularity and injectivity of
the actual entry operator at every point of O.

`twice_normalRowSynthesis_inImageNormalCoefficient` uses actual injectivity
and actual membership of entries(W x) in the range of that same operator.
IL1 injectivity turns the reconstructed ordered entries into the full
operator equality 2 • normalRowSynthesis(...)(coefficient) = W x.

`inImage_normal_strain_eqOn` uses open O, F C2, each U_i differentiable and
normal to the actual derivative throughout O, the actual rows and W C1,
and the above actual injectivity and image conditions on O. It first
produces C1 of the displayed coefficient field, then sets

```text
N(x) = sum_i (inImageNormalCoefficient mu F U W x)_i • U_i(x).
mu^-1 • normalMixedTensor F N = -W on O.
```

This is the same constructed N on both sides of the FR2 identity. No
independent coefficient or desired strain identity is supplied as a premise.
The factor one half and negative sign follow the manuscript's e0 convention.
For a positive forcing strain one must apply the result to minus that forcing.

## Required boundaries and audit examples

All assertions are local to O. Empty O, n=0 and q=0 remain admissible.
If q=0, actual image membership forces W=0. If n=0, injectivity of the
zero entry map rules out a nonzero coefficient space. No artificial
Nonempty or positive-dimension assumption is inserted. The algebraic
mu=0 convention is not a geometric isometry claim.

The source rows are actual absolute normalized shapes. They are not
new-minus-old rows. The full operator retains both ordered slots. Image
membership already forces any symmetry that the actual rows possess;
it does not assert that every tensor belongs to the image.

A different auxiliary inner product can change an off-image projection:
for L(t)=(t,0) and w=(0,1), the standard metric gives unhalved coefficient zero,
whereas the positive metric [[1,1/2],[1/2,1]] gives coefficient 1/2.
The corresponding half coefficients used in IL3 are zero and 1/4.
On the actual image, injectivity makes the recovered solution unique.
Thus this package makes no claim that its off-image Gram projection is
the paper's chosen stress-metric projection, and no cross-chart norm
comparison follows automatically.

Injectivity and Ck regularity give no uniform inverse price. The independent
rows diag(1,0), diag(1,epsilon) represent diag(0,1) using coefficients
(-1/epsilon,1/epsilon). Those coefficients become unbounded as epsilon
tends to zero. Actual singular-value reserves, inverse jet tables, the
forcing's image condition, global mean construction, localization and
the Q04 joint estimates all remain explicit upstream obligations.
