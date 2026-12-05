# Read-only reuse review of original S04a ReferenceEpi

This note records a possible reuse route, not a new claim, Lean theorem,
or completed dependency. `Stress/Phase1/Nodes.json` already assigns
`ReferenceEpi` to original S04a. B05 continues only its registered kernel
comparison leaves. The owner retains both ReferenceEpi and its application
to the manuscript's physical bundles.

## Checked sources and exact numerical condition

- Main inspected and fully synchronized: `fc1d8b4a771cf46c84bb29d8101ff95bddcf4d67`.
- Manuscript: `60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
  TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, line 1546.
- `CriticalEmbedding/Stress/ReferenceSeedAvoidance.lean` already proves
  `exists_parameter_avoiding_linear_marked_family`: one parameter avoids
  zero at every mark in an arbitrary specified subset whenever the actual
  parameter rank exceeds the dimension of the marked manifold. It does
  not require that subset to be open or measurable.
- `CriticalEmbedding/Stress/BundleSupportedVariations.lean` already proves
  `exists_finite_supported_spanning_sections` on the actual smooth vector
  bundle over a compact Hausdorff smooth base. Applying it to a Hom bundle,
  a dual bundle and the source bundle supplies finite global sections
  spanning each fiber; no new partition-of-unity construction is needed.

Write `n = dim M`, `w = rank U` and `h = rank E`. Here `h` is the remaining
target rank, not the number of angular parameters. The desired condition
is the integer codimension inequality `w - h + 1 > n`. The safe
natural-number input is `n + h <= w`; rewriting through natural-number
subtraction requires the separate fact `h <= w`. Without that fact,
truncated subtraction would incorrectly accept `n=0, w=0, h=1`.
In the manuscript `w = 2*n - 1` and `h = n - 1`, so equality in
`n + h <= w` must be preserved. Using all nonzero dual vectors as marks
would waste one dimension and would not justify this exact case.

## Candidate affine-covector reduction

Assume first `h = r + 1`. Choose finite smooth families spanning
`Hom(U,E)`, `E*`, and `U` fiberwise, using the existing theorem. For one
global coefficient parameter `a`, let `A_a` be the corresponding finite
linear combination of the Hom sections. Label all ordered lists of `h`
members of the finite dual family. For a label `j`, a base point `x`, and
`t : Fin r -> R`, put

`ell(j,x,t) = d_(j 0)(x) + sum_i t_i * d_(j(i+1))(x)`.

The displayed finite sum defines the covector on the entire marked
manifold, without division. Division is used only in the pointwise
coverage argument below. The valid marked subset consists of labels whose selected dual vectors
are linearly independent at `x`. On that subset `ell` is nonzero. Every
nonzero covector is a nonzero scalar multiple of such an affine covector:
extract a basis from the finite spanning family, expand the covector,
move a nonzero coefficient to the first position and divide by it.
This pointwise basis-extraction argument remains to be implemented.

Give the finite label set its discrete zero-dimensional smooth structure.
Use the single marked manifold

`Label x (M x R^r)`

with model dimension `0 + n + r`. Mathlib already provides
`ChartedSpace.ofDiscreteTopology`, `IsManifold.of_discreteTopology`, and
`contMDiff_of_discreteTopology`; product models are compared using the
proved equality `modelWithCornersSelf_prod`. Labels introduce no extra
continuous parameter dimension. Smooth dependence on labels can be
proved using finite indicator weights and the existing discrete-domain
smoothness theorem. No new general sigma-manifold construction is needed.

For each mark, the actual linear test on parameters has coordinates

`a |-> (k |-> ell(j,x,t)(A_a(x)(u_k(x))))`.

On the valid subset its rank is `w`: Hom spanning makes
`a |-> ell o A_a(x)` onto `U_x*` (use a rank-one map and one vector on which
`ell` is one), and evaluation on the spanning source family is injective.
Thus the existing avoidance theorem applies with `n+r < w` to this one
marked family and produces one common parameter `a` for every label,
base point and affine coefficient. Separate parameters for separate
labels cannot be identified and would not prove the result.

If `A_a(x)` were not onto, a nonzero annihilating covector could be
normalized into one of those affine charts, forcing every coordinate of
the corresponding test to vanish. This contradicts the common avoidance
conclusion. The resulting same finite linear combination is smooth and
fiberwise onto.

## Boundaries and remaining obligations

The rank-zero target case should be handled separately by its zero map,
without a dimension condition;
the positive-rank route must retain `r = 0`, empty bases, and potentially
empty finite label spaces without adding a global nonemptiness premise.
The proposed argument assumes neither orientability nor connectedness,
and requires no prescribed metric to equal an auxiliary model norm.

This review has not produced a compiled affine-cover lemma, a compiled
rank calculation, a smooth marked test, or the generic epimorphism. It
does not produce the original physical held row, a uniform conorm floor,
the Fourier endpoint, the path selection, or Theorem 1. Those original
nodes remain open and with their existing owners. No new axiom,
unverified typeclass, or desired epimorphism is introduced as a premise
of a purported completed manuscript result.
