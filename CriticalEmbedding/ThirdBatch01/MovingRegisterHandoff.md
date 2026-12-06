# Moving-register handoff: nonzero forms and real smooth charts

This is an interface review attached to the existing R1–R6 work, not a new
claim or a second dependency graph. It was registered in Issue #1 comment
7462012395. It concerns the fixed paper at
60a95780c6dbbfca98a43b67b6837965cf17ff1d, TeX 1322–1335. The original
Coefficients owners retain T.rankCharts, T.fiber, T.realLocus, the actual raw
jet construction, and the common parameter election.

At this review, R1–R3 and C1–C2 were published at
3228ff877023a81e4a83f22b55725fae5d70a810. R4 had one successful build, while
R5 and R6 and their independent consumers were awaiting their current native
gate. None of the mathematical statements below is presented as an additional
compiled Lean declaration. The root, proof agent, and independent audit agent
separately checked the matrix example and the scope of the handoff.

## The nonzero stress condition retains the kernel axis

Fix a rank-r basic matrix A and a nonsingular r×r pivot. The R6 inverse
formulas also hold for a larger-rank A on the same pivot open, but the
identification of the bad cone for the actual p_A uses rank A=r.
Write p_U(Q)=UᵀQU. The R4
coordinates are a linear equivalence between ambient symmetric forms and
Z_A × Sym_r, where Z_A=ker(p_A). In the R6 coordinates the first form space
Z is fixed by the named coordinate inclusion E, and the inverse is

    Q = z + p_L(D − p_C(z)).

Here C consists of the actual selected columns of A and
L=(A[i,j])⁻¹Eᵀ. For this fixed A, both coordinate maps are linear in the
form variables and inverse on the pivot chart. Consequently the condition
Q≠0 is exactly (z,D)≠(0,0). Whenever Z≠0, and before further held
conditions, D=0 and z≠0 is a necessary part of the projective bad set.
Its R6 representative in the
original form space is z−p_L(p_C(z)), which need not equal z.

For the joint family the scalar action is λ·(A,z,D)=(A,λz,λD): it does not
scale A. The coordinate and inverse formulas are equivariant for this
action. Projectivization and the dimension subtraction below are fiberwise
over the same basic matrix A.

For a concrete positive-rank example over ℂ, take

    A = (1,1)ᵀ,  E = (1,0)ᵀ,  L = (1,0),  Q = diag(−1,1).

The selected pivot is 1. The same Q has rank 2, p_A(Q)=0,
z=Q−p_(Eᵀ)(p_E(Q))=diag(0,1), and D=p_C(Q)=0. Moreover p_C(z)=1,
so the displayed inverse returns z−diag(1,0)=Q. The threshold
floor(0.9r)=0 at r=1 therefore includes this nonzero stress. Requiring D≠0
would discard the entire rank-zero-restriction bad set in this example.

High ambient rank does not by itself remove the axis. For n≥2r, let A
include the first r coordinates and take the symmetric form consisting of
r hyperbolic planes between those coordinates and another r coordinates,
with a nondegenerate form on the remaining coordinates. It has rank n and
p_A(Q)=0. A real complement can also have balanced positive and negative
inertia. These examples have not been required to satisfy the actual held
equations. They identify an interface requirement; they are not
counterexamples to the paper or to its elected space W.

## Dimension bookkeeping before the held equations

Continue with the same rank-r A. Let d=dim_C Z and let B be the affine
complex symmetric rank-at-most-k cone
in Sym_r, of dimension b. Before imposing additional held conditions, the
rank bad cone in these coordinates is Z×B. When d+b>0, its projectivization
has dimension d+b−1; the ambient projective space has dimension
d+dim_C(Sym_r)−1. Its codimension is therefore dim_C(Sym_r)−b.

The degenerate cases matter. When B={0} and d>0, the projective bad set is
P(Z). When d=0 and b>0, it is P(B). When d=b=0 it is empty, and a natural
number subtraction must not silently assign it the dimension of a point.
Subsequent held constraints or an ambient rank lower bound can remove some
or all of the set; the preceding equality is for the unconstrained product
cone, not automatically for that subsequent intersection.

If membership in an actual W is also required, retain the condition
z+p_L(D−p_C(z))∈W. Every surviving nonzero point, including the kernel axis,
must be included when charging the independent ordinary-square equations.
The actual base/mark dimensions, deletion lists, chart covers, projections,
and common real parameter election remain required downstream.

## Existing analytic-to-smooth interfaces suffice

The exact Mathlib pin is 56a005855ea17e0b0958f73ec801ae140b0a1679. Its
`AnalyticOnNhd.restrictScalars` in Analysis/Analytic/Constructions.lean
converts complex analyticity to real analyticity on the same underlying
spaces. It needs the compatible normed algebra and scalar towers. It does
not itself need finite dimension or completeness. The standard matrix,
submodule, nested submodule and product instances provide the compatible
real action for the spaces occurring in R6.

The forward analyticity in R6 is on Set.univ, so
`AnalyticOnNhd.contDiff` gives global real C∞ regularity. The target V is
open by the returned OpenPartialHomeomorph. On this set,
`AnalyticOnNhd.contDiffOn` with `IsOpen.uniqueDiffOn` gives C∞ regularity of
the inverse without a new completeness hypothesis. A smooth model chart
whose image lies in V composes with that same inverse using
`ContDiffOn.comp`. These are exact existing APIs; no new generic wrapper is
needed. This review does not claim a compiled R6 consumer of them.

The existing public project consumers are
`CriticalEmbedding.Coefficients.Continuation.lowerDimensionalChartImageNull`
and `nullOfCountableLowerDimensionalChartCover`. Their fixed source is
NullChartProjection.lean, blob 6449e9b81149e755c92e1bb20fb074857a4987e7,
read in full at main 379875e23c58499afe01c5362aa7309fb4ab1fc3. The first
requires one genuine differentiable real parameter chart and a strict
dimension inequality, and proves that its image is null. The second
additionally takes a countable index type and a cover of the actual bad set
by those images. Both permit arbitrary chart subsets without adding a
measurability hypothesis.

For subtype charts the existing alternative is
`CriticalEmbedding.NewBatch01.submersionPredicateChart` and
`CriticalEmbedding.NewBatch01.analyticAt_submersionPredicate_host`, in
Continuation/SubmersionRankChart.lean, blob
c293eb00d94a1acc9b47e8c278834ebdd278b444, also read in full at that main.
The namespace does not contain `Continuation`. The chart constructor needs
the open partial homeomorphism, a predicate on the first coordinate, the
exact global first-coordinate identity, and a subtype seed to totalize the
inverse. The analytic-host theorem additionally requires an analytic model
chart at the chosen point, its actual target membership, and analyticity of
the same ambient inverse at that target point. R6 is ordered A×(Z×T), so
that route would first need
the fixed coordinate permutation to (A×T)×Z. Direct smooth composition does
not need this extra subtype construction.

For a finite-dimensional complex parameter space E, restricting scalars
gives finrank_R E = 2 * finrank_C E on the same underlying space. That operation alone
does not prove the real-locus dimension estimate for a complex projected
incidence set. The real-defined algebraic or analytic structure, real
descent, actual cover, and the common parameter choice must still be supplied
by the original owners. No endpoint or Theorem 1 closure is asserted here.
