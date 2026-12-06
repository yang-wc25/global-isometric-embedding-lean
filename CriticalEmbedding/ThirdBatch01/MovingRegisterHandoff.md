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

## Reusing the same interface after the proposed internal split change

This section is a conditional mathematical handoff, not a new node claim or
an accepted Lean result. It independently checks ThirdBatch02's proposal in
[Issue 1 comment 7463278557](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7463278557)
against the fixed paper commit
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, in particular TeX lines
985–1008, 1051–1085, 1198–1248, and 1305–1434. The final target dimension
remains N = s_n. The proposed internal counts are

    m' = 2n + 1,  q' = N - 2n - 1 = q - 2,
    h' = n + 1 = h + 2,  w' = 2n + 1 = w + 2.

The published R1–R5 declarations quantify over arbitrary finite matrix
indices and the same actual matrix A. They do not contain q, h, or w and
can be reused without changing their statements. The frozen R6 statement
has the same property; its native acceptance remains separate. C1–C2 only
require the mark direction to be finite dimensional, so their parameter
and value spaces also permit this substitution. Constants and neighborhoods
are obtained for the new instance, not asserted equal to earlier ones.

For the n-by-p basic matrix, the determinantal codimension
2(n-p+2) for rank at most p-2 is unchanged. This calculation still requires
the new raw variables to produce the same actual independent basic firsts.
On a fixed basic matrix A of actual rank r, for 0 <= k <= r the
restriction-rank at most k condition still has codimension s_(r-k).
For k >= r that condition has codimension zero. Its nonzero projective witness fee
is at most N-1-s_(r-k), with the empty case treated separately as above.
In all formulas in this section r-k is natural truncated subtraction,
that is, max(r-k,0).
Consequently the conditional net fee is

    b_new + s_(r-k) - N + 1.

Here b_new counts the surviving ordinary squares whose actual firsts remain
independent on the same conditional raw-parameter fiber. Fix the structural
choices, coefficient values permitted as base variables in the preceding
stratification, material and mark data, allowed deletions, basic matrix A,
and ancillary data outside those remaining ordinary firsts. The ordinary
firsts themselves must still vary independently on that fiber. Their final
common election occurs after the bad-set bounds and all required test
families have been assembled; it is not a conditioning assumption here.
Shared primary functions, special master names, protected slots, and
changed or deleted names do not automatically supply additional such
variables. Each counted input must obey its own proper-quadric equation
for the same nonzero Q, and the variations must be independent across all
counted inputs. The relation q' = q-2 alone proves neither b_new = b_old-2
nor the required conditional independence.

There is a useful sufficient comparison when the new layout is proved to
be the very same actual family with two fixed, unprotected ordinary rows
removed. After any common permitted deletion, its restricted rank drops
by at most two on every plane, and b_new is at least b_old-2. Thus an old
restricted-rank bound q-J gives the new bound q'-J. This rank argument does
not require calling an old deletion test on m_*+2 names. In contrast,
directly transporting an all-or-nothing avoidance, inertia, or full-span
conclusion after the two further removals needs its own robustness proof
or the corresponding stronger deletion test. Those conclusions do not
follow merely from the inclusion of the remaining row lists.

The dimension identities become

    s_(n-1) = q' + h',  s_(n-2) = q' + 2.

If the same newly elected family has restricted rank at least q'-J on all
the relevant complex material planes, these identities give
dim_C W_u <= h'+J for u != 0, and dim_C (W_u intersect W_v) <= J+2 for
independent u,v. The +2 comes from the displayed dimension subtraction.
If the restricted rank attains q', the common kernel has dimension two.
Indeed the two readings Q(u,-), Q(v,-) share the scalar Q(u,v), so their
combined rank is at most 2n-1; on any W' of dimension 2n+1 their common
kernel has dimension at least two. An upper bound J would therefore need
a stronger estimate or a redefined J; it does not follow from q'-J alone.

The same-family and all-plane quantifiers remain essential. The reserve,
both complete master lists, prefix choices made before each appended
first, Grassmannian charge, common numerical open set, projection before
real descent, and later detector choice retain the original owners. A
generic choice made separately for each fixed plane does not supply them.
For TeX line 1425 the expression becomes
q'+k_0-N+1-a_0-b_0-2(Delta+1), exactly two below the old expression only
after the new special-rank and ordinary-independence inputs are proved.
This section does not assert those geometric inputs or the final common
election, and leaves Theorem 1 open.

## Native verification of the analytic chart and its real consumer

The fixed Lean 4.35.0 build accepted `registerRestrictionAnalyticPivotChart` and both complex boundary examples. The empty pivot example checks the rank-zero cylinder. The one-dimensional example uses ordinary transpose and computes the selected form coordinate at the constant register `[I]` as `−Q₀₀`. The theorem's axiom query reported `propext`, `Classical.choice` and `Quot.sound`. [Native records](verification/analytic-pivot-native-records.json)

`AnalyticPivotRealChecks.lean` applies the complex theorem to the same chart `e`. Restriction of scalars gives `ContDiff ℝ ∞ e` on the whole ambient space and `ContDiffOn ℝ ∞ e.symm e.target`. The consumer preserves the fixed kernel `Z = ker(p_E|Sym)`, both coordinate formulas, and the image equality for every threshold `k` on the pivot stratum `rank A = r`. Its standalone build exited 0. The original Coefficients owners still supply the real-locus dimension estimate and the common election of numerical and raw data. [Real consumer](AnalyticPivotRealChecks.lean)

The `ThirdBatch01.All` build also exited 0. Its added public import of R6 exports R4 transitively. The R5 dimension theorem remains accessible through the legacy `MovingRegisterKernelDimension` and `KernelChecks` imports while the G4 dimension dependency uses the legacy format. The real consumer is an anonymous example. The package has one new public mathematical declaration, R6. [Release manifest](verification/analytic-pivot-release-manifest.json)

## Projective witnesses on a fixed pivot fiber

Fix the parameters, the register A and a nonsingular selected pivot. For a nonzero complex scalar λ, the R6 fiber coordinates of λQ are (λz, λD); A stays fixed. The forward and inverse formulas on the pivot imply Q ≠ 0 exactly when (z,D) ≠ (0,0). Identifying the rank of the actual restriction with the rank of D additionally uses rank A = r. R4 gives a linear equivalence with the varying kernel of the pullback by A. R6 uses the fixed kernel Z of the pullback by the coordinate inclusion E.

One finite cover on the original symmetric forms uses the open conditions Qᵢⱼ ≠ 0. Divide Q by that entry to obtain Qᵢⱼ = 1. The off-diagonal entries are essential because a nonzero ordinary symmetric form can have zero diagonal. Symmetry identifies the (i,j) and (j,i) choices. Each nonempty slice has translation space the kernel of this entry functional on the symmetric submodule. For an m by m form the slice therefore has complex dimension m(m+1)/2 − 1, using `CriticalEmbedding.ThirdBatch04.GramRegularity.symmetricMatrix_finrank`. The zero-dimensional ambient space has no projective points.

In the fixed coordinates let T be the symmetric readout space. At Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`, `Module.finBasis` (LinearAlgebra/Dimension/Free.lean) and `Module.Basis.prod` (LinearAlgebra/Basis/Prod.lean) give a basis of Z × T. For each nonzero pair, `Module.Basis.forall_coord_eq_zero_iff` (LinearAlgebra/Basis/Defs.lean) supplies a nonzero coordinate. `Module.Basis.prod_repr_inl` and `Module.Basis.prod_repr_inr` read the two factors. The left coordinates cover the full axis ℙ(Z) where z ≠ 0 and D = 0. The inverse representative there is z − p_L(p_C(z)). For a chosen nonzero coordinate functional ℓ, `Module.Dual.finrank_ker_add_one_of_ne_zero` (LinearAlgebra/Dual/Lemmas.lean) computes the dimension of the normalized slice.

For transport on lines use `Projectivization.map`, `Projectivization.map_mk` and `Projectivization.mk_eq_mk_iff` (LinearAlgebra/Projectivization/Basic.lean) on the injective linear fiber maps obtained from the displayed formulas at that same A. `Matrix.rank_smul_of_mem_nonZeroDivisors` (LinearAlgebra/Matrix/Rank.lean) preserves the rank cutoff under a nonzero complex scalar. Apply the original homogeneous held conditions to the reconstructed Q on each slice. C04/T.complexDim and T.realLocus retain the dimension of that actual intersection, its real locus, and the projection estimate. ThirdBatch06 retains the PJ/UP witness and unit-pivot constructions. This handoff adds no Lean declaration.

## Actual basic registers, rank branches and the coupling repair

This is an application audit of R6, not a new claim or an additional Lean theorem. The original Coefficients owners retain C04.2.raw, C05.4, the joint raw election and its real descent. Their [BLUEPRINT](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2afb6a4ed3c42133a1a2fb1052fd686b87d38b0b/CriticalEmbedding/Coefficients/BLUEPRINT.md) and [ThirdBlueprint](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2afb6a4ed3c42133a1a2fb1052fd686b87d38b0b/CriticalEmbedding/Coefficients/Continuation/ThirdBlueprint.md) already record the repair below. The paper references remain the fixed source revision above.

The register in R6 must be the matrix of the same basic scalar firsts at the same material point. TeX 409–411 uses the complete p-column basic family and two disjoint named sublists of width floor(p/5); all three matrices come from that one family, not independently selected basic maps. TeX 785–797, 853–858 and 1193–1196 distinguish these basic functions from the coupled measuring potentials: changing the latter leaves the former, hence this A(x), unchanged at each x. Its rank may still jump as x varies. The character coefficient matrix in a character-lift identity is a different matrix; its image formula alone is not the actual register input of R6. The original `contDiffOn_affineGlobalChartJets` supplies a local smooth family of actual jets. `independentFirstReadout` and `surjective_fderiv_independentAffineFirsts` read and jointly vary a named list on this same family. Combining the basic names and a disjoint ordinary list in one such readout allows one to test variations with the basic block zero and the ordinary block prescribed; separate existential elections do not supply this.

For an actual register of rank r and a cutoff k with 0 <= k <= r, the full R6 fiber is Z × Sym_r, and the bad cone is Z × {D : rank D <= k}. Its nonzero witnesses include D=0 with z nonzero. If b surviving ordinary firsts vary independently after fixing this A and the other ancillary coefficients, the intended complex incidence fee is

    b - s_d + 1 + s_(r-k),       s_j = j*(j+1)/2,

where d is the material dimension. This is a dimension obligation for the actual homogeneous incidence; R6 itself proves the coordinate identity, not that fee. Every ordinary equation is imposed on the same reconstructed nonzero Q. Its real-defined projection, the fee for any moving plane, and the common raw election still require their original producers.

For the complete basic register and its two named subregisters of declared width t, the paper requires r=t or r=t-1: the rank-loss-two test has codimension 2*(n-t+2)>n (TeX 456–460 and 1322–1325). Other dependent registers require their own rank-stratum and independence checks. For these three registers, the recorded repair fixes K_t=floor(0.9*t)+1 before the raw election. On both branches it excludes rank(A^T Q A) <= K_t-1. On the absolute tail where K_t <= t-1, the smaller cone fee is s_(t-1-floor(0.9*t)); it remains quadratic in n for these widths. Taking a separate threshold floor(0.9*r)+1 on each branch does not give the same compact persistence conclusion. The original `MovingRatioNonopen` already holds A fixed with respect to the perturbation and disproves that general inference; `PaddedMovingRatio` also keeps high ambient form rank. These examples do not construct the paper's actual stress bundle or disprove Theorem 1.

After the fixed threshold has actually been purchased on the compact unit stress family, `compactPrincipalMinorMargin` gives one parameter radius and one determinant margin, allowing the selected principal minor to vary. Applying it to a moving stress kernel also requires the actual continuous identification of that kernel, or a suitable kernel-persistence argument. A second possible route proves directly that every new actual kernel vector still annihilates the same surviving ordinary squares: discard the complete funded/special list allowed in this C04.2 count, handle the actual detector receivers by its prescribed deletion list, and prove each retained row is exactly a nonzero scalar multiple of its original square. The same raw parameter, material point and permitted deletion list must occur throughout. A potential identity used to derive equality of firsts must hold for the actual local family, not just in value at one point. Closeness alone does not prove this equality. This coarse deletion budget must not replace the sharper C04.3–5 accounting that retains both full master packages.

Finally, the inverse pivot formulas have an algebraic explanation in addition to their accepted analyticity: on det(A[i,j]) != 0, the inverse matrix is adj(A[i,j])/det(A[i,j]), so the formulas are rational and regular on that pivot open. The dimension/closure argument must use this algebraic structure, the actual homogeneous rank equations and the correct rank branch. An analytic chart alone does not control Zariski-closure dimension. If A is held ancillary data, taking a closure across all A first can enlarge exceptional fibers; the conditional bound must survive the original stratified projection before the smooth jet pullback of TeX 1200–1229. A merely smooth host map A(p), as allowed by the pending R6.F consumer, supplies neither algebraicity nor a real-locus dimension theorem. R6.F preserves that same p and A(p); its native outcome remains UNKNOWN after the original transport loss.

## Accepted local smooth host consumer

R6.F is now natively accepted in `AnalyticPivotFamilyChecks.lean`. For the same map A:P→Matrix M N ℂ, assumed real smooth only on an open O, it constructs the actual chart between P × Sym and P × Z × Sym_r over the pivot open. Both directions keep the original p, so the inverse does not require an inverse, injection or submersion for A. It uses the same fixed Z, selected-column readout and explicit inverse as R6; all rank cutoffs are transported on the exact stratum rank A(p)=r. Empty O and r=0 are included by the original statement, without extra hypotheses.

The proof and exact-body private query both passed their native gates. The only elaboration repair made the source of the final second-coordinate projection explicit. [The manifest](verification/analytic-family-release-manifest.json) retains that failure and the actual successful results; [the identity record](verification/analytic-family-query-identity.json) ties the private axiom check to every byte of this anonymous body. The original lost request still has historical outcome UNKNOWN. This acceptance closes the smooth-host consumer only. The real-defined algebraic incidence, projective and real-locus dimensions, actual surviving names and common parameter election described above remain with their original owners.
