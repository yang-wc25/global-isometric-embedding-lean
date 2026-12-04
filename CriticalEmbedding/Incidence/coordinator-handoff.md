# Concrete phase-one cross-window handoff

This supplements the Incidence packet published at
`54a5bea694bb823489625c559856471fe29206f0`. It records a read-only comparison with
the published Foundations, Reference, Stress and Installation packets. It is
not a public-interface freeze and does not introduce shared types, assumptions
or a geometric existence theorem. The ten external labels in
`dependencies.json` remain proposed ports.

## 1. Early names and the later normal realization

Keep `R04.MeasuringSlots` an **early** port: one canonical natural number q,
q distinct names `Fin q`, one designated pulse name, the fixed reference
bundle `Eref`, and one compact interval `I` with positive endpoints. G01's
allocation uses the names and pulse designation. G04 uses the same names and
the same interval on the whole marked base `M × I × T^p`.

`Reference/Checks/Inventory.lean` proves arithmetic, not a normal-slot record.
Reference and Foundations currently order the two factors in q differently;
freeze one definition or explicitly transport `Fin q`. Do not assume the
type indices are definitionally equal because the cardinalities are equal.

The polar realization of normal columns for the actual H2 witness u belongs
to the later application after the Installation H5 debit is known. Reference
leaves L62–64 and L69 describe this later witness; L65–68 and L70 describe the
early pulse and pretesting order. Requiring the later polar realization in
`R04.MeasuringSlots` would feed Installation back into G01/G04. The current
`Reference/InterfaceDraft.lean` does not yet supply a Lean record containing
the slot names, pulse and normal columns.

The positive pulse interval must also cover the empty source case: either use
the already separated empty-source construction, or select any
`0 < dLo < dHi` when all pointwise bounds are vacuous. An extremum over an
empty source is not required.

The pulse must be outside the strong donor inventory. Installation's
`Blueprint.md` identifies the exact reason: TeX 2124–2130 divides donor
coefficients by `2*C`, whereas 2210–2212 makes the normalization `A_C` act
as the identity on the pulse, with no strength-C rescaling. Its actual positive
measured factor remains `D_pulse(d)=d`. All old special donor and five-slot/triple donor names must therefore
be disjoint from the designated pulse; the pulse may still receive a wave.
Our inventory tail gives `16*(q-B) >= 3*n^2 > 0`, hence `B < q`. Embed the
abstract B-name inventory into the q names excluding any fixed pulse. This
uses only the early name set and the inventory count. Equivalently, choose
an unused pulse after embedding the abstract inventory, then retain the same
index throughout every raw test and election. Do not require an attained
geometric layout to prove the abstract inventory bound, and do not choose a
new pulse after the numerical election. This finite-name exclusion is a
constructive repair obligation, not an additional hypothesis on M or g.

## 2. Row relations, actual tensors and the held kernel

`Incidence.Interfaces.combinationLinearMap` maps coefficients of named rows
to a covariant matrix. Its kernel is the space of row relations. In contrast,
`CriticalEmbedding.Phase1.stress_kernel_finrank` consumes a surjective map
from `SymmetricSquare (TangentSpace ... x)` to the q-dimensional target. Its
kernel is the contravariant held kernel W. These kernels are not identified.

The adapter must interpret each symmetric covariant row as a functional on
the existing symmetric-square quotient, prove the coordinate comparison,
and turn row independence into surjectivity of the actual measurement map.
`Foundations/Phase1/TensorInterfaces.lean` supplies the checked
`symmetric_contraction_natural` comparison. It does not construct the smooth
kernel bundle. `CovariantTwoTensorField` and `IsSmoothSymmetricTensor` there
are based on M; the needed marked family has values

```text
b(x, d, theta) : T_x M ->L[R] T_x M ->L[R] R.
Gamma(x,d,theta) : SymmetricSquare (T_x M) ->L[R] R^q.
W(x,d,theta) = ker Gamma(x,d,theta).
```

These are fibers pulled back from M, not symmetric tensors of the full
tangent space of `M × I × T^p`. Smoothness at the endpoints of I must use the
agreed relative or open-neighborhood convention.

For a chart change represented by `A : coordinates_new -> coordinates_old`,
the conventions are `P_new = transpose(A) * P_old`,
`b_new = transpose(A) * b_old * A`, and
`Q_old = A * Q_new * transpose(A)`. The contraction is invariant. A proof
uses the actual chart transport, without a global tangent frame. Only after
surjectivity and this adapter may `stress_kernel_finrank` give
`finrank W = N - q = 2*n - 1`.

The later Foundations follow-up, inspected on main
`5d1613e973d518390a12ff9bbf1e6f24a8d3ff58`, now supplies concrete candidates
for more of this route. `StressBundleCore.lean` defines `symmetricSquareCore`,
`stressBundleCore` and `stressFiberEquiv`, and proves the smooth transition
and pure-product chart formulas. `ProjectionInterfaces.lean` supplies
`contDiffOn_kernel_starProjection`, `map_kernel_of_intertwining` and
`kernel_starProjection_intertwines`. Their inputs still require the actual
smooth surjective row map, and the orthogonal comparison requires isometric
fiber representations. Use these candidates after the public freeze rather
than duplicating their core or projection arguments. This paragraph is a
source/interface comparison; it claims no additional local compilation of
the new Foundations files and no completed global held kernel construction.

`DetectsRelations` currently describes one positive vector D. Its geometric
consumer must use one fixed pulse index j*, with `D_i(d)=1` off j* and
`D_j*(d)=d` on I. One code V, one positive delta, the same names and the same
scalar fields must work for every x, d and theta. An existential code chosen
separately for each d would be a different statement.

## 3. A concrete cross-window cycle to remove

`Stress/Phase1/Nodes.json`, upstream `up:C05`, currently requests quantitative
floors **after coupling**. `Stress.Inputs` consumes that port and supplies
`TrueSection` and `MarkVariations`; these are needed by Installation's
zero-coupling `I01.jointElection`. Installation's final positive epsilon is
then selected by `I01.measuringCoupling`. With the upstream wording left
literal, the resulting graph is circular.

Proposed split for the relevant owners and coordinator:

1. C05 at zero coupling: the actual named masked rows on
   `W^0 = ker Gamma^0`, with common quantitative floors on the prescribed
   marked base. The earlier G04 rank theorem concerns that same Gamma^0.
2. Stress's `TrueSection` and `MarkVariations` on those zero-coupling data.
3. SignedPencils election inside the open, fixed-energy skew family supplied
   by Stress, producing **one final slow section A^0** and all finite signed
   and derivative windows. Conjoining unrelated existential S and P witnesses
   does not produce this joint witness.
4. Select a positive epsilon only after the requested finite orders and all
   strict windows have been fixed; transport the actual kernels and preserve
   the same named rows and the same A^0.

This is a proposal for their files, not an edit or reassignment of another
owner's path. The later part of TeX 1465–1471 can supply a perturbation lemma;
its post-coupling conclusion must not be fed into the zero-coupling election.

## 4. What G05 persistence must actually transport

The generic inverse family `(Id - epsilon*L)^(-1)` is constructed before the
late finite choices. The persistence statement is quantified over a given
finite list of strict tests and finite derivative orders. In its eventual
application the measurement rows form Gamma^epsilon and
`W^epsilon = ker Gamma^epsilon`, over the **same** marked base and tensor
fibers. Kernel continuity and a smooth comparison with W^0 must be proved;
an arbitrary isomorphic bundle with the right rank is insufficient.

One candidate is the polar isomorphism
`U_epsilon = polar(proj_W_epsilon restricted to W^0)`. With a fixed bundle
metric and the near-identity estimates, compare
`C^epsilon_(A^0) composed with U_epsilon` with `C^0_(A^0)` at each requested
finite grade. A local graph construction can instead precede its polar
normalization. Neither construction is yet a proved Lean adapter here.
The signed kernels `ker C^epsilon_(A^0)` require their own continuous or
smooth graph comparison. The same final A^0 is retained when epsilon changes.

Exact Schur zeros and roots are not open conditions. Their witnesses continue
using the supplied transverse-root and inverse bounds, in suitably shrunken
windows. Strict inequalities retain the margins needed for this argument;
openness alone does not preserve an equation at its old root. The producers
of these continuation certificates belong to the signed-window workstream.

The resulting late order is:

```text
zero-coupling joint election
-> Q.requiredOrders (finite J)
-> I01.measuringCoupling (one positive epsilon)
-> I03.preassignedClass
-> instantiate the uniform Q estimate on that class
-> I02.entryTolerance.
```

`Installation/subgraph.json` has this class-before-instantiation structure.
The instruction to price Q before epsilon in `Installation/Blueprint.md`
can only denote the generic estimate for an arbitrary supplied class. Its
actual threshold is instantiated on the class produced after epsilon; it
must not already depend on that unchosen class.

## 5. Freeze boundary and evidence

The published three candidate Incidence modules and all three isolated
algebra proofs were replayed after a complete 35-file remote readback;
`logs/postpublication-build.log` records five successful serial commands.
The algebra prints use only `propext`, `Classical.choice` and `Quot.sound`;
the independent moment numerator check uses no axioms. None proves the
global row construction, smooth kernel adapter or common generic election.

The first unresolved geometric implication for this source interval remains
TeX 361–365. Its raw fixed-plane exclusion and common genuine-jet producer
must be supplied by the Coefficients workstream. The new handoff also names
the actual tensor/slot and late-window adapters needed to freeze the common
graph. `COORDINATOR_REVIEW.md` at
`62a455e528d6780822d5c4f66cdec69dae439cee` expressly remains phase one and does
not authorize shared proof integration. No statement here replaces the
original absolute-threshold, arbitrary-manifold, prescribed-metric theorem.

## 6. Newly published Coefficients ports: method before common election

The Coefficients packet available on main
`b0aec9fa24b1ce8f80379122e81c621344b351a5` makes the raw/attained split
concrete. Its `G.markTests` requires the graph-specific M1 and local-support
tests; its `choice` consumes `G.markTests` and produces one common tuple;
its `G.held` then consumes that tuple. Consequently the first Incidence
packet's `G04.1.nuisance -> C03.GenericScalarFields` prerequisite cannot be
read as requiring the chosen tuple: that would form a cycle with `choice`.

The refined graph introduces `C03.JetSelectionMethod` for the generic
parameter-avoidance and conditional-layout machinery, and reserves
`C03.GenericScalarFields` for the actual tuple selected after every raw test
is registered. Raw M1 now consumes the method. Three new raw leaves are
`G02.4.rawMorse`, `G03.1.rawLoss`, and `G03.2.rawHosts`. They prove, respectively,
individual flag two-jet freedom/generic Morse exclusion, joint original
register rank-stratum tests, and the pre-enumerated short-list transversality
tests. These and M1 precede `choice`; the actual Morse, loss and host
conclusions follow from that **same** choice. There are now 51 internal nodes
and ten proposed external ports; they are still phase-one obligations.

The raw short-list menu has two ranges. For `j <= d`, pretest every exact
rank `b < j` to obtain the later hosts. Also pretest `j <= 2*dPrime` and
`b+2 <= j` for the union of two short supports in TeX 361–363. The latter
feeds `G02.2.unique` as well as the common choice; the host range alone
need not cover this union. Neither range consumes an actual baseline or
a cutoff chosen after the tuple.

The second-jet requirement is material. Coefficients' `T.jet` currently
describes values and first jets. The affine first-order spray does not alone
give the flag Hessian variations needed at TeX 388. The Incidence raw flag
leaf must supply chart cutoff quadratic polynomials and prove surjectivity
for each fixed flag separately before the common selection method is used.

| Incidence port | Concrete Coefficients location | Status and adapter |
|---|---|---|
| `C01.PrincipalPivot` | `Checks/PrincipalPivot.lean`: `CriticalEmbedding.Coefficients.Phase1Check.existsPrincipalPivot`, `eqOfPivotRows`, `sparseFinrankBound`; `Checks/SparseSupport.lean`: `nonzeroColumnCardBound` | Published checked algebra candidates. Adapt indices to `Fin v`, symmetric closed-star support and degree bounds. `reconstructAtPivot` is private; use `eqOfPivotRows`. The general semialgebraic rank-chart dimension theorem is still open. This read-only comparison does not claim an additional Incidence compilation of these files. |
| `C02.FixedRealPlane` | C02.1–4, then C03.4–5 and `choice`; `Checks/GramDifferential.lean`: `gramDifferential` | The derivative is checked there; uniform exclusion for the chosen real `(n-2)`/`(n-1)` plane is not yet a producer. It is distinct from the complex all-plane rank-at-least-17 test. |
| `C02.ShortFirstJets` | C02.1; Coefficients blueprint short-list numerical minor tests | Genuine short-list jet surjectivity after the numerical readings is still open. A derived sum is not an independent function. Full original-register first jets are also needed. |
| `C02.LongSupportBaseline` | C02.5 and later C03 realization | Conditional codimension calculation first, actual common scalar-family property later. Baseline `3*n` spanning does not supply M1's additional `2*n` free firsts and two nuisance outputs. |
| `C02.ComplementOnRankLoss` | C02.5 | Freeze the deficient register, prove independence of the complementary raw rows on its loss set, then extend to a neighborhood after selection. A conditional fiber count is not already a uniform all-point conclusion. |
| `C03.IntegerReadings` | C03.1–3 | Still planned: the same original integer characters, one denominator per master, positive scaling with synchronized shifts and avoidance of the `ac+bd=0` wall. The displayed character interfaces are documentation, not imported Lean declarations. |
| `C03.GenericScalarFields` | `T.jet`, C03.4–5 and `choice` | The same actually chosen tuple after all raw tests, including the graph-specific tests. `C03.JetSelectionMethod` separates the earlier generic method from this later application. No producer is yet proved. |
