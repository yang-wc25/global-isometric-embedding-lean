# B04: Hardy commutators for the real-pencil obstruction

This new batch complements original window 6. It does not replace its P02 claim.
The only owned prefix is `CriticalEmbedding/NewBatch04/`.

## Fixed sources and intake

- Target intake: `a862fc21c96dc7041e485a5c4f620df6d0a19391`.
- Mathematical source: `global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
  `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`,
  blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`.
- Source lines 1684–1698; original blueprint node `P02.02.b`.
- Claim: Issue 1 comment `7440947288`. Original 100 comments and the subsequent
  B01 quadratic-detection claim were read before registering this claim.
- `AGENTS.md` and `claims/` are absent from the inspected target tree.
- The shared DAG is unfrozen. All these modules remain outside the public entry.

## Local graph frozen before implementation

| Node | Exact output | Inputs | Owner |
|---|---|---|---|
| B04.H1a | Complex `lp` diagonal continuous linear maps and isometric coordinate embeddings | pinned Mathlib `lp`, orthogonal families | reuse/definitions |
| B04.H1b | Multi-index degree, coordinate raising, Hardy weighted shifts and their actual adjoints | H1a, finite sums, square root | reuse/definitions |
| B04.H2 | Diagonal and off-diagonal coefficient identities and decay, with the constant layer handled separately | scalar arithmetic, `m >= 1`, actual degree bounds | root |
| B04.H3a | Finite-support diagonal operators are compact; uniform finite-support approximations give compactness | H1a, pinned compact-operator closure | proof |
| B04.H3b | The degree multiplier `(degree alpha + m)^(-1)` is compact for positive `m` | H1b, H3a, finiteness of bounded multi-indices | proof |
| B04.H4 | The actual commutator is `(delta(j,l) I - S_l S_j*)` composed with the degree multiplier, hence compact | H1b, H2, H3b | independent reviewer |
| B04.A | Fresh-process exact signature and axiom audit, including `m=1` and degree zero | all preceding proved declarations | independent reviewer/root |
| B04.H5a | Thin API adapter for original window 6's compact commutator/word/norm-limit producers | SignedPencils.P02.CompactCommutators; Mathlib compact ideal operations | root, original producer owned by window 6 |
| B04.H5b | Actual normally ordered Hardy monomials multiply modulo compact operators | H4, H5a, actual shift commutativity | proof |
| B04.H5c | The same shifts satisfy the exact sphere relation `sum S_j* S_j = I` | H1b, normalized weights | reuse/definitions |

The graph is acyclic. `H3a` imports only the generic operators; `H1b` does not
import compactness. H4 uses the very same continuous linear shifts constructed
by H1b. No premise may assert the commutator identity or its compactness.

H5 was added after checking the subsequent claims of all ten new windows and
the original window 6 continuation. New B03 owns the separate compact-parametrix
to Fredholm bridge; this batch supplies the preceding compact-error calculations
and does not duplicate B03 CP1–CP4. H5 remains isolated from public integration.

Subsequent overlap check: original window 6's working tree gained
`SignedPencils/P02/CompactCommutators.lean`. B04 immediately relinquished the
duplicate general word/multiplication/norm-limit implementations and made H5a
an adapter to the original producer. The source was initially an unpublished
local snapshot. Original window 6 has now published it in main commit
`6625cb0f0b998ada37c46741b9f28c1e6d3fa75f`, blob
`bbdaf2cf120212bf3e0d43ac19f96f61741ce115`; B04 fetched and compared its complete
contents with the local snapshot. The original file is never part of B04's
payload. The initial core still contains the eleven independently audited
modules; the adapter and its consumers get a separate complete validation.

The follow-on algebraic Koszul nodes K1 and K2 were registered in Issue comment
`7441344793` after another claims check. Their precise preimplementation graph,
actual object definitions, proof targets, and analytic boundaries are in
`KOSZUL_PLAN.md`. They do not replace original window 6's Fredholm/index work.

## Reuse and scope

The existing lakefile already pins Lean 4.35.0, Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679` and the public parallelizable export
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. This batch introduces no dependency.
The existing REUSE inventory for JanetCartan and SphereEversion was read; their
geometric local endpoints do not supply this operator lemma and are not copied.
The old export endpoint assumes extra geometry and is not used to prove the new
global target. Mathlib is reused at exact declarations, not via an asserted
axiom or unchecked typeclass.

The coefficient-to-sphere unitary prerequisite is proved in the separate M4
packet below, using the same actual monomial normalization and probability
measure. The original operator lemma alone did not prove that bridge.
General continuous-symbol compact errors, equivariant Fredholm index,
the Koszul harmonic kernel, projective K-theory divisibility, the
real-pencil theorem and Theorem 1 retain their own proof obligations.

## Verification policy

Record actual commands, exit codes, source hashes and raw output. Inspect
`#print axioms` for the proved declarations only. A successful default build of
the existing target definition does not prove the new modules or Theorem 1.
Only the root publishes, against freshly inspected main with expected SHA and
`force=false`, and reads every changed file back. No branches, descendant agents,
scheduled reports or automated wakes are created.

## Continuing ownership and precise leaves

K3's genuine degree projections are registered at 7441470401 and planned
in DEGREE_PLAN.md. K2b's actual same-degree primitive refinement is
7442152057 (KOSZUL_PLAN.md); K3b's strong finite-degree exhaustion is
7442290051 (DEGREE_PLAN.md). N1–N3's actual normalization/injective polynomial
map/algebraic tensor intertwining are 7442082660, with N2 dense range
7442196394 (NORMALIZATION_PLAN.md). The scalar and finite-product Gaussian
moments for sphere normalization are M1, 7442290051 (SPHERE_MOMENT_PLAN.md).
Each plan precedes its corresponding implementation.

B03 alone produces CP14/14e, CP15, and CP16 (finite exterior Hilbert factor,
finite-factor Hilbert tensor isometry/completeness, and tensor compactness).
B04's later duplicate K4 was withdrawn and removed from publication scope;
OWNERSHIP_CORRECTIONS.md gives exact claim times, code status, and reuse
direction. No unpublished B03 source is imported by this continuation.

## Third packet and the sphere realization edges

N1 -> N2 -> N3, K2 -> K2b, K3 -> K3b, and Mathlib Gaussian/Pi integration
-> M1 are the six independent production modules of `BridgeAll`. Their
37 exact public names have individual/group native checks; the combined
check and parent reproduction have separate actual receipts.

M2a–c were registered before implementation at Issue comment 7442799892;
`SPHERE_REALIZATION_PLAN.md` fixes the actual measure objects and interfaces.
M1 -> M2a transports the actual product Lebesgue measure to complex Euclidean
space. Mathlib positive-radius density/Gamma -> M2b computes the radial
moments under `volumeIoiPow (2*m-1)`. M2a + M2b + N1 -> M2c uses the full
measure-preserving angular/radial decomposition to prove the probability
sphere diagonal moment. These sources are not counted in the 37-name packet.

B03 additionally retains CP17's actual exterior-degree Hilbert projections
and CP18's parity-coordinate/action identification. B04's subsequent
total-degree and harmonic-kernel calculation consumes those producers and
keeps their proof obligations separate.

## Actual sphere and bounded Hilbert nodes

The fourth packet contains only M2a/b/c, M3a/b and K5a/b, seven sources and
48 public declarations. M2's actual ambient Haar transport and polar
moments were fixed in SPHERE_REALIZATION_PLAN.md (claim 7442799892).
M3's actual phase-preserving rotations and cross Gram formula, and K5's
full tensor differential/adjoint, were fixed before code in
SPHERE_ORTHOGONALITY_PLAN.md and HILBERT_KOSZUL_PLAN.md (claim 7443202285).
Their source, query and combined build evidence are in
SPHERE_KOSZUL_MANIFEST.json. The same six B03 CP14/15 files were read in
full from commit 551883148319e1b8760d36deb85f3b2c50b9b72f, with exact byte
and Git-blob agreement recorded in CP14_CP15_REUSE.json. No unproved
Hilbert completion or adjoint law is imported as a premise.

M4a/b/c is separately registered in 7443469029 and fixed in
POLYNOMIAL_SPHERE_PLAN.md: actual polynomial evaluation into sphere L²,
exact polynomial Gram/norm/injectivity, then extension on its actual Hardy
closure. K6a is separately registered in 7443569602 and fixed in
KOSZUL_SQUARE_PLAN.md: the exact same Dirac square with the negative
commutator-times-contraction-after-creation error, then its positive-m
identity-subtracted form. Neither implementation is part of the fourth
48-declaration packet.

On the B03 request at 7443552005, B04 confirmed at 7443624618 that B03 is
the unique producer of the two generic square-zero Hilbert energy/kernel
leaves. B03 registered CP20 at 7443667955. B04 will consume the immutable
published result for its actual operator and total-degree harmonic analysis;
it does not duplicate those generic leaves. CP16 tensor compactness and
CP17–19 exterior degree/parity remain B03's unique modules. Original window
6 retains the final parity/Fredholm/index and real-pencil assembly.

## K7 bottom leaves, frozen before implementation

The latest fresh intake for these two leaves is main
`c3d6c9fa51784459d99e52f9c9dc6fd025bea538`: all 1028 foreign source/control
entries match published Git blobs, the 324 published B04 paths are unchanged,
and the complete 347 Issue comments were inspected through `7444394110`.
There is no AGENTS.md or claims directory in that fixed tree. The original
three direct agents continue; no additional agent or scheduled process is used.

| Leaf | Public declarations and actual output | Dependencies and producer |
|---|---|---|
| K7a `HomotopyWeights.lean` | Eight names: the real totalized weight `(k+m-1)/(k+q)`, its nonnegative/upper bounds for positive m, vacuum zero, and the actual Hardy weighted diagonal with its apply/single/norm formulas | Existing H1 `weightedDiagonal`; original reuse agent; full interfaces in HOMOTOPY_WEIGHTS_PLAN.md |
| K7b `HardyDerivative.lean` | One name: the actual partial derivative of every polynomial monomial is `(k+(m-1))` times the true Hardy adjoint on its normalized coefficient image | N1/N2 normalization and H1 adjoint single formulas; original proof agent; full interface in HARDY_DERIVATIVE_PLAN.md |

The degree `k` is the input Hardy exponent degree. The weight bounds permit
every natural exterior-degree index q. Positive m is required for those
bounds and the diagonal operator; the scalar definition and its vacuum-zero
formula include m=0. A coordinate j itself excludes m=0 in K7b. Neither
leaf asserts that unnormalized differentiation is bounded. The actual
tensor homotopy, its identity on the completed space, its vacuum projection
and harmonic-kernel result require separate downstream proofs.

B03's newly registered CP21 is the unique producer of the generic actual
Hölder L-infinity/L2 multiplier adjoint. B04's later sphere Toeplitz work
will consume it; these two K7 leaves do not reproduce that producer.

K7c is the separately frozen HILBERT_VACUUM_PLAN.md: six declarations in
`HilbertVacuum.lean`, owned by the root. They define the same constant single
tensored with the actual exterior unit, prove norm one, and prove that the
actual differential, its true adjoint and their Dirac sum kill that vector.
The sixth declaration, added before production code, gives its exact empty-blade
tensor coordinate formula for reuse by K7e. All six include m=0.
The initial fresh main was c3d6c9fa51784459d99e52f9c9dc6fd025bea538;
Issue comments were rechecked through 7444457374 (350 total). This is the
vacuum inclusion only; the reverse harmonic-kernel inclusion is still open.

## Direct test-vector route to the harmonic kernel

The independent mathematical review identified an alternative that avoids
proving commutation of total-degree projections. K7a/b continue independently.
The following next two leaves were fixed in full plans before source code.
Fresh main 65098f81cc11a8cfa7ca03aca12137fb846bb605 has 1040 verified foreign
source/control entries and the same 324 published B04 paths. All 353 Issue
comments were read through 7444485147. No original or new-window producer
was found for these concrete Hardy statements.

| Leaf | Exact output and dependency chain | Owner |
|---|---|---|
| K7d `KoszulEnergy.lean`, one declaration | For every coefficient single and actual q-form, `(k+m) D² y = (k+q) y + δδ* y`; K6a exact square + H4 scaled commutator + K1 actual number/CAR + K5 true adjoint | Original proof agent; KOSZUL_ENERGY_PLAN.md |
| K7e `KernelCoordinates.lean`, two declarations | Actual first-slot inner product is the CP15 coefficient, and vanishing of all positive-total-degree test coefficients reconstructs the scalar multiple of the same vacuum; CP15 + K7c exact coordinate formula | Original reuse agent; KERNEL_COORDINATE_PLAN.md |

K7d uses complex scalar casts and retains its actual exterior-power membership
premise; q is not bounded artificially. Its positive δδ* term and the j,i
commutator order are fixed. K7e is valid for all m, including zero; its
vanishing-coefficient premise is explicit and must be produced by the later
Dirac-kernel theorem. That later theorem pairs K7d with a harmonic vector and
uses B03 CP20; it is not yet claimed as proved by the coordinate lemma.
The existing B03 CP22 actual Hilbert/algebraic grading projection bridge is
not duplicated. Original window 6 retains the final Fredholm/index use.

## Fifth packet: exact completion and compact-error boundary

The fifth packet imports M4a/b/c, M5a/b/c and K6a/b, exactly eight sources
and 30 public declarations. M5 and K6b were registered at 7443830079:
SPHERE_TOEPLITZ_PLAN.md fixes the actual Holder multiplier, orthogonal
compression, norm bound and coordinate intertwining; KOSZUL_COMPACT_PLAN.md
fixes genuine compactness of the same Dirac square error. The immutable
CP16/17 sources at 221eb7596850b2416b6cf672b6581335b1846b23 were read in full
with exact local/remote bytes and Git blobs, recorded in CP16_CP17_REUSE.json.
M4 + M5 sends the same sphere coordinate to the original Hardy shift;
K6a + H4 + CP16 proves compactness without any compactness premise.
TOEPLITZ_KOSZUL_MANIFEST.json records all actual strict/native/combined gates.

K7a/b are registered at 7444410132, K7c initially at 7444471375 and its
six-name refinement with K7d/e at 7444515495. All plans preceded production.
Their implementations and later kernel result are excluded from the fifth
30-declaration packet. The five plans included here are design and ownership
records, not additional mathematical completion claims.

## Actual kernel conclusion and continuous-symbol approximation

K7f is registered at 7444617356, with its full single-node graph in
HARMONIC_KERNEL_PLAN.md. It proves the exact kernel statement for the same
Dirac operator in every natural dimension, using K7d positive-degree tests,
fixed CP20 to obtain the adjoint equation, K7e actual coordinate reconstruction,
and K7c vacuum annihilation. Its public signature has no coefficient-vanishing
or compactness premise. Its implementation is subsequent to the fifth packet
and requires its own genuine source/Lake/native gates.

M6a is frozen in SPHERE_COORDINATE_DENSITY_PLAN.md: one declaration in
SphereCoordinateDensity.lean, owned by the root. The star algebra generated
by the same actual sphere coordinates is dense in C(ComplexUnitSphere m, C).
Literal coordinate separation and pinned Mathlib's star Stone–Weierstrass
theorem prove it directly, for every m including the empty sphere at m=0.
This is density of the generated star algebra in the continuous sup norm;
it does not claim that holomorphic polynomials are dense in ambient sphere L2.
The remaining actual mixed-symbol and compact norm-limit bridges reuse
B03 CP21 and original window 6's existing generic tools, respectively.
Fresh main is 50c28530118568bcde126f9ff333e96c4bf8db12; its 1065 foreign
source/control entries and 438 published B04 paths have been verified.
All 370 Issue comments were read through the fifth publication at 7444782173.

## Exact coordinate words and the concrete exterior grading

The next two producers were independently reviewed and frozen before either
production file existed. The fresh fixed intake is
e19957e9f5d92c1286939be12f3b3b935d4cffa4: 1074 foreign source/control entries
match their published Git blobs; the 438 previously published B04 files are
unchanged in the tree. The 375 Issue comments through 7444901203 were read.

M6b is SphereCoordinateWords.lean, four public names, owned by the original
reuse agent. SPHERE_WORDS_PLAN.md fixes the actual continuous coordinate-word
symbol, invariance of the same Hardy closure, its unitary intertwining with
the existing holomorphicWord, and the exact right-word product law
T_(f W_a) = T_f T_W_a for arbitrary continuous f. The right factor remains
a holomorphic word. B03 CP21 is still unpublished at this intake: the three
prospective adjoint/mixed-symbol names in the plan remain a later unclaimed
leaf and are not released for production.

K8 is HilbertKoszulParity.lean, six public names, owned by the original proof
agent. HILBERT_PARITY_PLAN.md fixes the actual operator I_H tensor Lambda(-id)
and its self-adjointness, square, oddness on delta and Dirac, and positive
vacuum. Every declaration includes m=0. This is the very same full-fiber CLM
on the right of B03 CP18's published parity transport theorem. The root read
all four CP18/19/scalar files in full at immutable 7c9e53c85b32a9cd14019ade16807e8ee0967d7a;
CP18_CP19_REUSE.json records exact bytes and Git blobs. Production imports
only module-compatible HilbertVacuum and ExteriorScalar. Legacy CP18/19
remain available to the original-window consumer and are not duplicated.
The distinct joint involution on both factors and the final equivariant
Fredholm/index and real-pencil assembly remain separate obligations.

Neither new source belongs to the seven-source K7/M6a aggregate. No additional
direct agent, descendant, branch, schedule or automatic wake is introduced.

## Released CP21 and exact normal-symbol span

B03 published CP21 in 8b64fcae5097893c918758075c4a1e99a55d1535. The root and
original independent reviewer each fetched both full immutable files. Their
exact bytes and Git blobs match CP21_REUSE.json. The unique theorem is the
actual adjoint_holderL_mul on arbitrary-measure RCLike Lp infinity symbols,
with no extra measure premise. The next fixed intake is
db3a1cfb7ea284317f7ef3f8c1497778f1bf0f51, 1109 verified foreign source/control
entries, 438 unchanged published B04 paths, and 382 Issue comments through
7444999451. No new producer was found for the following concrete bridges.

M6c now releases the three signatures already frozen in SPHERE_WORDS_PLAN.md.
The original reuse agent owns SphereNormalSymbols.lean: specialize CP21 to
the same continuous sphere multipliers, take the true orthogonal compression
adjoint, then use M6b and the same unitary to identify the exact mixed symbol
star(W_beta) W_alpha with the existing normalMonomial beta alpha. Only the
right holomorphic word is known to preserve the Hardy space; the final
projection on the arbitrary left symbol is retained.

M6d is SphereNormalSymbolSpan.lean, owned by the original proof agent after
K8 is frozen. NORMAL_SYMBOL_SPAN_PLAN.md precedes its production and fixes
two all-m statements: equality of the coordinate star algebra's submodule
with the span of the actual normal symbols, and density of that span in
the same continuous sup norm. Mathlib's StarAlgebra.adjoin_eq_span reduces
the first to a Submonoid.closure_induction with two finite coordinate lists;
the second reuses M6a. No new symbol definition, unique representation,
Stone-Weierstrass proof or compactness theorem is introduced.

Both producers and their native queries are excluded from the sixth packet.
Their final two-variable compact-error limit continues to use original
window 6's published compact_multiplicative_defect_of_tendsto.

## Seventh concrete compactness and involution packet

CONTINUING_NODES.md records the preimplementation graph for M6e and K9 and the new A10/M7 successors. SPHERE_COMPACT_SYMBOLS_PLAN.md and JOINT_INVOLUTION_PLAN.md were frozen before Issue 7445246773 released their four sources. M6e1 transports H5 compactness through the same actual Hardy unitary and uses M6d binary span induction; M6e2 uses M6d uniform density and original window 6's norm-limit compactness. K9a is the actual (-1)^degree multiplier; K9b combines it with the existing K8 exterior grading without repeating that finite exterior proof.

The eight-source aggregate here comprises M6b/c/d, K8, K9a/b and M6e1/2: 32 exact declarations, all with actual source/Lake/native checks and a successful common build/query. CONTINUOUS_PARITY_MANIFEST.json and its independent audit fix this scope. It is separate from the sixth packet's twenty declarations. The latter is now immutable at 51681b9c78719bddd0a582f88438f776152a0541 and has passed the 1733-file empty-build/289-name reproduction.

Fresh 51681b9 and all 411 comments through 7445492793 were checked before Issue 7445550202 registered A10a/b seven names and M7a/b five names. ANTIPODAL_PULLBACK_PLAN.md and SPHERE_MATRIX_TOEPLITZ_PLAN.md were frozen while all four production paths were absent and independently reviewed. A10 uses M3 -1 rotations, actual Mathlib Lp pullback and the same U on normalized polynomial singles. M7 uses scalar M6e, the existing rectangular block compactness and CP15 actual Hilbert coordinates. Their implementation and verification files are excluded from the present 32-name packet. CP23 and generic projection naturality are not duplicated; the three A10c covariance candidates remain deferred pending fixed CP23 publication.

## Eighth actual antipodal and matrix packet

Issue 7445550202 released A10a/b seven names and M7a/b five names only after the complete ANTIPODAL_PULLBACK_PLAN.md and SPHERE_MATRIX_TOEPLITZ_PLAN.md were frozen with all four source paths absent. The original reuse and proof agents implemented these disjoint scopes; the original reviewer independently checked the actual math and twelve native outputs. The joint AntipodalMatrixAll build and exact query are now passed and bound in ANTIPODAL_MATRIX_MANIFEST.json.

The same R is the actual negative-sphere pullback, the same U determines its coefficient sign, and the same true compressed scalar operators define every rectangular matrix entry. Tensor transport uses CP15's existing complete finite-factor model; it introduces no artificial Hilbert structure on the ordinary product. This closes those concrete dependency edges and contributes twelve distinct names after the previously published 321.

CONTINUING_NODES.md fixes the disjoint successors: K10 three names (Issue7445780956) for tensor coordinates and the exact exterior symbol of D, M8 five names and A10c three names (Issue7445840424) for identity/parametrix and actual antipodal covariance. The latter was released only after immutable CP23 full readback. CP23_REUSE.json and FREDHOLM_PARAMETRIX_REUSE.json bind the exact original producer files; neither generic theorem is duplicated. Only plans and reuse records for those successors belong to this packet. The exact global main theorem and original index/pencil/geometric assembly are still open.
