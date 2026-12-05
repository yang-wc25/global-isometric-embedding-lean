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

The coefficient Hilbert model still needs an independently justified unitary
identification with the closure of sphere holomorphic polynomials. This batch's
operator lemma does not itself prove that identification, Toeplitz multiplication
modulo compact operators, equivariant Fredholm index theory, the Koszul index,
projective K-theory divisibility, the real-pencil theorem, or Theorem 1.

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
