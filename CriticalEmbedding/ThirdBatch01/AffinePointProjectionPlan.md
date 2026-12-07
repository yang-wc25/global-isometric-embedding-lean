# Affine points in a constructible spectral projection

Status: phase one, a declaration to prove. No proof body or native invocation
belongs to this plan. This leaf extends the existing project graph in
DEPENDENCY_GRAPH.md and ThirdBatch01/README.md; it does not introduce a
separate claim ledger.

## Scope and intended consumers

TB01.A1 supplies exactly one public theorem in
`CriticalEmbedding/ThirdBatch01/AffinePointProjection.lean`, under namespace
`CriticalEmbedding.ThirdBatch01`. Given a constructible subset of the prime
spectrum of a finite polynomial ring over an algebraically closed field K,
it identifies membership of a given affine point in the spectral coordinate
image with the existence of actual K-valued witness coordinates over the
same point.

The original Coefficients tool T.complexDim can use this identification after
a spectral Chevalley argument. ThirdBatch06's registered NI1 incidence uses
the same sum of retained and witness coordinates and gives an exact
point-membership test for fixed rows and a fixed cubic witness. Once NI1 is
actually accepted, A1 can turn its spectral image into a genuine witness for
those same rows. NI1 is a published phase-one plan at this intake, not a
compiled dependency of A1. A1 imports only pinned Mathlib.

The original Coefficients and SignedPencils owners retain their actual
polynomial families, moving data, projectivization, projection dimension,
fiber estimates, real loci and elections. A1 neither constructs their
incidence nor proves Chevalley's theorem again. The R6 cofactor/graph and
dimension handoff in Issue 7462361183 is unchanged.

The fixed manuscript is
60a95780c6dbbfca98a43b67b6837965cf17ff1d,
`papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`,
blob c823daa54a9eac94ac2c2fc5926082c84ab415ab. The source applications include
the finite complex incidence elections and the cubic witness at lines
1605-1617. This generic algebraic bridge is not an assertion that those
applications or Theorem 1 are closed.

## Complete frozen declaration header

The following block has 960 UTF-8 bytes, including its final LF.
Git blob: f6c171bd9a87f203e221659ffec13c90c7540e7a.
SHA-256: 1ce74c524c5f8f31bc9c39f9f08787c6540d831e9ad6203252baec27586116d5.
It ends before the future proof body and is not an axiom or a compiled
declaration. Private implementation lemmas may precede the public
declaration, but the imports, universes and complete public statement are
fixed. No public helper name is planned.

```lean
module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Spectrum.Prime.Jacobson
public import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet

@[expose] public section

namespace CriticalEmbedding.ThirdBatch01

universe u v w

/-- A spectral projection over a fixed affine point has a witness with coordinates
in the same algebraically closed field, retaining every given base coordinate. -/
theorem pointToPoint_mem_comap_rename_image_iff
    {I : Type u} {J : Type v} {K : Type w}
    [Field K] [IsAlgClosed K] [Finite I] [Finite J]
    (S : Set (PrimeSpectrum (MvPolynomial (I ⊕ J) K)))
    (hS : Topology.IsConstructible S) (x : I → K) :
    MvPolynomial.pointToPoint (k := K) x ∈
        Set.image
          (PrimeSpectrum.comap
            (MvPolynomial.rename (R := K) (Sum.inl : I → I ⊕ J)).toRingHom)
          S ↔
      ∃ y : J → K,
        MvPolynomial.pointToPoint (k := K) (Sum.elim x y) ∈ S
```

## Fine dependency graph

| Step | Reused input | Exact obligation |
| --- | --- | --- |
| A1.1 | pointToPoint, singleton vanishing ideal, aeval_rename | Naturality for coordinate forgetting; identify the comap of an assigned point with its retained tuple. |
| A1.2 | exists_constructibleSetData_iff | From an existing spectral witness in S, choose one actual basic piece V(g) minus V(f) containing it. An arbitrary constructible S is not assumed locally closed. |
| A1.3 | maximality of a singleton vanishing ideal, isClosed_singleton_iff_isMaximal, continuous_comap | Intersect that piece with the closed fiber over the given point x. Prove local closedness and nonemptiness using the original witness. |
| A1.4 | the Jacobson instance for the finite polynomial ring, nonempty_inter_closedPoints, eq_vanishingIdeal_singleton_of_isMaximal | Obtain an ambient closed point in the same piece and fiber, and realize it by one tuple z over K itself. |
| A1.5 | membership of X i minus C (x i), aeval_rename | Prove z (Sum.inl i) = x i for every retained coordinate. Set y j = z (Sum.inr j) and identify z with Sum.elim x y. |
| A1.6 | A1.1-A1.5 | Prove both implications of the frozen public equivalence; the reverse implication uses the supplied witness tuple directly. |
| A1.audit | the compiled public declaration and a fresh importing query | Print the complete type and actual axiom set. Check the fixed header, no placeholders/custom axioms, and exact input/output identities. |

The reuse list is from Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679, already pinned by the repository.
The primary source modules are Nullstellensatz, Spectrum.Prime.Jacobson,
Spectrum.Prime.ConstructibleSet, Topology.JacobsonSpace and
Algebra.MvPolynomial.Rename. No new package or toolchain change is needed.

## Premises and boundaries

The coefficient field and value field are the same K. Algebraic closure is
essential: over the real numbers, the nonempty spectral zero set of T^2+1
projects to the unique empty-coordinate base point but has no real-valued
witness. A1 is not complex-to-real descent.

Constructibility is also essential. The singleton consisting only of the
generic point of Spec K[T] projects to the empty-coordinate base point but
contains no evaluation point. The proof must choose a locally closed piece
inside S, not replace S by its Zariski closure.

The types I and J have independent universes and only Finite instances. No
ordering, enumeration, nonemptiness or positive dimension is assumed. S may
be empty; either coordinate type may be empty. The given x is retained
literally. In particular the proof cannot first choose a new base point and
identify it merely up to specialization or a field extension.

## Ownership and publication gates

The three original direct agents performed reuse, proof-route and independent
reviews. The independent claim review reached main df8fa802bbecfa3a8505d123d200b11d85b96fdf
and Issue #1 comment 7467394448 (946 comments); no exact earlier claim for A1
was found. NI1 comments 7464723785 and 7464821985 reserve fixed-point
membership and explicitly leave projection to later work. UP1 and the
original T.complexDim/real-locus tasks retain their recorded scopes.

Only ThirdBatch01 paths may change. The phase-one packet contains this plan,
its exact text header, the two reviews, and append-only entries in the
existing README and INTERFACES. The previous R6.F publication receipts may
be archived unchanged in the same useful packet. There is no canonical A1
Lean source or body in phase one.

The root registers this exact statement in the existing Issue, publishes
against fresh main using expected_sha with force=false, and obtains full
fixed-commit readbacks from both root and the original independent auditor
before authorizing a proof body.

## Native verification after implementation

The root alone serializes execution under the existing shared build lock
/workspace/shared/critical-lean-build.lock. Record the real lock acquisition,
the unchanged Lean 4.35.0/Mathlib pins, source hashes before and after, every
actual command, exit code and complete output. No second team or automated
wake-up is introduced.

Required proof gate: an explicit `lake build
CriticalEmbedding.ThirdBatch01.AffinePointProjection` followed by a fresh
importing `lake env lean -j1` query with `#check` on the full public
declaration and `#print axioms` on its actual name. Use explicit finite
printer limits, universes and deep terms; inspect output for omissions
rather than equating printer settings with complete output. The observed
axioms must contain only the standard Lean axioms. Retain every unsuccessful
attempt. A default root build only checks the target proposition and cannot
substitute for this proof gate or establish Theorem 1.

After acceptance, the public module may be added to the existing All import
and the explicit aggregate target checked. Scope-specific success leaves
the exact global theorem and all unapplied geometric obligations OPEN.

## Phase-two candidate checkpoint

The phase-one fixed commit `dbc9e07595ec15adac5900fee0d6786b0c3684bb` passed root and independent full readback before the proof body was written. Its original POST records are preserved in `verification/affine-point-candidate-01/`. The body keeps the exact 960-byte head and the three fixed imports. It is archived as `Producer.lean.txt`; the importing query and separate Chevalley consumer are also text candidates. None is presented as compiled.

Actual preparation and per-link activation of an isolated ten-package validation runtime both returned wrapper 0 and passed separate physical readbacks. The original shared lock was then attempted once at 2026-12-07 00:32:34 UTC: wrapper exit 75, zero native commands, no session or queue. The precise wrappers, all original scripts and their unrun revisions, all source/cache inventories and independent checks are preserved in the two complete compressed archives. The runtime checkpoint explains the chronology and outstanding native gates. Acceptance still requires the producer build, full importing type/axiom output, independent review, and only then aggregate integration. The separate NI1 consumer handoff does not claim NI1, its polynomial dependencies, moving right-pair charts or real descent as completed. Theorem 1 remains OPEN.

## Subsequent reuse and native continuation

The immutable candidate checkpoint is 7b005bd31fb811a56b41317bd4b61b3259284c88. Two subsequent single nonblocking lock attempts, at 00:59:24 and 01:23:41 UTC on 2026-12-07, each actually returned wrapper 75 with commands empty and no session. A1 has not run a producer, importing query or axiom command. The complete original receipts, static API review and unexecuted first-command verifier are retained in [verification/affine-point-reuse-02](verification/affine-point-reuse-02/RuntimeContinuation.md). The frozen 960-byte public header and 4,160-byte candidate remain unchanged.

The new source handoffs use existing closure, polynomial and Coefficients Sard/selection interfaces. No A2 wrapper or new DAG node is introduced. The actual constructible incidences, fiber dimensions, real strata, local retractions and common all-mark rotation family remain with their original owners. The next actual validation opportunity must preserve the held-input identities and use the recorded sequential missing-dependency targets before the A1 gates.

## Fourth opportunity: guard passed, first dependency terminal unknown

The next explicit opportunity, `affine-projection-lease-04`, acquired the original
lock at `2026-12-07T01:45:18.254099+00:00`. Its read-only input verifier actually
returned exit 0. The controller subsequently recorded submission of
`lake build +Mathlib.RingTheory.Artinian.Ring`, after which the executor became
unavailable. Neither that command's exit nor the controller's exit was collected;
release of the lock is unobserved. A1's producer and importing query were not
submitted. [The exact retained tool observations](verification/affine-point-lease-04/README.md)
keep both terminal states UNKNOWN and specify recovery of the original records
before any later validation opportunity. No A1 or aggregate gate is paid.

The fixed-model compact-mark neighborhood is already a direct consequence of
the existing Stress quantitative surjectivity theorem. The
[common-neighborhood handoff](CommonRotationNeighborhoodReuse.md) records its
use and the varying-coordinate and closed-pulse boundary. It introduces no new
claim, public declaration or replacement for the original actual parameter-family
and election obligations.
