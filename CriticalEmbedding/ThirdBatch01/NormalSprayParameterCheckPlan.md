# Reference-normal sphere spray: parameter-direction consumer

## Scope in the existing graph

Issue #1 comment [7469751935](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7469751935)
registers TB01.SR1, one planned anonymous interface consumer in
`CriticalEmbedding/ThirdBatch01/NormalSprayParameterChecks.lean`.
It uses the actual existing reference-normal sphere family and checks its
reparameterization at a specified slow point. No public theorem, definition,
new parameter family or replacement of P01.01.e is introduced.

The existing `referenceNormalSphereSpray_realizes` chooses one ambient
four-column direction a, then proves all input readings have the requested
time derivative at t = 0. SR1 fixes time at 1 and differentiates the same
actual family in its ambient parameter along s ↦ s • a at s = 0.
The same a still serves every input u. This supplies a small pointwise
consumer step for the original common-family work; it does not assemble
different labels or slow points.

The source manuscript is pinned at
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`. Its slow variable is
y = (x,d) in M × [0,1], while the torus variable enters the marked readings.
The parameter reparameterization here uses an arbitrary type Y and one
specified y; it assumes no topology, smoothness or compactness of Y.

The original Stress and SignedPencils owners retain finite-label assembly,
the literal supported skew rotations, actual compression and Grassmann
derivative identification, joint continuity at the closed pulse endpoints,
the common parameter ball and the final elections. The four-block numerical
and real-locus obligations remain with their current owners. TB01.A1 remains
open, with its fourth dependency-command terminal unknown; SR1 does not
replace or close that claim.

## Complete frozen anonymous header

The following is the full 1023-byte UTF-8 header, including its final LF,
ending before any proof body. Git blob
`bed6b6f531e5a6d1735c1fb5507a22c05c7697d6`; SHA-256
`e3afc939d26163073e0903c51e929de2bcff54bb008e5d90db6a35ef1ea1080c`.
Its single ordinary import preserves compatibility with the upstream legacy
module. The upstream private abbreviations are expanded in the statement.

```lean
import CriticalEmbedding.Stress.ReferenceNormalSphereSpray

open Manifold GlobalEmbedding.Paper CriticalEmbedding.Stress

universe u v w z

example {E : Type u} {H : Type v} {M : Type w} {Y : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {N : ℕ} (f : M → EuclideanSpace ℝ (Fin N)) (π : Y → M)
    (R χ : Y → ℝ)
    (A : Y → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : Y) (hr : 0 < R y) (hc : χ y = 1)
    (K : EuclideanSpace ℝ (Fin 4) →L[ℝ] normalSpace (I := I) f (π y))
    (hK : coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A y).toLinearMap
      (((normalSpace (I := I) f (π y)).subtypeL.comp K).toLinearMap) = 0) :
    ∃ a : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin N), ∀ u,
      HasDerivAt (fun s : ℝ ↦ referenceNormalSphereSpray (I := I) f π R χ A (s • a) 1 y u)
        (K u : EuclideanSpace ℝ (Fin N)) 0
```

## Fine dependency graph

The indices E, H, M and Y have independent universes. Use the existing pointwise plateau and radial hypotheses of referenceNormalSphereSpray_realizes, with its two private Euclidean-space abbreviations expanded in the anonymous header.

1. At the specified y, apply referenceNormalSphereSpray_realizes once to the supplied K. Retain its single ambient parameter a and the complete family of time derivatives indexed by u.
2. For this same a, use the linear map referenceNormalFourColumns and linearity in the second displacement of coefficientRadial to identify the supported tangent for s • a with s times the supported tangent for a. The cutoff, radius, initial coefficient and slow point are identical on both sides.
3. In a local proof fact, compare the two actual operators referenceNormalSphereSpray (s • a) 1 y and referenceNormalSphereSpray a s y. The scalar factor agrees by columnEnergy_smul and the definition of energyRadiusFactor. The affine displacement agrees by scalar multiplication. The existing chartSphereSpray_line verifies the same normalization computation in a different chart model.
4. Evaluate this identity on each input u and transport the already returned time derivative along equality of the two curves. The same a witnesses every input at this y. The conclusion makes no choice of a simultaneous velocity at different slow points.

This is a planned anonymous consumer of the existing reference-normal spray. Its source header has one legacy import. It adds no public declaration and supplies no assembly of labels, local charts, compression or Grassmann derivatives. No proof body, native build or acceptance is recorded.

## Exact assumptions and quantifiers

E, H, M and Y have independent universes. The model and charted-space
assumptions are exactly those needed to refer to the original normal space.
The reference map f need not be assumed an immersion or smooth for this
pointwise parameter derivative. The target dimension N may be zero.

The only additional pointwise data are R(y) > 0, χ(y) = 1 and the displayed
radial orthogonality of the actual supplied normal-valued K to A(y).
There is no premise identifying the energy of A with R², no rank-three
premise, no global normal frame, no surjectivity assumption and no hypothesis
that R or χ is globally positive or smooth. Those may matter to later
geometric applications but are not needed in the existing derivative theorem.

The conclusion is ∃ a, ∀ u, HasDerivAt ... . It must not become
∀ u, ∃ a, ... , and it makes no false claim that one a simultaneously
realizes independently prescribed velocities at all slow points.
The raw parameter is s • a at fixed time 1. Taking the pure ambient
parameter derivative at time 0 would instead differentiate a constant map.

The normalization computation is local to this anonymous proof. It is not a
new public scaling wrapper. The output consists of the original spray values
and the original K, with no replacement curve or unidentified tangent.

## Reuse and ownership review

At main `14eafe9c8df1b9825ab2c647d6be4c1c86dcab16` the original reuse role
read all 47 canonical Stress Lean sources and all 973 Issue #1 comments
through `7469603807`. The local chart spray already has its own line-scaling
theorem. The actual normal spray has the time-derivative theorem, but no
matching ambient-parameter anonymous consumer or precise claim was found.
Original comments `7416628478` and `7416865379` reserve the complete
finite-family application to #6; SR1 leaves that scope intact.
The exact source and historical native evidence are in
[the reuse record](verification/normal-spray-parameter-phase1-reuse.md).
The original auditor's exact static header review is retained in
[its original receipt](verification/normal-spray-parameter-phase1-audit.json).
That review accepts the header for plan review; it is not a publication readback
or a native result.

All edits remain under `CriticalEmbedding/ThirdBatch01/`. The phase-one
publication contains this plan, the exact text header, reuse and independent
reviews, and append-only descriptions in the existing README and INTERFACES.
There is no proof body, canonical SR1 Lean file or new compiled declaration
in this phase. The original three direct agents continue their roles.
Only after root and original audit both fully read back the fixed phase-one
commit may implementation begin.

## Native gates after implementation

The execution environment is offline during phase-one preparation. No native
request is started. Before any later native opportunity, recover the original
A1 session and lease evidence as described in
[the fourth-lease record](verification/affine-point-lease-04/README.md).
Do not infer lock release from missing session metadata or use a parallel
compiler to bypass that unknown state.

The future SR1 validation must use the original shared build lock, unchanged
Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and
globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. First freeze
and verify the actual complete source/import closure; the previous A1 runtime
inventory does not establish that this different consumer's closure is present.

Run an explicit `lake build CriticalEmbedding.ThirdBatch01.NormalSprayParameterChecks`.
Then run a fresh importing query with `lake env lean -j 1 -DwarningAsError=true`.
Because the producer is anonymous, the query must also carry an exactly
reversible copy of its full header and body renamed to one private theorem.
It must import the actual built consumer, print the entire private theorem
type, and run `#print axioms` on that exact copied body. Record the
producer-to-query identity and real loaded-source/artifact provenance.
Use explicit finite printer limits and inspect for truncation. Only the
standard Lean axioms are admissible.

Keep all actual commands, output, failures, exit codes and input identities.
A source-level review or an upstream log does not pay either new gate.
No `All.lean` or aggregate-entry change is part of this phase-one scope.
Acceptance of SR1 would still leave the exact global Theorem 1 OPEN.

## Phase-two source checkpoint

After the actual dual main readbacks of
`c8d493113dfdf21b87d75e2fd12d3a152070561d`, the original proof role
implemented the frozen consumer. The complete candidate is 2626 bytes;
its first 1023 bytes equal the header above and its 1603-byte proof
body is preserved unchanged in both query versions. Original reuse and
independent static reviews found no definite mathematical or API
mismatch. These reviews do not establish native elaboration.

[The candidate packet](verification/normal-spray-parameter-candidate-01/README.md)
contains the exact source, the retired unrun 2980-byte query, selected
2979-byte query with `pp.explicit true`, reversible source identity and
the independent review. There is no canonical implementation or native
acceptance in that archive. Both planned gates and the actual source/cache
provenance checks remain unpaid; A1's original unknown terminal and all
earlier accepted results are unchanged.
