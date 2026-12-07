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

## SR1.L — the actual normal-valued path along the raw line

Issue #1 registration: [7470554057](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7470554057). This is a further local application check within TB01.SR1. The root DAG and P01.01.e ownership remain unchanged. The sole planned consumer is `CriticalEmbedding/ThirdBatch01/NormalSprayLineChecks.lean`, containing one anonymous example. There is no planned public name and no canonical source in this phase-one packet. The original SR1 header and uncompiled candidate remain unchanged.

The fixed header is `verification/normal-spray-line-head.lean.txt`: 1155 UTF-8 bytes, Git blob `391a0fa003f6617b94af6e13acbc5fde912a0039`, SHA-256 `ebc197de6a62891c8c506e84e9f5a06c248ff2845be919182fb9db7e78ac0655`. It preserves four independent universes and the same single import. Here `K` takes values in the actual `normalSpace (I := I) f (π y)`. The raw direction is explicitly its ambient inclusion `subtypeL.comp K`; the quantifiers `∀ s, ∀ u` read that same direction, same slow point and same projection. The right side is the actual inclusion of the path formed in the normal subspace.

### Reuse and separation of obligations

The reuse reviewer read 268 canonical Lean sources in Stress, SignedPencils, ThirdBatch06, Foundations and NewBatch05 at `9c79705469d75bd0b7e09bf3881c3f45563f6ecb`, plus the shared claim Issue through 981 comments. No matching all-time consumer was found. The later parent `81ce55f846916a89a064fc4bdc0a5c3a1af677c4` adds only 48 NewBatch10 verification files. The scan and its scope are recorded in `verification/normal-spray-line-phase1-reuse.md`. This justifies a small anonymous application check, not a second public producer.

The existing `referenceNormalFourColumns_fixes` supplies the projection identity on the prescribed included operator. `coefficientRadial` is a linear functional of the second operator. The submodule's inherited inner product and norm, together with `ContinuousLinearMap.coe_codRestrict_apply`, transport the actual initial field and radial equation. `columnEnergy_smul` supplies the square scaling in the normalization. These are applications of the already pinned sources; no new dependency is added to Lake.

The same source import has the previously documented 18-file project closure, consisting of five Stress sources and thirteen GlobalEmbedding sources. This is a project-source dependency count, not an inventory of all recursive Mathlib/Lean sources or loaded native artifacts. The closure and historical upstream records in the earlier phase-one packet remain evidence only for their original sources and runs.

### Small dependency steps, frozen before implementation

1. At the given y set S = normalSpace f (π y), A₀ = (A y).codRestrict S hA, and a = S.subtypeL.comp K. On each of the four basis vectors, inclusion preserves the inner product and A₀ coerces to A y. Thus hK is exactly the vanishing of the ambient coefficientRadial on a.
2. referenceNormalFourColumns_fixes fixes this a; linearity gives the projection of s • a. The ambient radial functional is linear, so it vanishes on s • a. Unfold supportedCoefficientTangent and use the plateau equation to obtain the ambient tangent (s • a).toLinearMap. The radial quotient is zero for every value of R y.
3. Unfold referenceNormalSphereSpray, coefficientSpherePath and energyRadiusFactor. Column energies computed in S and in the ambient space agree since the submodule has its inherited norm. By columnEnergy_smul the energy of the scaled tangent is s² times the energy of K. The affine terms agree after inclusion by linearity. The same scalar times the same vector proves the equality for every s and u, including s = 0.

The three-step text above is the proof agent's exact 1026-byte micrograph, Git blob `740eb797edc6b1ba5f7a9534dac619e70e5ca24b` and SHA-256 `c710e0c42630f4a274abd05b01ad33980755e3d4fd7f6876484f3d592b77c1b5`. It is part of this existing plan; no alternative dependency ledger is created.

### Exact premise boundaries

The normality premise `hA` is pointwise at the same `y` and is used to form the literal codomain restriction. The radial equation is the Frobenius four-column sum in that actual subspace. No operator-norm identity is substituted. The statement has no smoothness, immersion, compactness, positive-dimension, energy-level or rank assumption.

No sign assumption on `R y` is needed for this value identity. The radial quotient has zero numerator, including when its denominator is zero. Both expressions have the same totalized normalization factor. At radius zero both sides are zero; at negative radius the initial factor is -1. The statement does not assert the geometric initial value or velocity without the positive-radius hypotheses needed by the existing derivative lemmas.

This local equality does not itself supply the finite tuple across labels, the marked held rows, full normal-valued compression surjectivity, the Grassmannian derivative, a common neighborhood, the skew exponential action, or a parameter election. These remain with their current owners. In particular, a norm-preserving sphere path is not claimed to equal an orthogonal exponential path for every parameter.

### Execution gates

The exact header, this plan and the independent review must first be published with both coordinators' complete post-publication readbacks. Only after those gates may the proof body be written. After native execution becomes available, the actual explicit consumer target must build, a fresh import must load its actual artifact, and a private same-body copy must report its full explicit type and standard-only axioms. A private query is evidence about its copied declaration and must be accompanied by a byte-level inverse reconstruction to the anonymous source.

At this registration there is no SR1.L body, query, canonical source, native command or native acceptance. The future private audit name is `normalSprayLineAudit`; it is not a public theorem. The original A1 session 90272 remains unknown after transport loss; neither its command nor its controller exit has been observed, and no lock release has been inferred. Recovery must inspect that original state before starting native work. Theorem 1 remains OPEN.

## SR1.L implementation checkpoint 01

After both actual phase-one POSTs of `8631c409e15006d1dac2632ff7e4f2484244f2a5`, proof supplied the original 1155-byte header followed by a 1416-byte body. The complete 2571-byte candidate has Git blob `e1e34e54ed5c8b29a0242f579bcb1fed613da72a` and SHA-256 `9a7215fdf2c87e65dad4f4009bbda0b230759a35adf7e881be8d06ceedd3e6db`. It is archived only in `verification/normal-spray-line-candidate-01/Consumer.lean.txt`.

The 2904-byte private query preserves the complete head/type and body after one private-name replacement. Its Git blob is `6f8ebd1a6644b3044c53306d7b62c964bcd5bf7b` and SHA-256 `8d15cd9a95aaa4cc129c8c292ac02e09cfcc5ad8ad70f150ddffbac1ba3e2b55`. Root, reuse and independent audit checked the inverse reconstruction and the subtype inner/norm/operation interfaces. The original 2321-byte independent static review is preserved. No new premise or public name was introduced.

All native gates remain unpaid: actual explicit consumer build, fresh import, exact artifact provenance, full private type and real axiom output. The selected query requests the same explicit printer options as SR1's second query. Its requests are not outputs. The canonical consumer and query have not been materialized by this archive. The original SR1 and A1 candidates, their frozen signatures, historical results and unknown outcomes remain unchanged.

## TB01.SR1.R — same actual four-column sphere path under the existing rotation

This is the local anonymous consumption edge registered in [7471539713](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7471539713). Its planned canonical file is `CriticalEmbedding/ThirdBatch01/NormalSprayRotationChecks.lean`. It introduces no public producer, alternative global graph or family claim. The original S01/P01.01.e and Installation responsibilities remain with their owners.

### Exact declaration, before any proof body

The complete head below is 735 UTF-8 bytes including its final LF, Git `11444dfab110e2b9fdfd674bf668e80cb9a3c9f1`, SHA-256 `b5c2fde69c6407ddf14803173b51321f5ac4fc6618b7568c380376d14080cf14`. It equals `verification/normal-spray-rotation-phase1-header.txt`.

```lean
import CriticalEmbedding.Stress.NonpolarHeights
import CriticalEmbedding.Stress.SphereHemisphereChart
import CriticalEmbedding.Installation.PulseRotation

open CriticalEmbedding.Stress CriticalEmbedding.Installation
open scoped BigOperators

universe u

example {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ℝ) (hR : 0 < R) (A H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E)
    (hA : (∑ i : Fin 4, ‖A (EuclideanSpace.single i 1)‖ ^ 2) = R ^ 2)
    (hH : coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) A H = 0) :
    ∀ t : ℝ,
      let a := fourEnergyColumns A
      let P := fourEnergyColumns (coefficientSpherePath R A H t)
      PulseRotation.rotation (R⁻¹ • a) (R⁻¹ • P) a = P
```

### Four-step dependency order

The following 1184-byte original plan has Git `d1da7717061207aa9030fcb51790f109a84bf2d0` and SHA-256 `be2c02637d3c234f8bcdbae5969266ef64e086744b2b5a9b47e09b9dba4d9126`.

1. Use throughout a = fourEnergyColumns A and v = fourEnergyColumns H in the fixed PiLp 2 four-column space. PiLp.norm_sq_eq_of_L2 and EuclideanSpace.basisFun_apply identify their squared norms with the physical column energies. From hA and hR infer ‖a‖ = R. PiLp.inner_apply and coefficientRadial give ⟪a,v⟫ = 0.
2. For each t identify the actual P = fourEnergyColumns (coefficientSpherePath R A H t) with hemispherePoint R a (t • v). Use hemispherePoint_smul and the energy identity from step 1. On every coordinate, fourEnergyColumns evaluates the same coefficient on the original basis vector, so the affine term and normalization agree. This step uses no rank or nonzero-tangent condition.
3. The scaled tangent still has zero pairing with a. Apply hemispherePoint_mem at that very P to get ‖P‖ = R and 0 < ⟪a,P⟫. Thus p = R⁻¹ • a and k = R⁻¹ • P are unit vectors and 1 + ⟪p,k⟫ is positive.
4. Apply PulseRotation.rotation_sends_held to p and k. Linearity and R ≠ 0 give rotation p k a = P. The same unit and denominator proofs also satisfy the existing rotation_eq_lineRotation, which certifies the displayed operator as a surjective isometry.

### Reuse, scope and acceptance

The direct imports are existing modules. The exact project source closure has 13 modules (9 target and 4 pinned globalEmbedding), 92426 bytes and 11 internal import edges, plus 3 consumer-to-entry edges. It shares SpherePaths and SphereEvaluation (17995 bytes) with SR1.L; its other 11 modules total 74431 bytes. The 36 direct Mathlib edges name 34 external roots. The source record stops at that boundary and does not establish a complete Mathlib closure or any loaded olean.

The actual norm formula is `PiLp.norm_sq_eq_of_L2` in Mathlib/Analysis/Normed/Lp/PiLp.lean:792–796 at the existing Mathlib pin. Its family argument is explicit. The same basis and inherited real inner product are used in the energy and radial equations. The conclusion fixes the actual P(t); it does not quantify over an independently chosen point of the sphere.

The source header accepts arbitrary real inner-product E. In the intended reference-normal application E is the actual normal fiber; the same normal-valued A/H, R>0 and actual energy identity must be supplied. SR1.L has no positivity or energy premise, so those must not be inferred from its value equality. Its anonymous candidate is not a public theorem available by name. The present check also does not supply the full moving-fiber smoothness, finite parameter election, all-mark compression derivative, rank floor or uniform neighborhood.

The original proof, reuse and independent reviewers agreed on this head before implementation. Only after this phase-one package reaches main and root and independent reviewers complete actual full POST may a proof body be appended. Keep the head unchanged. Native acceptance then requires the actual consumer build, a fresh independent import, a reversible same-body private query with its actual full type and standard-only axioms, and the loaded source/artifact provenance. An anonymous example itself has no retained public declaration to print. Source review or the historical upstream native evidence cannot substitute for these gates.

The phase contains zero bodies, public names or new native invocations. The 04:08 read-only pwd recovery still failed at exec-server capabilities with HTTP 502 before any process output; the original A1 lease's two exit statuses remain unknown, and lock release was not observed. No replacement controller, lock operation or queue was started. The exact main theorem remains OPEN.

### SR1.R implemented candidate — native gates pending

After the published phase-one root POST (04:22:41 UTC) and independent POST (04:23:30 UTC), the 04:24:44 UTC gate allowed the original proof role to append a 2254-byte body to the exact 735-byte head. The complete anonymous source is 2989 bytes, Git `217d5c2865e12969855d3eba0ac60f59451bc17e`, SHA-256 `8eb279346341caea82c251cf5d0f62a379a225544136ba4b628455c704e75815`. It is archived as text in `verification/normal-spray-rotation-candidate-01/Consumer.lean.txt`.

The proof keeps the actual P(t), identifies its physical columns with the existing hemisphere point, proves the unit and denominator conditions using positive R, and applies the existing rotation theorem. The same-body query is 3338 bytes and exactly reverses to the whole source. Its 473-byte binder/type segment and 2254-byte body are unchanged. No source compilation, fresh import, full type or axiom output is claimed.

The companion rank-neighborhood handoff supplies precise existing APIs for the lower rank bound and the compact joint-neighborhood step. The same original family and actual compression must satisfy their hypotheses; no global family construction or owner transfer is included. The current-mount probes recovered neither the original runtime nor the A1 terminal receipts. Their successful read-only process exits are not Lean checks. All remaining native gates and the original all-mark geometric obligations remain open.

## TB01.SR1.O — same full-time spray, whole ambient operator (phase one)

Registered in [Issue 1 comment 7472356765](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7472356765), this complementary anonymous consumer stays inside the existing SR1 plan. The planned canonical path is `CriticalEmbedding/ThirdBatch01/NormalSprayOperatorChecks.lean`. It adds no public theorem and leaves P01.01.e and every foreign owner unchanged.

The exact field is Ω(((t,a),y))=toContinuousLinearMap(referenceNormalSphereSpray f π R χ A a t y). At each original parameter point, the existing finite-domain manifold operator criterion turns evaluation smoothness into smoothness of Ω. The existing joint spray theorem supplies every evaluation at that same point. The micrograph has only these two nodes; no new formula or different family is elected.

Freeze the complete 1669-byte head, Git `18f1e5b6a8800f76cf07b63cadf13cca947823f2`, SHA256 `ed08d0515cd4e03c70f0f896502d386d8da28f74a47862e7ab8842be3baa7646`, in `verification/normal-spray-operator-phase1-header.txt`. The 559-byte two-step graph is stored alongside it. The source table lists all 19 project modules/70349B, 20 internal edges, two consumer imports and 34 direct Mathlib edges to 31 roots. It extends the original SR1 closure by one already available 1316-byte upstream module. Mathlib recursive build inputs and runtime artifacts remain unchecked; pinned Lake dependencies are unchanged.

The ambient CLM target is fixed. The source is the full time/parameter/slow-mark product. Only the reference M has the original finite-dimensional-model, manifold and boundaryless assumptions. Y may have boundary; no finite-dimensional slow model, compactness, normal-valued A, energy or plateau is added. Conversely this statement does not prove smoothness into a varying normal target, actual compression surjectivity or simultaneous parameter election.

The proof body is blocked until the complete phase-one package has both root and independent actual POST receipts on main. Keep the frozen head literally unchanged. Then use the exact generic iff and joint theorem, retaining all original universes and the z.1.2/z.1.1/z.2 parameter order. Actual strict compilation, fresh import, same-body full-type/axiom query and loaded-artifact checks remain required. No body or native invocation exists at this phase.

The current-mount and original A1 observations remain as recorded; neither a missing lock path nor recovered download metadata is an observed old release or a new shared runtime. Continue source integration without creating a duplicate controller or shared lock. The exact main theorem remains OPEN.

### SR1.O implemented candidate — original whole field retained

Phase-one publication e16d0890591e498ae70c2a5cbe9e9f52007f03cc received root actual POST at 05:10:48 UTC and independent actual POST at 05:11:08 UTC. The root gate at 05:11:44 UTC preceded the 212-byte body. The complete 1881-byte source, Git `f366ba4d8d6ab023ab34c50852af88ce3ea76fc8`, SHA256 `060c80f43b197de848bc20ec90b757e8603c537723535d5519fa3d0a6c4c0baa`, is text-only in `verification/normal-spray-operator-candidate-01/Consumer.lean.txt`.

The two proof steps use the original product point z and each fixed u. The finite-domain iff sees the same CLM-valued field as the goal; the joint theorem evaluates the actual spray in the same raw/time/mark order. Conversion to a continuous linear map does not change the underlying function. All 1669 header bytes, including all six universes and every premise, remain unchanged.

The same-body private query has 2230 bytes and reverses to the full source. The 1453-byte binder/result segment and 212-byte body match exactly. The included independent source review is static only; strict native compilation, independent fresh import, actual complete type, effective axiom set and loaded-artifact identities are still unobserved. Original SR1/L/R native status is unchanged.

The companion runtime data handoff records the actual fixed official archive read, separately from any execution. New data does not prove old A1 exit or lock release. No source-level gate here authorizes a new compiler queue. The next full raw-parameter derivative application is still at design/reuse review and remains within the original owner's actual-family obligations until separately registered.

### TB01.SR1.D — full raw-parameter Fréchet derivative at zero

Claim [7473018339](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7473018339) records a complementary anonymous consumer at `CriticalEmbedding/ThirdBatch01/NormalSprayDerivativeChecks.lean`. This entry continues the existing S01/P01 and SR1 subgraph; it does not claim the original all-mark P01.01.e family or its two submersions.

Freeze the exact 1044-byte head, Git `bc2ffb6608064c77949bfbf3e12eb10309487b84`, SHA256 `01cd5bb9af3afbc6a2e42e50b4857c308f4567447ccf30d0e1ecd63064c427d0`. The original 1169-byte micrograph, Git `bb58324bed80d7cac1ff9593f057bc3b8beb498d`, gives the three dependent leaves: package the existing raw-to-tangent linear map as L; identify the entire actual time-one family through the existing four-column coordinate map; apply the hemisphere Fréchet chain rule and identify its derivative with L.

The result quantifies over every same raw parameter a. It assumes only R y > 0 beyond the data needed to define the reference projection. No slow-variable topology, smooth immersion premise, normal-valued base field, base energy equation, cutoff plateau or radial condition is added. The fixed ambient operator space and Fin N are the original ones, including N=0. No geometric normal target, rank condition, compact parameter tube or simultaneous election is obtained by this interface alone.

The project import graph is frozen as 24 modules and 93816 source bytes, 25 internal edges, four entry edges, and 38 direct Mathlib edges to 33 distinct roots. Nineteen previous complete source reads supply 77683 bytes; LocalSphereSpan and the four Hilbert–Schmidt modules supply the new 16133 bytes. The Mathlib recursive artifact closure and loaded facets remain unchecked. Existing Lake pins and aggregate imports are unchanged.

Keep the same header bytes in the proof candidate. First obtain both actual complete phase-one POST reviews on main. Only then may the original proof role write the body. Later acceptance requires real strict compilation, a fresh import, a reversible same-body query with the full explicit type and #print axioms, and actual loaded-artifact verification under the original single-queue contract. None has occurred here. Do not upgrade SR1/O/L/R static candidates or A1 UNKNOWN states. Continue exact-family proof work while shared data recovery proceeds separately.

### SR1.D candidate: unchanged whole-parameter contract

The source keeps all 1044 header bytes and appends 2822 proof bytes. L is the continuous linear version of the existing normal projection followed by chartTangentProjection. For every original raw a, the exact time-one spray is identified with the hemisphere map in the existing Hilbert–Schmidt coordinates. The separate four-column norm formula, two genuine Fréchet compositions at raw zero and continuous-linear extensionality identify the derivative with L. No slow regularity, energy or cutoff hypothesis is added.

The 4223-byte query imports the planned canonical module, replaces the one anonymous token by a private name and adds only the explicit type/axiom requests. Its inverse is byte-exact. The original independent 2183-byte review remains a static review. Canonical Lean files, public names and Lean/Lake runs are still zero; actual type and axioms remain null. Runtime data verification and package source inventories do not discharge these gates.

Phase-one publication and the original five PRE/POST/release receipts are unchanged. Recovered source text was verified against the hashes recorded before the working-state reset. Existing accepted modules and earlier candidates retain their original statuses. Continue through the native gate under a genuinely coordinated execution domain; no new lock or native successor is authorized by this packet.
