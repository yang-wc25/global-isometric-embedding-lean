# Twelfth verification packet for material operator norms

## The four source paths

Use the 64 NewBatch05 Lean sources frozen by the eleventh packet. The planned twelfth scope adds precisely these four top-level Lean paths under `CriticalEmbedding/NewBatch05`, yielding **68 selected sources**. Eleventh-packet verification checked 13 targets, 4,156 jobs and 185 cumulative native queries. Its raw runner inventory contained 65 paths because the pre-existing UT35 draft was already visible. The 64 selected path/hash pairs are the inheritance map. [Eleventh manifest](verification/packet11-manifest.json) · [Scope comparison](verification/packet11-lake-scope-01.json) · [Final selection audit](verification/packet11-final-selection-audit-01.json)

| Added path | Role and source binding |
| --- | --- |
| `OperatorNormContinuity.lean` | UT35. Continuous operator norm on the actual real Hom total space for two continuous Riemannian bundle structures. Strict production SHA-256 `0acf599f255d1ee7ed7a2a025a0b5703c5e26c747efc2f354986aab5f214d283`. [Source](OperatorNormContinuity.lean) · [Original registration](verification/operator-norm-continuity-registration-01.json) |
| `PullbackHomAtlas.lean` | UT36. Arbitrary parameter-dependent operator between the genuine pulled source and target, compared to the same operator in the material Hom atlas. Strict production SHA-256 `eb735d64762a484c8ab0dd39299f799b98ced09ce724ede4d61c62a76112db40`. [Source](PullbackHomAtlas.lean) · [Original registration](verification/pullback-hom-atlas-registration-01.json) · [Four-run audit](AUDIT_PULLBACK_HOM_ATLAS.md) |
| `ChecksMaterialOperatorNorm.lean` | One independent reader containing **both** prescribed-metric consumers. The authenticated C1-only stage is `c381cd296c81b7b69151373fe957cc8061f0359d1de5d2a392d81edcb21c1ebd`. The final combined source must have its own verified digest. C1 plan `832f41eaf4228bb78d19d93dc29d7541aaa7f9dd96344b5c6a08acc4ea3f9b52` and C2 plan `ec95d7cce7bb4c77f738102af3f2c966f0378ed226d50badc25da55bafe644ad` supply the complete approved heads. [C1](MATERIAL_OPERATOR_NORM_CONSUMER_PLAN.md) · [C2](MATERIAL_OPERATOR_DIFFERENCE_PLAN.md) |
| `AllMaterialOperatorNorm.lean` | Proposed aggregate. It has exactly the three imports below, in this order, and introduces no declaration. The file, hash and successful compilation are future gates at this planning checkpoint. |

```lean
import CriticalEmbedding.NewBatch05.AllTorusSmoothness
import CriticalEmbedding.NewBatch05.OperatorNormContinuity
import CriticalEmbedding.NewBatch05.PullbackHomAtlas
```

The combined reader imports the two producers, UT11's existing pullback criterion and Mathlib's smooth section arithmetic. C1 starts with a continuous map into the original material Hom, installs two given continuous material metrics on the original fiber topologies and reads the resulting norm of the same operator. C2 starts with an operator over two real pullbacks; UT36 supplies its map to the material Hom. For the two marks it lifts both evaluations to **the same** pullback of that material Hom, subtracts there, returns the result to the material space and uses C1. The resulting scalars are jointly continuous, with zero two-mark error on the diagonal. The hypotheses supply the full operator. The packet does not depend on a selected physical epimorphism, a bound uniform on a compact set, a positive angular radius, or an additional proposed UT37. [Original material distinctions](PULLBACK_HOM_ATLAS_PLAN.md) · [Exact marked contract](MATERIAL_OPERATOR_DIFFERENCE_PLAN.md)

## Native query gate

The strict whole-file combined reader and its independent review must cover the following four fully qualified native `#print axioms` queries, each exactly once in the final four-query output. Each must resolve to `propext`, `Classical.choice`, `Quot.sound` only. The two successful producer queries and the earlier two-query C1 stage are prior evidence. They do not separately add to the cumulative counter. Record **185 + 4 = 189** only when the final combined reader actually exits zero with these four results. The canonical integration and publication statuses are tracked separately.

1. `CriticalEmbedding.NewBatch05.continuous_hom_bundle_opNorm`
2. `CriticalEmbedding.NewBatch05.contMDiff_pullback_bundleHom_iff_material_lift`
3. `CriticalEmbedding.NewBatch05.ChecksMaterialOperatorNorm.continuous_material_opNorm_of_prescribed_metrics`
4. `CriticalEmbedding.NewBatch05.ChecksMaterialOperatorNorm.continuous_material_marked_opNorm_and_difference`

## Actual pre-integration history

The following eleven native invocations already have their own receipts, raw output and source snapshots. The first UT35 producer run emitted a diagnostic `sorryAx` after a failed elaboration. Its actual exit was 1. The accepted source and independent reader both returned 0 and printed the standard three axioms. The UT36 concrete reader also proves that `L(x,t)=t • id` is smooth in the pulled Hom and gives distinct operators at `(0,0)` and `(0,1)` over one material point. The C1 source bytes are identical across its two producer attempts; the first isolated module search failed to find the UT35 object. Preserve this failure and the subsequent successful use of the actual input object.

| Stage | Run | Exit | Seconds | Source-level result and evidence |
| --- | --- | ---: | ---: | --- |
| UT35 | producer 01 | 1 | 10.308814 | Wrong argument in the pinned Hom coordinate criterion. [Receipt](verification/operator-norm-continuity-source-01.json) · [Raw](verification/operator-norm-continuity-source-01.log) |
| UT35 | producer 02 | 0 | 7.164038 | Correct ring homomorphism and explicit model/fiber arguments. [Receipt](verification/operator-norm-continuity-source-02.json) · [Raw](verification/operator-norm-continuity-source-02.log) |
| UT35 | import 01 | 1 | 7.438435 | Typeclass failure in the zero-fiber test. [Receipt](verification/operator-norm-continuity-reader-01.json) · [Raw](verification/operator-norm-continuity-reader-01.log) |
| UT35 | import 02 | 0 | 4.306902 | Universal type, ordinary real line and zero-fiber tests passed. [Receipt](verification/operator-norm-continuity-reader-02.json) · [Raw](verification/operator-norm-continuity-reader-02.log) |
| UT36 | producer 01 | 1 | 14.226810 | Strict linter found two unused section variables on the private coordinate lemma. [Receipt](verification/pullback-hom-atlas-01.json) · [Raw](verification/pullback-hom-atlas-01.log) |
| UT36 | producer 02 | 0 | 14.833505 | Private lemma omitted those two variables. The registered public header passed. [Receipt](verification/pullback-hom-atlas-02.json) · [Raw](verification/pullback-hom-atlas-02.log) |
| UT36 | import 01 | 1 | 11.604129 | The concrete test used unresolved field notation on a local model notation. [Receipt](verification/pullback-hom-atlas-independent-01.json) · [Raw](verification/pullback-hom-atlas-independent-01.log) |
| UT36 | import 02 | 0 | 6.591073 | Universal header and the two different marks at one material point passed. [Receipt](verification/pullback-hom-atlas-independent-02.json) · [Raw](verification/pullback-hom-atlas-independent-02.log) |
| C1 only | source 01 | 1 | 0.209339 | Missing module object in the isolated import directory. [Receipt](verification/material-operator-norm-c1-source-01.json) · [Raw](verification/material-operator-norm-c1-source-01.log) |
| C1 only | source 02 | 0 | 4.986949 | Same source bytes elaborated with the recorded UT35 input object. [Receipt](verification/material-operator-norm-c1-source-02.json) · [Raw](verification/material-operator-norm-c1-source-02.log) |
| C1 only | import 01 | 0 | 8.271346 | Fresh independent import verified the C1 stage. [Receipt](verification/material-operator-norm-c1-reader-01.json) · [Raw](verification/material-operator-norm-c1-reader-01.log) |

The C1 historical reader used checked `OperatorNormContinuity.olean` SHA-256 `57f0d705754a3857e13629155f381fec2aba675271861503cf9062c5c8bf1ab4` and C1-only `ChecksMaterialOperatorNorm.olean` SHA-256 `9f1f7448d4c98543f815048ccab0f26d98f1c3103eef27cc5cc075b8d94b3014`. UT36's successful native object is `e46cc66189bd4b8815ff28560ce0df569034ed2ee5d4151f347b0bfcfe5bef99`. The final C1+C2 object will be a different-stage artifact. When collecting dependencies, bind each run to its own source snapshots, object inputs, source/object outputs where recorded, exact command, raw output hash, pins and reader bytes. Canonical Lake objects may have different bytes from a direct Lean object compiled from the same verified source. Record the two hashes at their respective stages. [C1 fresh-import receipt](verification/material-operator-norm-c1-reader-01.json) · [UT35 source and import audit](AUDIT_MATERIAL_OPERATOR_NORM.md) · [UT36 source and import audit](AUDIT_PULLBACK_HOM_ATLAS.md)

## Exact fourteen-target canonical invocation

Use the previous canonical command as the base. Replace its first aggregate with `AllMaterialOperatorNorm`, insert `ChecksMaterialOperatorNorm` immediately afterwards, and retain all other targets in their previous order, including the root. The resulting exact command is below. The planned gate requires a real completed Lake command with all 14 target arguments and a zero exit. Isolated prebuilds, native direct compiler checks, or the verified 13-target predecessor do not supply this result. [Original 13-target receipt](verification/packet11-lake-01.json)

```sh
lake build \
  CriticalEmbedding.NewBatch05.AllMaterialOperatorNorm \
  CriticalEmbedding.NewBatch05.ChecksMaterialOperatorNorm \
  CriticalEmbedding.NewBatch05.ChecksTorusSmoothness \
  CriticalEmbedding.NewBatch05.ChecksTorusApproximation \
  CriticalEmbedding.NewBatch05.ChecksMaterialFloor \
  CriticalEmbedding.NewBatch05.ChecksMetricOperators \
  CriticalEmbedding.NewBatch05.ChecksHomAngle \
  CriticalEmbedding.NewBatch05.ChecksMaterialComparison \
  CriticalEmbedding.NewBatch05.ChecksFullKernelComparison \
  CriticalEmbedding.NewBatch05.ChecksKernelChain \
  CriticalEmbedding.NewBatch05.ChecksCancellation \
  CriticalEmbedding.NewBatch05.ChecksNext \
  CriticalEmbedding.NewBatch05.Checks \
  CriticalEmbedding
```

## Gates for freezing and publication

1. Freeze the approved registration/readback for the C2 addition to the same reader and the aggregate before implementation as applicable. Preserve the C1-only snapshot and receipts. Record the exact final C1+C2 bytes, the successful complete native four-query run, the independent source/hash/axiom review and every intervening failure. Record the actual aggregate content and its digest.
2. Verify the exact 68-path map against the formal eleventh-packet readback when available. Bind the previous manifest and selected source entries to the actual Git commit, Git blobs and SHA-256 byte digests. A candidate built from an earlier local manifest by itself cannot certify the predecessor readback. Compare all 68 selected hashes before, after and current for the canonical gate. Explicitly list any extra paths in raw workspace inventories outside this scope.
3. Canonical short prebuilds may generate real missing Lake traces under the shared outer lock. Keep their independent actual outcomes, including timeouts. Preserve every attempt of the full gate and bind its exact command and raw log. Only a successful 14-target invocation supplies canonical completion. Report its actual job count, duration and hashes from the receipt.
4. Select only the four added Lean paths and expressly related, owned plans, registrations, audits, runtime/dependency evidence and packet summaries. Archived failed source snapshots are verification evidence and are excluded from the 68 top-level source count. Verify the eleventh packet's sources and external upstream updates byte for byte. At final selection reject unrelated later work, including prospective UT37 implementation, quantitative material estimates and other windows' scope. Current producer, C1-only and prior canonical receipts remain historical facts.
5. Publication belongs to the coordinating owner after these gates. Bind the new manifest to the fresh predecessor, use the repository's expected-parent update, and preserve independently advanced history. Read back the actual selected blobs from the resulting commit and verify their tree, sizes and bytes. A post-readback canonical run uses the downloaded final sources and the same 14 targets. Its exit, jobs, raw output and scope hash form a separate receipt. Until those steps occur, this plan carries no twelfth-packet publication or post-readback claim.

The paper-level embedding theorem remains open. This packet addresses the two material norm readings and their original atlases at the frozen pins Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`.
