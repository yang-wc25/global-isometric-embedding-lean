# New batch B02: omitted directions and smooth fixed hyperplanes

Owner: the new #2/10 window, not the original Reference owner. Claim: Issue #1,
comment 7440967770. Baseline: a862fc21c96dc7041e485a5c4f620df6d0a19391.
Pinned manuscript: 60a95780c6dbbfca98a43b67b6837965cf17ff1d;
TeX blob c823daa54a9eac94ac2c2fc5926082c84ab415ab, lines 167–174.

## Local graph fixed before implementation

| Node | Exact obligation | Dependencies | File / owner |
| --- | --- | --- | --- |
| B02.OD1 | If `k : M → E (r+1)` is smooth and unit length and `n < r`, produce one unit `p` omitted together with `-p` by all `k x`. The point is a conclusion, not a hypothesis. | Reference.ae_linear_projection_avoids_family; finite dimensional rank-nullity; normalization | OmittedDirections.lean / reuse_bridge |
| B02.OD2 | For that same `p,k`, produce a positive constant lower bound for `1 + inner ℝ p (k x)` on the whole compact base. Include the empty base. | OD1; PulseRotation.denominator_pos; compact minimum | OmittedDirections.lean / reuse_bridge |
| B02.OD3 | Restrict the already proved rotation to an actual linear isometric equivalence `pᗮ ≃ₗᵢ[ℝ] (k x)ᗮ`; supply the same explicit forward and inverse ambient operators and their smooth dependence. | Installation.PulseRotation; manifold calculus; fixed orthonormal coordinates | SmoothHyperplane.lean / proof |
| B02.OD4 | Compose OD1–OD3 to produce an actual smooth orthonormal frame of the moving hyperplanes and a direct cancellation consumer in the original trivialization. | OD1–OD3; OrthonormalBasis.fromOrthogonalSpanSingleton | HyperplaneFrame.lean / root; independent audit |
| B02.OD4, two columns | Apply the same one-column result twice to two actual orthonormal columns. The resulting synthesis and adjoint give coordinates on their common orthogonal complement; their product is its actual orthogonal projection. | HyperplaneFrame; two-column range and adjoint identities | TwoColumnCancellation.lean / proof |
| B02.OD4, tangent consumer | The same chosen coordinates cancel any actual smooth tangent monomorphism perpendicular to the two columns, preserve its complete Gram form and reconstruct the original map. | TwoColumnCancellation; actual tangent-bundle evaluation | TangentCancellation.lean / reuse_bridge |
| B02.OD4, immersion consumer | Given a smooth immersion `b : M → E (2*n+1)` and two smooth orthonormal fields in its actual `normalSpace`, construct a smooth fiberwise monomorphism `TM → E (2*n-1)` for `2 ≤ n`. The synthesis recovers `mfderiv b` and its Gram form equals `inducedMetric b` on both tangent slots. | TwoColumnCancellation; TangentCancellation; smooth tangent map of `b` | NormalImmersionCancellation.lean / reuse_bridge |

Candidate signatures use Mathlib `ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (r+1)) ∞ k`,
ordinary Euclidean inner products, and the actual submodule `(ℝ ∙ k x)ᗮ`.
The source is compact Hausdorff with the standard smooth manifold structure;
neither connectedness, orientation, nonemptiness nor a global tangent frame is
assumed. OD3 may be stated for a general real inner product space, with all
completion hypotheses explicit. Smoothness of its ambient operator and the
fiberwise isometry statement refer to the same rotation.

## Reuse and ownership

The existing Lake manifest already pins Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679 and the parallelizable export
3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b on Lean 4.35.0.
Do not add duplicate dependencies or copy existing proofs. Reference's linear
parameter avoidance supplies OD1; Installation's published two-reflection
formula, image equality, and smooth operator theorem supply OD3. The local
JanetCartan and SphereEversion inventory and license boundaries remain as in
the root REUSE.md; neither endpoint is used as the desired global theorem.

Original R02/L29 ownership stays with window #2. New B05 owns homotopy time
subdivision and transport in a nontrivial bundle; this directory supplies a
dimension-driven omitted point in an already trivial ambient bundle. No
nontrivial-bundle homotopy, sphere connectivity or general cancellation proof
is silently assumed here. The public DAG, Lake files and root import are not
modified while their integration interfaces remain unfrozen.

## Verification status

All six production modules and both check modules passed strict direct Lean
compilation with their original imports on Lean 4.35.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, using `-j1 -DwarningAsError=true`.
The current source hashes match the successful compiler receipts. The 35
declarations in `Checks/Axioms.lean` have transitive axioms contained in
`propext`, `Classical.choice`, and `Quot.sound`; their union is exactly that set.

| Command | Actual result | Raw receipt |
| --- | --- | --- |
| `lake build CriticalEmbedding.NewBatch02.Checks.Axioms` | Exit 0; 2973 jobs; 150.960 s | `Logs/lake-1796487737122603852-0.log` |
| `lake build` | Exit 0; 2608 jobs; 5.216 s | `Logs/lake-1796487737122603852-1.log` |
| `lake env lean -j1 -DwarningAsError=true CriticalEmbedding/NewBatch02/Checks/Axioms.lean` | Exit 0; all 35 queries; 3.414 s | `Logs/lake-1796487737122603852-2.log` |

The default root imports only the existing target proposition definition.
Its successful build is not a proof of Theorem 1. The explicit B02 target
checks the complete new chain. Inherited old-style/module-system import
warnings occur in the Lake logs; the strict direct B02 compilations exited 0.
An initial dependency run interrupted under shared I/O contention is recorded
as 130. An initial `HyperplaneFrame` coercion proof failed with exit 1; its
corrected source and every downstream module subsequently passed. These
attempts remain in the receipt archive and are not counted as successes.

See `validation.json` for source blobs, log hashes, exact commands and the
parsed per-declaration axiom list, and `AUDIT.md` for the independent scope
review and boundary cases. `Verification/verify.py` reproduces the explicit
Lake target, the unchanged default target and strict source compilation.

## From a tangent monomorphism to an immersion

HB1–HB5 extend the first packet, published at
`39fa74c5c73065ee001b42b4e853d0925110895f`. Given a smooth tangent
monomorphism into a larger finite-dimensional target, HB3 produces an
actual smooth immersion. HB4 and HB5 then apply the existing Reference
constructions to an independently prescribed positive metric.

| Stage | Input | Declaration and conclusion |
| --- | --- | --- |
| HB1 | A fiberwise linear family `A` with smooth evaluation on the total tangent bundle of a real smooth manifold with finite-dimensional source model. The target may be any real normed space. | `sectionOfTangentEvaluation` bundles `A` as a smooth Hom section. `sectionOfTangentEvaluation_apply` identifies its value with the original `A x` by definitional equality. |
| HB2 | The full jet relation for maps into a real normed space. Openness uses a finite-dimensional source model. Ampleness uses finite-dimensional models and strict positive codimension. | `fullInjectiveJetRelation` requires injectivity of the entire derivative. `fullInjectiveJetRelation_open` and `fullInjectiveJetRelation_ample` verify the hypotheses for the open-ample maps theorem. |
| HB3 | A smooth-evaluation family `A` injective on every tangent fiber. The immersion theorem uses a smooth Hausdorff sigma-compact source with boundaryless model and a finite-dimensional target of larger dimension. | `formalImmersionOfTangentEvaluation` has constant zero base and formal derivative exactly `A` under the target tangent identification, as shown by its `_base` and `_derivative` lemmas. `exists_immersion_of_tangent_monomorphism` produces a smooth map with injective `mfderiv`. The equality to `A` pertains to the initial formal solution. |
| HB4 | A compact Hausdorff smooth source, `2 ≤ n`, a smooth immersion `b : M → E (2*n+1)`, and two smooth orthonormal fields in its actual normal spaces. The shortness conclusion also takes `g : Reference.Draft.Metric n M`. | `exists_horizontal_immersion_of_two_normal_fields` gives an immersion into `E (2*n-1)`. `exists_short_horizontal_immersion_of_two_normal_fields` scales it by a positive constant and leaves at least `g/2` as the diagonal metric deficit. |
| HB5 | A compact Hausdorff smooth source, `7 ≤ n`, an independently specified `g`, and a smooth-evaluation tangent monomorphism into `E (2*n-1)`. | `exists_strictly_short_critical_embedding_of_tangent_monomorphism` gives a smooth closed embedding into `E (criticalDim n)` with at least `g/4` diagonal deficit. The embedding and its height readout have the same two separation margins, measured with the metric supplied by `g`. |

All five adapter proof modules and their joint axiom-check module passed
direct Lean 4.35.0 compilation with `-j1 -DwarningAsError=true` at their
recorded source hashes. The combined check returned exit 0. Each of its
12 declarations has the axiom set `propext`, `Classical.choice`,
`Quot.sound`. The actual adapter Lake target completed successfully with
3092 jobs in 346.641 seconds; the unchanged default target completed with
2608 jobs in 2.953 seconds. Six subsequent strict direct-source checks also
exited zero. All eight commands and the exact final twelve-query list are
recorded in `Logs/adapter-prepublication/manifest.json`, with unchanged source
hashes. This is the prepublication receipt; publication/readback is recorded
separately. The earlier Lake results above apply to OD1–OD4. [Declaration DAG and per-source receipts](declaration-dag.json) · [Final strict manifest](Logs/1796490922955879087-manifest.json) · [Combined axiom log](Logs/1796490922955879087-CriticalEmbedding_NewBatch02_Checks_ImmersionAdapterAxioms.log)

The existence of the two global normal fields for every eligible source
remains an upstream obligation. The HB5 embedding has a positive deficit.
Closing that deficit for the prescribed metric and proving Theorem 1 still
require the later geometric and analytic constructions and an absolute
dimension threshold.
