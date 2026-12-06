# B10 verification status — 2026-12-05

## Current joint verification and published inventory

The I1 published inventory comprises **91 distinct declarations: 74 theorems and 17 definitions**. Four of the theorems are historical named checks. T12 was published at `68fdb24509ff610194b2356d2b1e81c59b97f8b8`, parent/expected SHA `51681b9c78719bddd0a582f88438f776152a0541`, with `force=false`. All 30 selected files matched their complete UTF-8 bytes and Git blobs, and the complete tree difference was exactly 30 owned paths. See `verification/substitution-degree-publication-readback.json`.

I1 registered the joint import gate in comment 7445791165 before creating its two observer sources. Round 1 acquired the shared lock at 21:42:18.138447 UTC and finished at 21:43:06.107607 UTC. The joint `PublishedAll` plus default-target Lake build reported 3281 jobs; strict elaboration of `PublishedAll` and `PublishedChecks` both exited zero with `-j 1 -DwarningAsError=true`; the final observer plus default-target Lake build reported 3282 jobs and exited zero. The 65 source/control inputs and three verification files retained both hashes. The two candidate snapshots exactly match the checked sources.

The strict observer reports all 91 native axiom closures, each exactly `[propext, Classical.choice, Quot.sound]`, and all 91 fully qualified type queries in manifest order. Native pretty-printing omits the leading `@` for one closed theorem and abbreviates four already-explicit proof arguments in another type. This is not a `pp.all` expansion of internal proof terms. Both strict logs have zero warning lines; each Lake log has 160 existing dependency/project warning lines. These are cached builds with fixed package sources, not clean-cache rebuilds. `PublishedIntegrationAudit.md`, `PUBLISHED_INTEGRATION_RELEASE.md` and `verification/published-integration-2026-12-05/round-1/` preserve the exact evidence.

I1 adds **zero mathematical declarations**. The old core aggregates retain their historical scope, and historical anonymous examples retain their separate release results. The new entry provides a common import for the 91 published names. The default public root still defines the target proposition; the unrestricted Theorem 1 remains open.

I1 was published at `d27e58e0c43097fbafc3a45e097700489014530b`, parent/expected SHA `eee0302663d4934380f7cd3889fb1510be69f28b`, with `force=false`. All 29 files matched complete UTF-8 content and Git blobs. The full tree difference was exactly 27 new and two modified owned paths, preserving all other blobs. The metadata-only rebase preserved all 29 payloads. The readback and independent packet review are archived in `verification/published-integration-publication-readback.json` and `verification/published-integration-packet-audit.json`.

## T13: verified same-base fiberwise-product projections

`contMDiff_fiberwiseProd_fst` and `contMDiff_fiberwiseProd_snd` prove smoothness of the literal maps `(b, (v₁, v₂)) ↦ (b, v₁)` and `(b, (v₁, v₂)) ↦ (b, v₂)`. Both use the canonical product of the given fiber bundles. They allow any nontrivially normed field and order `k : ℕ∞ω`, with a charted base and two normed models. The two families of fiberwise zeros are explicit because the pinned canonical product instance requires them. No `IsManifold`, vector-bundle structure, finite dimension, completeness or nonempty base is assumed.

The 10206-byte plan prefix and complete signatures were fixed before both candidate sources existed and registered in comment 7446221202. Round 1 acquired the shared lock at 22:03:21.742936 UTC and finished at 22:03:50.404604 UTC on 5 December 2026. The pinned prerequisite build (2490 jobs), strict producer, strict observer and explicit observer plus default-target build (2610 jobs) all exited zero. The producer and observer were checked with `-j 1 -DwarningAsError=true`. Each of the two native axiom closures is exactly `[propext, Classical.choice, Quot.sound]`; both complete types retain the actual same base point and both zero instances. The single anonymous analytic-order example pairs a line-model bundle with a trivial zero-dimensional bundle.

All seven project/control inputs, the three verification implementation files and the pinned Mathlib entry retained their hashes. The two candidate snapshots and runner snapshot are preserved. The prerequisite and strict logs have zero warning lines; the final cached Lake run has seven existing module-system warnings. There were no failed T13 compilation rounds. See `BUNDLE_PRODUCT_PROJECTIONS_RELEASE.md`, `BundleProductProjectionsAudit.md`, the machine audit and `verification/bundle-product-projections-2026-12-05/round-1/` for the actual evidence.

T13 adds two theorems and no public definition. Including this separate verification, the checked inventory is **93 names: 76 theorems, including four named checks, and 17 definitions**. I1's common-import receipt retains its original 91-name scope. The updated `ImmersionSplittingReuse.md` identifies how original Reference can consume the two projections with the same tangent and normal atlases. The actual immersion-specific splitting, relative orientation and normal-section construction remain with that owner; the unconditional global theorem remains open.

The core below is published at `fd305bfd033c7263af928a9a93cc68c01304e10d`;
all 19 changed files were read back in full and matched their Git blobs.
The subsequent T5e/T7e/T7f package has its separate command-by-command status in
[`EXTENSION_STATUS.md`](EXTENSION_STATUS.md). Its 24 distinct public declarations
now all have standard-only axiom closures. Strict source elaboration and the
explicit 3222-job integration build passed. Twelve tangent/inverse declarations
are already published in `7181940ad1f671f73dd4bacb3622b8fb40455a5b`; the other
twelve concern the generic total-space construction and whole-bundle cancellation,
published in `a2126358e256146e65a78694361cb055e4707511` with 29/29 complete file
readbacks. T7g is a separate five-declaration package: its third verification
round passed strict elaboration and the explicit 3218-job Lake build, with all
five actual axiom closures exactly the standard three. The original core and
extension receipts keep their original 46 and 24 scopes.
These results do not change the 46-declaration scope of the original core receipt.

## T14: verified derivative at a section zero

The single `sectionVerticalDerivativeAtZero_eq` in `SectionZeroDerivative.lean` identifies two actual derivatives in the original fiber for the same section at the same zero. Its complete C¹ vector-bundle header was registered in comment 7446739119 before source creation. It requires only pointwise section differentiability, both chart memberships and the zero value; no fiber norm, finite dimension, completeness, global frame or extra manifold hypothesis is introduced.

Round 2 acquired the shared lock at 22:33:23.268716 UTC and finished at 22:33:53.182865 UTC on 5 December 2026. The prerequisite build (2504 jobs), strict producer, strict observer and explicit observer plus public-root build (2610 jobs) all exited zero. The one native axiom closure is exactly the standard three; the full type has all 17 typeclass binders without ellipsis. The one anonymous consumer establishes coordinate-derivative bijectivity equivalence. Seven source/control inputs, three verification files, the pinned Mathlib entry and all snapshots are unchanged. The final cached Lake log retains seven existing warnings; the other three logs have none.

Round 1 failed only a function-composition rewrite in the producer after the prerequisite passed. Its recovery `sorryAx` is excluded; the observer and final gate did not run. The complete failed attempt is retained. Round 2 changes only that local proof step, preserving the header and observer. See `SECTION_ZERO_DERIVATIVE_RELEASE.md`, `SectionZeroDerivativeAudit.md` and `verification/section-zero-derivative-2026-12-05/`.

The separately checked inventory is now **94 names: 77 theorems (including four named checks) and 17 definitions**. This compiler result precedes publication; the I1 common-import scope stays at 91 names. Reference still owns actual transverse-section existence, orientation, homotopy and index arguments; Theorem 1 remains open.

## T8, Wick and substitution derivative published

The five T7g declarations were published in `7bc329d760d57ccbd41e2f7ea2b3a3688fbacb55`, with all 22 changed files read back in full. T8 followed at `76c54a399448c57ae01f35382b5da9eb8a97722d`: all 55 files matched their full UTF-8 content and Git blob, and the parent/child trees differ at exactly those 55 owned paths. That publication brought the B10 scope to 46 + 24 + 5 + 8 = 83 checked declarations/checks. See `verification/stabilized-publication-readback.json` for the actual parent, lease, tree and complete readback evidence.

T8's eight registered declarations passed every gate in `verification/stabilized-normal-2026-12-05/round-5`: two strict proof sources, strict Checks with eight standard-only native axiom closures and three complete signatures, and the explicit 3004-job Lake build. All 32 inputs remained unchanged. The first four failed attempts retain their actual logs and source copies. The final Sections proof uses the default 200,000-heartbeat budget and preserves the same immersion, original normal atlas, given sections and ambient maps. This establishes no new section-existence theorem or unconditional embedding theorem. See `STABILIZED_NORMAL_RELEASE.md` and `StabilizedNormalAudit.md`.

T9 is the five-declaration matrix-independent Wick support leaf registered in comment 7443636223. Round 3 passed the prerequisite build, both strict proof sources, strict Checks, and `lake build CriticalEmbedding.NewBatch10.HermiteWickChecks CriticalEmbedding` with 2639 jobs. The five native axiom closures are exactly `[propext, Classical.choice, Quot.sound]`; five complete types and three anonymous boundary examples also passed. All 14 source/control inputs retained their hashes. The separate Wick package was published at `3e63b49e978619294777fbfe4bb9a4aef6423f16`, with 38/38 full-file readbacks and an exact 37-path tree delta (one selected plan was unchanged). This adds five to the preceding 83, giving 88 published checked items across the separately defined scopes. `verification/wick-publication-readback.json` records the actual nonforced expected-parent publication and readback.

The first Wick attempt failed on insufficient type information, elaboration timeouts and deprecated API names. The second repaired those issues but rejected a local reducibility attribute on an imported module definition. Both operator axiom queries were standard-only in that second attempt, but its nonzero module exit was not accepted. Round 3 removes only that attribute and completes all five gates. The first two failures remain archived. `WICK_RELEASE.md`, `HermiteWickAudit.md` and `HermiteWickHandoff.md` give the exact result and downstream use. Original #8 retains the unitary occupation representation, Gaussian/Schwartz comparison and general two-row inverse. The unconditional Theorem 1 remains open.

## T10: published generic substitution derivative identity

`PolynomialSubstitutionDerivative.lean` proves `pderiv_bind₁` for a commutative semiring, finite source index type and arbitrary target index type, using Mathlib's actual substitution and partial derivative. The interface was fixed and registered in Issue comment 7444361655 before implementation. No field, characteristic-zero, nontriviality, nonempty-source or finite-target premise was added.

The second round in `verification/substitution-derivative-2026-12-05/round-2` acquired the shared lock at 20:21:32.678458 UTC and finished at 20:21:47.976508 UTC on 2026-12-05. The prerequisite build, strict producer, strict independent Checks and final `lake build CriticalEmbedding.NewBatch10.PolynomialSubstitutionDerivativeChecks CriticalEmbedding` all actually exited zero. The prerequisite and final builds reported 1501 and 2622 jobs respectively; these are actual cached Lake builds, not claims of a clean rebuild. The one native axiom closure is exactly `[propext, Classical.choice, Quot.sound]`, and the complete type plus three anonymous examples passed. All seven source/control inputs stayed byte-identical. The first round passed prerequisites and the producer but failed Checks on four unused simp arguments. Its raw output and frozen source remain archived; round 2 deletes only those four arguments.

The T10 release added one theorem to the 88 earlier items, for 89 published checked declarations across the separate scopes: 72 theorems (including four existing named checks) and 17 definitions. Anonymous examples and complete-type queries are not additional declarations. `SUBSTITUTION_DERIVATIVE_RELEASE.md`, `PolynomialSubstitutionDerivativeAudit.md` and the machine audit give exact hashes and evidence. Neither this chain rule nor the earlier Wick map proves the general unitary occupation representation or the unconditional global theorem.

T10 was published at `72b57b61356d763029a4da446841def3339f924e`, parent/expected SHA `34a18f1881a9e78410d4623d8298d5486ad86232`, with `force=false`. All 32 files were read back in full and matched their Git blobs; the complete parent/child tree delta is exactly those 32 owned paths. `verification/substitution-derivative-publication-readback.json` records the result. T11 was excluded from that release's Lean payload. The existing aggregate imports and historical verification scopes remain unchanged.

## T11: published factorial-weighted coefficient identity

`factorialCoeffPairing_X_mul` equates the literal finite coefficient sum of `X i * P` against `Q`, weighted by the product of the exponent factorials, with that of `P` against `pderiv i Q`. It uses actual `MvPolynomial.coeff.sum` and a natural-number product cast into an arbitrary commutative semiring. The complete interface was fixed and registered in comment 7444832221 before implementation; no nontriviality, characteristic-zero, nonempty-index or division premise was added. It adds one theorem and no public definition.

Factorial-pairing round 3 acquired the shared lock at 20:41:21.505764 UTC and completed at 20:41:34.921045 UTC on 2026-12-05. Its prerequisite build, strict producer, strict independent Checks and final `lake build CriticalEmbedding.NewBatch10.PolynomialFactorialPairingChecks CriticalEmbedding` all actually exited zero. The two builds reported 1500 and 2621 jobs; these are cached Lake executions, not clean rebuild claims. All seven source/control inputs stayed unchanged. The one native public axiom closure is exactly `[propext, Classical.choice, Quot.sound]`; the complete type and two anonymous tests passed. The tests compute the two-variable natural-number pairing as 7 and demonstrate the degenerate characteristic-two case as 0.

Round 1 failed at the final associative/commutative normalization, after its private natural-factorial proof and preceding coefficient rewrites. Its recovery `sorryAx` is not proof evidence. Round 2 replaced only that last tactic by explicit multiplication rewrites and passed the producer, then failed Checks because a natural-number cast did not match the uncast test expression. Round 3 changes only that test step, explicitly simplifying `Nat.cast_id`; the numeric assertions and the characteristic-two test remain unchanged. All three receipts and six full source snapshots are retained.

T11 publication added one theorem to the preceding 89 declarations, for 90 distinct checked declarations: 73 theorems, including four existing named checks, and 17 definitions. Anonymous examples, type queries and the private auxiliary are not additional public declarations. `FACTORIAL_PAIRING_RELEASE.md`, `PolynomialFactorialPairingAudit.md` and the machine audit identify the exact sources and actual commands. `HermiteSubstitutionHandoff.md` separates the formal substitution, the standardized Hermite coordinates and the physical scaling required by original Correction #8. Positive definiteness, Gaussian inner-product identification, general unitary occupation transport and the unrestricted global theorem remain separate obligations.

T11 was published at `5806c1e8f4349fe4f8ccd2213a8f277131dedc2d`, parent/expected SHA `a78925621a872a7cc10eb515455729c00f09db8e`, with `force=false`. All 35 selected files matched their complete UTF-8 content and Git blobs; the full parent/child tree delta is exactly 35 owned paths. The first update attempt returned an ambiguous error. Reading main and comparing the candidate with the concurrent B01 commit proved that attempt had not applied. The same payload was then based on the new head and published successfully. Both attempts and the exact readback are preserved in `verification/factorial-pairing-publication-readback.json`.

## T12: published multivariate substitution degree bound

`totalDegree_bind₁_le` bounds the total degree of the actual `MvPolynomial.bind₁ f P` by `P.totalDegree * d`, provided every image polynomial has degree at most `d`. It assumes only `CommSemiring R`; both index types are arbitrary. The plan, detailed reuse DAG and Issue comment 7445192398 preceded implementation. There is one public theorem and no new definition. The proof uses the finite support of each polynomial and exponent, so it covers infinite or empty variable types, zero semirings, constants and characteristic-dependent cancellation.

Substitution-degree round 2 acquired the shared lock at 21:06:27.992462 UTC and finished at 21:06:48.592849 UTC on 2026-12-05. The prerequisite build, strict producer, strict independent Checks and final `lake build CriticalEmbedding.NewBatch10.PolynomialSubstitutionDegreeChecks CriticalEmbedding` all actually exited zero. The two builds reported 1415 and 2617 jobs; these are cached Lake executions. All seven inputs stayed unchanged. The sole native public axiom closure is exactly `[propext, Classical.choice, Quot.sound]`; the complete type and three anonymous examples passed. The examples cover an inhomogeneous substitution on infinite indices, arbitrary constant substitution, and cancellation in characteristic two.

Round 1 passed the prerequisite build and producer but failed the first numeric example because its final simplification did not resolve the input degree. The repair only replaces the last two proof lines of that example with the explicit natural-coefficient degree formula and monotonicity. The producer, signatures and other examples remain byte-identical. Both receipts, all seven command logs and four candidate source snapshots are archived.

T12 added one theorem to the 90 earlier published declarations, for 91 distinct checked declarations: 74 theorems, including four existing named checks, and 17 definitions. `SUBSTITUTION_DEGREE_RELEASE.md`, `PolynomialSubstitutionDegreeAudit.md` and `verification/substitution-degree-audit.json` identify the exact sources and raw evidence. `SignedMenuReuseReview.md` is a separate read-only handoff to original Correction #8; it contributes no Lean declarations or claimed smooth derivative estimates. The same-map unitary transport, physical Gaussian realization, full correction construction and unrestricted global Theorem 1 remain open obligations.

## Verified core

The first package comprises these eight proof modules, plus `All.lean` and
`Checks.lean`: `TransverseComplement`, `TwoNormalProjection`, `SmoothTwoFrame`,
`StableSplitAlgebra`, `ObliqueTangentProjection`, `StableTrivializationInput`,
`ProjectedStableInverse`, and `StableBundleRestriction`.

All eight sources were actually elaborated with Lean 4.35.0, `-j 1` and
`-DwarningAsError=true`. The final integrated receipt is
[`verification/core-2026-12-05/receipt.json`](verification/core-2026-12-05/receipt.json).
Its exact source Git blobs, SHA-256 hashes, commands, timestamps and exit codes
identify the checked bytes. The following subsequent integrated checks all
returned exit code zero:

| Command | Result |
|---|---|
| `lake env lean -j 1 -DwarningAsError=true -o .lake/build/lib/lean/CriticalEmbedding/NewBatch10/Checks.olean CriticalEmbedding/NewBatch10/Checks.lean` | Exit 0; 46 actual axiom queries. |
| The same strict invocation for `All.lean` | Exit 0. |
| `lake build CriticalEmbedding.NewBatch10.All CriticalEmbedding.NewBatch10.Checks CriticalEmbedding` | Exit 0; `Build completed successfully (2625 jobs).` |

Raw output is retained as `checks-strict.log`, `all-strict.log` (empty stdout
on success), and `lake-build.log` beside the receipt. `verify_core.py` reproduces
these checks with the shared compile lock and records fresh results to the
directory supplied as its argument. The existing manifest and toolchain are used.

There are **43 public definitions/theorems in the eight modules**, and three named
independent checks. All **46** printed axiom closures are exactly
`[propext, Classical.choice, Quot.sound]`. The scan found no proof holes, admissions,
custom axiom declarations or opaque declarations in the checked source set. Source
hashes remained unchanged throughout verification. The raw kernel output is the
authority for this statement; it is not inferred from an absence of compiler errors.

Lake reports existing module-system migration warnings for legacy sources and
legacy imports. These did not change the exit codes. Strict direct source
elaboration also passed. The public root remains its original definition-only
entry; building `CriticalEmbedding` is not evidence of a proof of Theorem 1.

## Source synchronization and publication boundary

Startup main was `a862fc21c96dc7041e485a5c4f620df6d0a19391`. Before publication,
main was reread at `6625cb0f0b998ada37c46741b9f28c1e6d3fa75f`: 200 intervening
files belonged to NewBatch08 and original SignedPencils. All 47 changed Lean
sources and non-log Markdown documents were fetched at that exact commit and
copied into the isolated checkout after checking their Git blob hashes. There
were no changes to the shared Lake files, toolchain, public entry, Foundations,
Reference or the dependency closure of this core. Other windows' changes are
preserved in the publication's base tree.

Only this window's prefix is published, using the latest observed parent with
`expected_sha` and `force=false`. If the parent advances, the tree is rebuilt on
the new parent after inspecting its changes. Every published file is read back
and compared with the local bytes. Neither branch creation nor a forced ref
update is used. Later publication/readback evidence is recorded in Issue #1.

The complete B02-dependent assembly is held separately until its published
producer and actual consumer have passed the integration checks.
`ObliqueTangentCancellation`, `CancellationChecks` and the new T5e
extension are **not part of this verified core or its aggregate**. Their presence
in the development checkout must not be confused with this receipt's whitelist.
The earlier overlapping omitted-point/orthogonal-transport drafts were moved
outside the repository's publication prefix.

## Failed attempts and open work

Early attempts caught ordinary elaboration errors: the real-number import path,
two product-coordinate annotations in `StableSplitAlgebra`, the inverse lambda's
subtype domain, and an explicit dimension parameter in the full bundle inclusion.
These attempts returned nonzero and were not counted as proofs. One such failed
elaboration printed Lean's error-recovery `sorryAx`; its source was repaired and
the entire final public declaration set has the standard-only closure above.
Resource-interrupted abandoned overlapping drafts were not counted either.

Current open boundaries are explicit:

1. Original Reference must construct the stable splitting from an arbitrary closed
   manifold. The Euler parity, zero cancellation and preceding normal-bundle
   geometry are not hypotheses discharged by this package.
2. B02's orthogonal coordinates are now published at `39fa74c5`, and their
   three actual B10 tangent consumers have passed strict elaboration. They
   preserve the projected Gram, not the original non-isometric Gram. B02's
   separately registered HB7 owns the subsequent immersion/seed composition.
3. The entire complementary bundle equivalence at manuscript line 173 is stronger
   than the tangent injection at line 174. The whole-bundle consumer now has a
   verified smooth inverse and explicit full-fiber formulas, conditional on the
   original full smooth stable input. T7g additionally ties both lines to one
   choice of coordinates; its five declarations passed separate verification in
   `verification/restriction-2026-12-05/round-3`. The two failed rounds remain
   archived and are not proof evidence. See `TANGENT_COMPATIBILITY_RELEASE.md`.
4. B02's published h-principle adapter now proves the formal-injection-to-immersion
   implication and supplies the original strictly short seed. The paper's finite
   corrugation proof is still a separate Reference route. The initial formal input,
   subsequent exact prescribed-metric iteration, and unconditional Theorem 1 remain open.

No fatal mathematical counterexample to the manuscript is established here.
The oblique Gram example rejects a false adapter strengthening, while the
manuscript itself chooses isometric coordinates. Publication is a checkpoint
followed by continued work, not a stopping condition.

## T15 verified ambient derivative at a section zero

Round 2 verified `mvfderiv_bundleMap_apply_at_section_zero` for the actual fiberwise-linear evaluation at the zero of the given differentiable section. The single anonymous observer derives injectivity of the ambient derivative exactly when its coordinate derivative is injective, assuming injectivity of the fiber map at that point. The producer and observer both report exactly `[propext, Classical.choice, Quot.sound]`. The observer printed the complete 15-line public type with 18 typeclass binders. [Producer and observer evidence](SECTION_ZERO_NATURALITY_RELEASE.md)

The shared lock was acquired at 22:59:57.809001 UTC on 5 December 2026 and the round finished at 23:00:32.900964 UTC. All four gates exited zero. The cached prerequisite build reported 2504 jobs, and the strict producer and observer each produced zero warnings. The final explicit observer plus default-target Lake build reported 2610 jobs and seven existing module-system warnings. Seven project/control files, three verifier/plan files and the pinned direct Mathlib entry retained their hashes within each round. Round 1 stopped at the failed producer. The four localized repairs comprise three explicit definitional equalities and a direct addition of the two partial-derivative equations. [Successful receipt](verification/section-zero-naturality-2026-12-05/round-2/receipt.json) · [Failed attempt](verification/section-zero-naturality-2026-12-05/round-1/receipt.json)

T14 publication established 94 public names. Publication of this verified T15 package would yield 95 public names, with 78 theorems including four historical named checks, and 17 definitions. The I1 joint-import result remains scoped to its 91 names. Reference retains the geometry of the transverse normal section and its push-off. The unrestricted Theorem 1 remains open.

## T16 verified public normal-bundle inclusion

The first T16 round passed all four gates under the shared lock on 5 December 2026, from 23:28:36.282747 to 23:31:43.460906 UTC. The existing `contMDiff_normalTotalInclusion` proof became public through the eight-byte visibility edit. Its actual type has three caller instances and takes the immersion, its smoothness and pointwise derivative injectivity. The sole anonymous observer obtains differentiability of the ambient inclusion at a zero of a section of that same normal bundle and applies T15's coordinate formula. This adds one public name and zero new named mathematical proofs if the package is published. [Release scope](NormalInclusionExportRelease.md)

The first Lake gate reported 3287 jobs and the final observer plus default-target gate reported 3285 jobs, each with 160 existing warnings. Both strict runs had zero warnings. The external observer produced 96 full types in order and 96 native closures exactly `[propext, Classical.choice, Quot.sound]`. Lean printed all caller binders and the full promoted inclusion type. At the end of the older `contMDiff_cancelledStableLinearEquiv` type, its ordinary printer displayed `⋯ ⋯ ⋯ ⋯` for four proof arguments to `cancelledStableLinearEquiv` in the conclusion. Those arguments already occur in the published source. The producer repeated six original native observations with that same closure. The 73 source/control paths, four verifier/plan/manifest files, 53 historical evidence files and two pinned Mathlib files all retained their hashes. The historical I1 and T8 checks keep their respective 91-name and eight-name scopes. [Successful round](verification/normal-inclusion-export-2026-12-05/round-1/receipt.json)

T15's confirmed publication of 95 public names precedes this release candidate. Publishing T16 would give 96 public names, comprising 79 theorems including four historical named checks, and 17 definitions. Original Reference retains its geometric constructions and the unrestricted Theorem 1 remains open.
## T17 verified chord and endpoint derivative

The first T17 round verified `exists_local_chord_tangent_coercivity` and one anonymous normal-chord exclusion consumer. Its five caller instances include finite dimensionality only for the source. One positive constant and one neighborhood work for all pairs, and the pairing uses the actual derivative at the second endpoint. No target completeness, target finite dimensionality, source inner product or nontriviality premise was added. [Exact contract and release](LocalImmersionCoercivityRelease.md)

All four gates exited zero under the shared lock from 23:57:42.326845 to 23:58:17.024611 UTC on 5 December 2026. The prerequisite build reported 2496 jobs and zero warnings. Both strict commands produced zero warnings. The final observer plus public-root build reported 2623 jobs and eight warnings: one new observer module-system import warning and seven replayed dependency warnings. Producer and observer each printed exactly `[propext, Classical.choice, Quot.sound]`. The complete six-line native type contains the five expected instance binders. Seven source/control, three verifier/plan and eight pinned-entry hashes were unchanged. This used the existing cache and is not a clean full-project build. [Actual first-round receipt](verification/local-immersion-coercivity-2026-12-05/round-1/receipt.json) · [Independent audit](LocalImmersionCoercivityAudit.md)

T16 is now confirmed published at `9ded5c45e50c7af100d8e6199d923ed46fa49285`: root and the original independent reviewer checked all 33 full file payloads and the complete tree difference. That establishes 96 public names. Publishing this one new T17 theorem would yield 97 names, comprising 80 theorems including four historical named checks, and 17 definitions. The T16 joint-import validation stays scoped to 96 names and historical I1 to 91. Original Reference retains manifold chart and push-off assembly; Theorem 1 remains open. [T16 publication evidence](verification/normal-inclusion-export-publication-readback.json)

## T18 verified evaluation-derivative range

Round 2 verified `range_fderiv_clm_apply_eq_comap` and the anonymous equivalence of surjectivity for its two actual derivatives. The producer uses eight real normed-space instances, two pointwise differentiability hypotheses, annihilation in a neighborhood, and pointwise kernel coverage. The second map holds `A x w` fixed. Surjectivity of `L x` appears only in the anonymous consumer. [Exact contract and release](OperatorEvaluationRangeRelease.md)

The first dependency gate built all nine pinned upstream modules absent from the initial inventory, reporting 2838 jobs and 40 existing-dependency warnings: 27 while building and 13 replayed. The first producer attempt then failed on inference of the derivative of `A ∘ fst`; its error-recovery `sorryAx` is not a proof result. Only that local proof was changed, adding the explicit `HasFDerivAt` intermediate. The original complete header and all other inputs stayed fixed. Both failed and successful source snapshots and raw logs are retained. [First attempt](verification/operator-evaluation-range-2026-12-06/round-1/receipt.json)

Round 2 held the shared lock from 00:27:32.198320 to 00:29:06.177787 UTC on 6 December 2026. Its four actual commands exited zero: 2838 dependency jobs in 6.316641 seconds, strict producer in 25.983020 seconds, strict observer in 19.914953 seconds, and 2893 final observer/root jobs in 41.670461 seconds. The two strict commands had zero warnings. The final Lake output has four new producer module-system import notices and 47 replayed warnings. The producer and external observer each printed exactly `[propext, Classical.choice, Quot.sound]`, and the complete ten-line type has the expected eight instance binders. The seven source/control, three verifier/plan and fifty pinned dependency inputs retained their hashes throughout each round. Existing cache artifacts were used; the root target remains the open prescribed-metric proposition's definition. [Successful receipt](verification/operator-evaluation-range-2026-12-06/round-2/receipt.json) · [Independent audit](OperatorEvaluationRangeAudit.md)

T17 has been published at `9751ff9398a77ec7823f7a10d1e911391458afae` with all 26 full file payloads checked by root and the independent reviewer. It established 97 B10 public names. Publishing T18 would yield 98: 81 theorems, including four historical named checks, and 17 definitions. The T16 joint validation stays at 96 names and I1 at 91. The new reuse handoff gives existing kernel-chart and normal-projection interfaces to Reference; those geometric compositions and their Sard choices still require formal validation. A separate paper review checks the componentwise Euler count and relative orientation conventions without claiming a new Lean proof. The exact unconditional Theorem 1 remains open. [T17 publication readback](verification/local-immersion-coercivity-publication-readback.json) · [Reuse handoff](OperatorEvaluationRangeReuse.md) · [Componentwise mathematical review](NormalEulerComponentReview.md)


## T28 actual native derivative verification (2026-12-06 UTC)

The already published joint-57/106 release at `b304a112525dc2d1864477d9b21f3902f4d808f7` established 106 public names. T28 now supplies one separately verified theorem, `hasFDerivAt_mvPolynomial_eval`, with the exact 409-byte frozen header and one anonymous identity/conjugation consumer. Its original session 8794 completed all ten direct/Lake/query gates with actual exit 0, under the existing locks from 21:03:47.785700 to 21:05:18.259853 UTC. The explicit new-module build completed 2186 jobs without warnings; the default root completed 2608 jobs with seven identified existing notices. All 38 inputs and ten package pins stayed unchanged. Eight actual axiom reports contain exactly the three standard axioms. The independent and formal fresh full-query streams are byte-identical and unabridged.

Root and the original independent reviewer both performed the actual-content audit. The cumulative inventory supported after this package's actual publication/readback is 107 public names: 90 theorems (including four historical named checks) and 17 definitions. This round did not perform a combined 107-name query. Its original receipt lists 15 direct artifacts; a distinct post-run inventory records 30 official Lake artifacts and the exact trace/source/output hashes. The historical receipt is unchanged. [Full T28 scope and actual evidence](MvPolynomialEvalRelease.md)

S1 and T29 remain unaccepted candidates. Historical R3/R4 recovery results and unexecuted full-main R5 are not promoted by this gate. The default public root is still a definition-only entry; the exact original Theorem 1 and its complete dependency integration remain OPEN. Work continues in the existing T28→S1→T29 sequence, with exactly the original three direct agents.
