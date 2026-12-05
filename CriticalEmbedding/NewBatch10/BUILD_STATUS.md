# B10 verification status — 2026-12-05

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

## T8 and Wick published; substitution derivative verified

The five T7g declarations were published in `7bc329d760d57ccbd41e2f7ea2b3a3688fbacb55`, with all 22 changed files read back in full. T8 followed at `76c54a399448c57ae01f35382b5da9eb8a97722d`: all 55 files matched their full UTF-8 content and Git blob, and the parent/child trees differ at exactly those 55 owned paths. That publication brought the B10 scope to 46 + 24 + 5 + 8 = 83 checked declarations/checks. See `verification/stabilized-publication-readback.json` for the actual parent, lease, tree and complete readback evidence.

T8's eight registered declarations passed every gate in `verification/stabilized-normal-2026-12-05/round-5`: two strict proof sources, strict Checks with eight standard-only native axiom closures and three complete signatures, and the explicit 3004-job Lake build. All 32 inputs remained unchanged. The first four failed attempts retain their actual logs and source copies. The final Sections proof uses the default 200,000-heartbeat budget and preserves the same immersion, original normal atlas, given sections and ambient maps. This establishes no new section-existence theorem or unconditional embedding theorem. See `STABILIZED_NORMAL_RELEASE.md` and `StabilizedNormalAudit.md`.

T9 is the five-declaration matrix-independent Wick support leaf registered in comment 7443636223. Round 3 passed the prerequisite build, both strict proof sources, strict Checks, and `lake build CriticalEmbedding.NewBatch10.HermiteWickChecks CriticalEmbedding` with 2639 jobs. The five native axiom closures are exactly `[propext, Classical.choice, Quot.sound]`; five complete types and three anonymous boundary examples also passed. All 14 source/control inputs retained their hashes. The separate Wick package was published at `3e63b49e978619294777fbfe4bb9a4aef6423f16`, with 38/38 full-file readbacks and an exact 37-path tree delta (one selected plan was unchanged). This adds five to the preceding 83, giving 88 published checked items across the separately defined scopes. `verification/wick-publication-readback.json` records the actual nonforced expected-parent publication and readback.

The first Wick attempt failed on insufficient type information, elaboration timeouts and deprecated API names. The second repaired those issues but rejected a local reducibility attribute on an imported module definition. Both operator axiom queries were standard-only in that second attempt, but its nonzero module exit was not accepted. Round 3 removes only that attribute and completes all five gates. The first two failures remain archived. `WICK_RELEASE.md`, `HermiteWickAudit.md` and `HermiteWickHandoff.md` give the exact result and downstream use. Original #8 retains the unitary occupation representation, Gaussian/Schwartz comparison and general two-row inverse. The unconditional Theorem 1 remains open.

## T10: one generic substitution derivative identity

`PolynomialSubstitutionDerivative.lean` proves `pderiv_bind₁` for a commutative semiring, finite source index type and arbitrary target index type, using Mathlib's actual substitution and partial derivative. The interface was fixed and registered in Issue comment 7444361655 before implementation. No field, characteristic-zero, nontriviality, nonempty-source or finite-target premise was added.

The second round in `verification/substitution-derivative-2026-12-05/round-2` acquired the shared lock at 20:21:32.678458 UTC and finished at 20:21:47.976508 UTC on 2026-12-05. The prerequisite build, strict producer, strict independent Checks and final `lake build CriticalEmbedding.NewBatch10.PolynomialSubstitutionDerivativeChecks CriticalEmbedding` all actually exited zero. The prerequisite and final builds reported 1501 and 2622 jobs respectively; these are actual cached Lake builds, not claims of a clean rebuild. The one native axiom closure is exactly `[propext, Classical.choice, Quot.sound]`, and the complete type plus three anonymous examples passed. All seven source/control inputs stayed byte-identical. The first round passed prerequisites and the producer but failed Checks on four unused simp arguments. Its raw output and frozen source remain archived; round 2 deletes only those four arguments.

This release adds one theorem to the 88 already published items, for 89 checked declarations across the separate scopes: 72 theorems (including four existing named checks) and 17 definitions. Anonymous examples and complete-type queries are not additional declarations. `SUBSTITUTION_DERIVATIVE_RELEASE.md`, `PolynomialSubstitutionDerivativeAudit.md` and the machine audit give exact hashes and evidence. Neither this chain rule nor the earlier Wick map proves the general unitary occupation representation or the unconditional global theorem.

T11 is only a planned, separately registered successor coefficient identity. It is excluded from this release's verified declarations and Lean payload. The existing aggregate imports and historical verification scopes are unchanged.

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
