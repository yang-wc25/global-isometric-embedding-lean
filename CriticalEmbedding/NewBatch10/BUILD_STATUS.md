# B10 verification status — 2026-12-05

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
2. B02's published orthogonal coordinates are needed to finish the same-map
   formal injection into exactly `E (2*n-1)`. The candidate consumer preserves
   the projected Gram, not the original non-isometric Gram.
3. The entire complementary bundle equivalence at manuscript line 173 is stronger
   than the tangent injection at line 174. T5e and the full-bundle consumer are
   being treated separately, with actual inverse formulas.
4. Integrating a formal injection into a genuine immersion, the subsequent
   prescribed-metric iteration, and the unconditional Theorem 1 remain open.

No fatal mathematical counterexample to the manuscript is established here.
The oblique Gram example rejects a false adapter strengthening, while the
manuscript itself chooses isometric coordinates. Publication is a checkpoint
followed by continued work, not a stopping condition.
