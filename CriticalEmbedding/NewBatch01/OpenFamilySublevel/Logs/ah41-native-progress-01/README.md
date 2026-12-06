# AH40 / AH41 actual native progress, archive 01

Status: partial native verification, with complete proof texts and raw evidence. Theorem 1 remains OPEN. This checkpoint preserves substantive work while the existing independent compiler process waits for the original shared lock.

## Mathematical contribution

AH40, `second_host_sublevel_of_bounded_directional_witness`, converts the existing unit-coefficient quadratic sublevel estimate into the estimate for an actual bounded physical witness. With `L` the actual homogeneous-coordinate map and `m = b / (((1 + ‖L‖) * M)^2)`, the proof establishes `0 < m ≤ λ`, normalizes the original quadratic form by `λ⁻¹`, and invokes the unit estimate at `t/m`. It keeps the original exponent `1/N`, the same measure, family, angular set and parameter set. No measurable or continuous selection of the witness is required.

AH41, `exists_open_gram_unit_mixedStress_sublevel_bound`, fixes the Haar measure before choosing an open material neighborhood and common constants. Its contradiction argument applies the earlier compact-family result to the compact set consisting of the reference material and a convergent sequence of failing materials. The parameter space is a normed real space; finite dimensionality, completeness and local compactness are not added. The returned neighborhood can shrink and the exponent can change. Its anonymous consumer retains the identical neighborhood, constants and unit estimate, then applies AH40 with that neighborhood for every positive witness lower bound and norm budget.

See [MATHEMATICAL_HANDOFF.md](MATHEMATICAL_HANDOFF.md) and [review-proof.json](review-proof.json) for the exact quantifiers, unchanged source identities, and remaining geometric obligations.

## Actual checks preserved here

| Attempt | Actual result | Scope |
|---|---|---|
| 01 | Outer exit 1 | Eight published dependencies compiled, then a missing Mathlib import caused failure. No new theorem gate ran. |
| 02 | Outer exit 0; sixteen Lean exits 0 | Thirteen dependencies, AH40 producer, its All entry, and a separate fresh public signature/axiom query. |
| 03 | Outer exit 1; zero Lean commands | Original source bytes were restored; package source-root lookup then failed before compilation. |
| 04 | Outer exit 1; 121 Lean exits 0, then an external timeout | 117 dependencies and four AH41 author gates passed. The subsequent published AH38 dependency timed out; AH40 NativeConsumer and its Checks were unrun. |

The two original full public outputs are provided under `public-output/`. They report only `propext`, `Classical.choice` and `Quot.sound`. AH40 has four universes and six typeclass parameters; AH41 has six universes and nineteen typeclass parameters. These are actual queries on the proved named lemmas, not a query on a proposition definition.

Attempt04's final AH38 command ran for 240.152248987 seconds, had null Lean exit status, empty stdout/stderr, and no output artifact. Its immutable source is `NativeOrdinaryFamily/Reference.lean`, blob `5635bce51cd6b391aaaef33f7e504af9e0831922`. The timeout supplies no Lean type-error diagnosis. A future resource-controlled retry remains work to do.

The independent attempt05 is excluded because it was still in the existing shared-lock queue when this archive was frozen. No accepted attempt05 or Lake result is asserted here. Canonical new Lean files in this publication: **zero**. All eight full source inputs are archived as `.lean.txt`.

## Recovery and reuse

The tested input snapshot is `26ba8dabbf2117d6f66bd659dd1e9c6acc55caca`, tree `7c62ed559a41ebddc7d21ad152391b5a6ded0cdb`. The ten package pins, Lean 4.35.0 binary identity, complete import-view manifests, exact commands, stream bytes and generated-artifact identities are retained.

Four supplemental project sources were recovered as the original published bytes and actually compiled successfully in attempt04. The old `missing_other_branch_inputs` field was copied from the initial intake and is historical; the supplement manifest and actual command receipts establish their later availability. The original receipts remain unedited.

The fixed globalEmbedding package's `GlobalEmbedding` and `Upgrade` libraries use their declared `src/Foundations` and `src/Upgrade` roots. Attempt04 honors those roots. The original library configuration and pins are unchanged. Compiled import groups are exposed through an owned view; new outputs are ordinary files in a separate owned stage. Shared caches were read only.

## Evidence layout and reconstruction

`archive-index.json` identifies all 47 ordered base64 parts and the compressed and uncompressed digests. `archive-members.json` records every original member, size, SHA-256 and Git blob. Concatenate the part contents after removing their line endings, decode base64, then decompress XZ. The resulting tar contains 484 regular members, 42,206,172 member bytes. Its SHA-256 is `187b69498eebe41c3eeb0c276d8783e4ba306daeb1d12d5e818e27a4b1791e8b`; the XZ SHA-256 is `d80426d2211c1ca05dfd18bd0b7d98036e2dfd917cd70d5f13389dae363857b4`.

The archive contains exact finished-attempt command records, stdout/stderr, input/artifact identity manifests, source inputs, runners and supporting reviews. Compiled binary artifacts themselves are not in the tar. Local Lake preflight proposals and the live attempt05 are excluded. The three current review receipts are separate readable files. Earlier phase-one publication receipts concern the earlier documentation commit and cannot attest to this checkpoint's future publication.

## Outstanding work

Complete the independent native gates, resume the AH38 predecessor and AH40 anonymous consumer, then perform the explicit joint Lake targets, default Lake build and fresh Lake public query under verified isolation. Preserve every failure and actual result before formal canonical publication.

The original geometry and probability owners still supply the actual mixed Hessian and physical witnesses, one uniform admission of all installed/comparison records into the specific returned neighborhood, and the actual sampling/density/event conversions. A fixed C³ comparison radius does not itself force every record to converge to the reference material. No assertion about the final universal dimension threshold, global smooth embedding or equality with the original metric follows from this checkpoint alone.

Work continues with the same three direct agents. No new claim, branch, force push, replacement lock, descendant agent, schedule or wake-up is introduced.
