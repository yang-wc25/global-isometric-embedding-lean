# C2 V2 independent source review and native check contract

Reviewer: original TB10 definition/reuse reviewer (/root/reuse_bridge).
Status: exact source and replay reviewed. No Lean command, staging, or remote write was performed by this reviewer.

## Source identity and reversible edits

I read both V2 Git blobs in full. The anonymous source is 4510 UTF-8 bytes, Git 19feae16c3b95fb42b29db383420e8cd8adfffa5, SHA-256 53310563634904281db522be843f6d969c01551fc1c70ea8cc2e2215ca00c04d. The private replay is 5616 bytes, Git b93ef92e0ccc3128b99e4898af957f8bf80fd16b, SHA-256 3fef739015ab4a25389721e453cbb46f712a544e20d5cd7f57688321b239b2a1.

The fixed original archive at 4aeafd154522337ffeb11e53c3cb278ccea04c49, verification/candidate-snapshot-01/sources.json under CriticalEmbedding/ThirdBatch10 (Git deb3995b9784f745fa4029426a6d917c5ff520e5), provided the 4519-byte V1 source (Git 2edbedba56f3f4551978907563209d9f9d90fc6a), 5625-byte V1 query (Git 8491be2993359cbd7e23b0075cb39f565c9cd807) and 878-byte published head (Git ce6bdb92464868decf6198dd75ea8912c8731953).

Exactly two unique substitutions reproduce each V2 artifact from its V1 counterpart. At original source line 44, put ring on the next line after field_simp with the same four-space indentation. At original source line 68, drop the sequence operator and its trailing ring. Applying the inverse edits to both V2 texts reproduces both original files byte-for-byte. In V2 query, remove zero-based half-open UTF-8 range [4508,5579) and replace the private declaration prefix "private theorem spectralRatioMeasureReplay" with "example"; this yields the entire V2 source. In that source remove [841,4473), which begins with the newline before " := by", retaining the two newlines before "end". The result equals the original head, SHA-256 99ac2b72b452dc8dc5749533d03660ddc91ba5e4553f57328a274fc4b2bcb5e5.

In the fixed Mathlib normalizer, the first goal retains an addition-order difference and the separate ring closes the polynomial identity mathematically. The second equality is already multiplicatively normalized after the nonzero factors cancel. The edits address the default unused-tactic check for a sequence operator with at most one goal. Native elaboration remains outstanding.

## Private verification target

V2 preserves all query instrumentation. The full ascription is #check (@spectralRatioMeasureReplay : ...), with the one independent universe uBase, full measurable-space and measure binders, original scalar/box assumptions, raw slice derivative floor, and the same measure-map domination conclusion. It prescribes no SFinite instance. Four #print axioms lines name spectralRatioMeasureReplay, CriticalEmbedding.ThirdBatch10.map_restrict_prod_Icc_le_of_abs_deriv_ge, CriticalEmbedding.NewBatch06.spectralRatio_eq_square, and CriticalEmbedding.NewBatch06.spectral_gap. The production source contains one anonymous example; a replay of its body under the private name supplies the query. There is no new public C2 theorem.

## Future independent native checks

Use a separately bound V2 source context containing the source and replay above at their logical paths. Preserve the V1 files, original 17-command specification and its zero-child busy receipt. The three V2 commands in order are:

1. lake build CriticalEmbedding.ThirdBatch10.SpectralRatioMeasureCheck
2. lake env lean -j 1 -DwarningAsError=true CriticalEmbedding/ThirdBatch10/SpectralRatioMeasureCheck.lean
3. lake env lean -j 1 -R ../notes/audit ../notes/audit/RatioNativeVerification.lean

The two direct project imports are CriticalEmbedding.ThirdBatch10.SubmersionSlicing and CriticalEmbedding.NewBatch06.SpectralRatio. The original same-import census gives 4455 transitive source modules including the candidate, nine project modules and zero requirements from the 209-module increment. N01 plus its six B07 inputs were present in the previously recorded private nine-bundle stage. B06.SpectralRatio has canonical source Git 3b50d716d522684150ce03b75f94220609168e6b, recorded at first publication d75ef15b3be1ffb308fd2a1b7c8320c2634090d1. Its 15 modern files, 560499 bytes, belong to the separate 43-file B06 supplier set. The source match and older publication evidence have been verified. Availability and compatibility for this future V2 run still require an actual validated supply or a build from the exact B06 source. The N02-only stage supplies no C2 prerequisite.

The target must actually build the V2 module. The second command must strictly elaborate the exact V2 source. The third must elaborate its exact V2 private replay and expose the full type plus all four actual axiom outputs; audit each against the allowed kernel axioms. Retain raw output and terminal status per command with unchanged inputs. No current marker, working execution directory, native result or scheduling is asserted here. These three future observations would be specific to V2. V1 positions 7-9, the two original default builds and the other original gates retain their own recorded state.
