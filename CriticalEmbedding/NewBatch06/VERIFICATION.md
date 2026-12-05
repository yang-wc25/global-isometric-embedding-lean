# First-group verification: actual commands and limits

## Fixed environment

- Lean 4.35.0, compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`.
- Existing `lean-toolchain`, `lakefile.lean`, manifest and root entry unchanged.
- Original source fixed at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
  TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`.

## Successful prepublication sequence

The following sequence started at 16:59:31 UTC on 2026-12-05 and used one
non-nested acquisition of `/workspace/shared/critical-lean-build.lock`.
`LEAN_NUM_THREADS=1` applied throughout; direct Lean explicitly used `-j1`.

| Command | Exit | Actual elapsed | Report |
|---|---:|---:|---|
| `lean --version` | 0 | 0.065 s | Fixed version above |
| `lake build CriticalEmbedding.NewBatch06.Checks` | 0 | 26.797 s | 2827 jobs |
| `lake build` | 0 | 6.521 s | 2608 jobs |
| `lean -j1 -DwarningAsError=true CriticalEmbedding/NewBatch06/Checks.lean` | 0 | 3.725 s | All 75 signatures and 60 theorem axiom reports |

Complete unedited logs and machine-readable source hashes are in
[the verification result](logs/20261205T165227.698309Z-prepublication-grouped/result.json),
[the explicit build](logs/20261205T165227.698309Z-prepublication-grouped/lake-explicit.log),
[the default build](logs/20261205T165227.698309Z-prepublication-grouped/lake-default.log), and
[the strict axiom check](logs/20261205T165227.698309Z-prepublication-grouped/strict-axioms.log).

All ten source SHA-256 hashes were identical before and after the sequence.
There are 53 production theorems, seven independently proved concrete checks
and 15 definitions. Every theorem has a distinct successful axiom query.
The axiom union is exactly `propext`, `Classical.choice`, `Quot.sound`.
The direct strict output has no errors or warnings. Lake also emitted
legacy/module-system import advisories; its full output is retained and is
not described as warning-free. Those advisories do not change its exit 0.

The separate independent audit started at 16:46:23 UTC, exited 0 in 3.930 s,
and checked the same final sources. Its full signatures, individual axiom
lists, exact hash comparison and mathematical review are recorded in `AUDIT.md`.
The nine production sources also each have a matching final-hash strict
compile in `logs/attempts/`.

## Failed and interrupted attempts

The attempt directory retains development failures; their diagnostics,
including any error-recovery axiom output, are not accepted proof evidence.
Earlier frame-selection drafts were withdrawn from publication after the
original team provided its producer; their old diagnostic logs are historical.
The current source list is precisely the ten files in `verify_first_batch.py`.

One root verification session completed only its version command, then was
canceled while still waiting for the Lake step. Its exit 130 and exact
not-started commands are recorded in
[the interruption receipt](logs/20261205T163644.614836Z-prepublication/interruption.json).
It was replaced by the successful single-lock sequence above. No other
team's process, lock, source or output was changed.

## Remaining proof obligations

This is a helper-group verification, not the repository's theorem release gate.
The default root imports a target proposition definition, not a proof of
`PrescribedMetricTarget`. Original window 6 still supplies the actual physical
data, positive Lagrangian/Hessian production, true ordinary Schur opening and
smooth physical angular continuation. The actual real-pencil/K-theory argument
and all other global dependencies remain their respective owners' work.
No success here changes the unrestricted manifold/metric quantifiers or proves
the global theorem from extra geometric assumptions.

Later physical Gram/conjugation/restriction and quadratic-bracket consumers
have separate source groups and audits. Their pending state is never merged
into the first-group theorem count. Immutable publication/readback receipts
are recorded separately after the relevant GitHub operations actually succeed.

The first publication has now also completed its isolated full-readback
verification. All four commands exited 0 with stable source hashes and the
same 60 standard-axiom closures. See PUBLICATION.md and
logs/20261205T171218.600047Z-postpublication-d75ef15/result.json for actual
postpublication commands, durations and the immutable commit identity.
