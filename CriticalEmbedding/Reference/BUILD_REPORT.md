# Actual phase-one validation

The public theorem is not proved. The commands below validate only the stated
baseline, proposed contract types, existing upstream results and four isolated
consequences. The public entry point still imports only Foundations.Target.

## Reproducible environment

- Lean: `4.35.0`, compiler commit
  `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, release Linux x86_64.
- Lake: `5.0.0-src+eb6cafb`.
- Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- Existing export: `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`.
- Checked Lean main: `9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed` plus this
  Reference-only packet. Its `lake-manifest.json` blob is
  `a6c3c72629c4c9cf5736e04bae9707f7ec47f9b0`, identical to the manifest
  generated here by the unchanged Lake configuration.
- Before publication, synchronized all files of the newer main
  `7c99b985a69323ae05c52f1eee903bcb1fd18e6b`. The new Foundations and
  Convergence phase-one files retain their exact remote blob hashes. This
  changes neither the public entry point nor the dependency configuration.
- The original source snapshot and fixed paper were checked against their Git
  blob hashes. The paper blob is `c823daa54a9eac94ac2c2fc5926082c84ab415ab`.
- `lake update` returned 0. `MATHLIB_NO_CACHE_ON_UPDATE=1` prevented a redundant
  full-cache fetch; the documented cache command then obtained the required
  imports. Its completion reported 3699 decompressed objects and exit 0.
- Identical clean pinned upstream builds and the official runtime were shared
  by hard links to avoid duplicating gigabytes. No other window's source or
  configuration was changed. The runtime binary and shared library SHA256
  matches were checked before reuse. Compile receipts below are this window's
  actual commands, not inferred from another window's successful build.

## Completed commands

All commands run from the snapshot root with the pinned runtime on PATH and
`LEAN_NUM_THREADS=1`. The log contains the absolute working directory and argv.

| Command | Observed result | Log |
|---|---|---|
| `lake build` | Exit 0, 2608 jobs, 97.13 s. The existing root is only the target interface. | `logs/baseline-build-serial.log` |
| `lake build CriticalEmbedding.Reference.InterfaceDraft --fail-fast` | Exit 0, 2607 jobs, 14.20 s. Definitions elaborate; no construction is proved by this command. | `logs/interface-build-serial.log` |
| `lake env lean -j 1 CriticalEmbedding/Reference/Checks/Inventory.lean` | Exit 0, 3.94 s; inventory theorem printed only the standard three axioms. | `logs/inventory-check.log` |
| `lake env lean -j 1 CriticalEmbedding/Reference/Checks/Estimates.lean` | Exit 0, 3.59 s; all three declarations printed only the standard three axioms. | `logs/estimates-check.log` |
| `lake build CriticalEmbedding.Reference.ReuseChecks --fail-fast` | Exit 0, 3780 jobs, 156.64 s; fourteen selected upstream declarations and the finite-components instance checked. | `logs/reuse-checks-build.log` |
| `lake build` after synchronizing `7c99b985a69323ae05c52f1eee903bcb1fd18e6b` | Exit 0, 2608 jobs, 3.56 s. Existing objects were replayed; the public entry point remains the target interface. | `logs/prepublication-rebased-build.log` |

The final upstream axiom lines are in ReuseChecks itself, not only output from
transitive source files. Their names were independently compared to the fourteen
`#print axioms` commands. Each printed exactly `propext`, `Classical.choice`,
`Quot.sound`. A source scan with
`rg -n -g '*.lean' '\b(sorry|admit|axiom)\b' CriticalEmbedding/Reference`
returned 1 with no matches; this is the normal no-match exit, not a build failure.

The old source files produce module-system and style warnings. These commands
did not disable Lean errors or admit any goal to obtain success.

## Attempts that did not establish success

- The first two-thread baseline build was interrupted during severe shared-host
  resource contention. The execution tool returned 130. Its log confirms that
  InducedMetric and the original Target file had compiled, but not the full
  build. It is preserved as `logs/baseline-build-interrupted.log`.
- Three additional independent stdin probes were stopped with exit 130 to
  reduce contention; the proof analysis identifies them. Their stopped runs
  were not counted as proof receipts. The final isolated checks above succeeded
  in the single serial chain.
- The first inventory-file check returned 1 because a module documentation
  command preceded `import`. Changing it to an ordinary comment corrected the
  file without changing its theorem or proof. The failure remains in
  `logs/inventory-check-attempt1.log`; the later successful receipt is separate.
- A temporary 40-second diagnostic compile timed out during the same resource
  contention. It was not used as evidence of a source error or of completion.

## Limits of these receipts

The four isolated proofs establish only coordinate arithmetic and conditional
norm/scalar estimates. They do not prove the geometric inputs assumed by those
estimates. The selected old theorems retain all their original assumptions.
The local Janet–Cartan main theorem has not been built in this window, and is
not a dependency of the new Reference interfaces. The fixed-SHA upstream CI
evidence in `logs/upstream-ci-excerpts.json` is separate from the local build.

No custom axiom, typeclass premise containing the main theorem, or replacement
local/parallelizable/extra-coordinate endpoint was introduced. A final release
still needs an actual Theorem 1 declaration, its complete proof, a full assembled
build and `#print axioms` on that proved theorem. Those conditions are not met.

## Published-source readback and rebuild

The first packet was published as
`be6b16f83b173e95ffd2b25a2a9f6f7817352429`, with synchronized parent
`03a4ae9d9160d9e47416e9fc4813452f474171df`. The ref update used that exact
`expected_sha` and `force=false`. It changes only thirty files under Reference.
The intervening Correction and Stress packets were synchronized without edits.

All thirty files were subsequently fetched in full at the published commit.
Every returned blob and full content matched the checked local source; the
per-file result is `logs/publication-readback.json`. Local byte hashes were
checked again immediately before these serial commands:

| Published-source command | Result | Full log |
|---|---|---|
| `lake build` | Exit 0; 2608 jobs; 3.77 s. | `logs/postpublication-be6b16f-baseline.log` |
| `lake env lean -j 1 CriticalEmbedding/Reference/InterfaceDraft.lean` | Exit 0; 4.91 s. | `logs/postpublication-be6b16f-interface.log` |
| `lake env lean -j 1 CriticalEmbedding/Reference/Checks/Inventory.lean` | Exit 0; 2.96 s. | `logs/postpublication-be6b16f-inventory.log` |
| `lake env lean -j 1 CriticalEmbedding/Reference/Checks/Estimates.lean` | Exit 0; 3.44 s. | `logs/postpublication-be6b16f-estimates.log` |
| `lake env lean -j 1 CriticalEmbedding/Reference/ReuseChecks.lean` | Exit 0; 7.72 s. | `logs/postpublication-be6b16f-reuse.log` |

All eighteen named axiom outputs were checked again, uniquely by declaration
name, against these new logs. They again contain exactly the standard three
axioms; `logs/postpublication-axioms.json` records each result. The source scan
in `logs/source-scan.json` has no matches. This rebuild does not change the
unproved status of the reference construction or the global main theorem.
