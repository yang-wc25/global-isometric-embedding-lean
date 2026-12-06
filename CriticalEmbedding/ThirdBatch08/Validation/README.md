# Validation records for T8-A

The final sources are `../DiophantineBadSet.lean` and
`../IndependentChecks.lean`. `FINAL_INPUTS.json` records their exact byte
identities, the original root/configuration identities, the fixed packages and
the selected successful gates. `../INDEPENDENT_AUDIT.md` gives the separate
review. The root default build verifies the existing target proposition only.

## Directly readable successful outputs

* `final-native-checks.log`: the final strict fresh-process queries and five
  anonymous checks, actual exit 0.
* `final-targets.log`: final explicit two-module Lake build, actual exit 0,
  2604 jobs and no warnings in this output.
* `default-entry.log`: unchanged default root, actual exit 0, 2608 jobs. Its
  seven existing module-format warnings are retained verbatim.

The original native command supplied the recorded `LEAN_PATH` and used the
fixed Lean 4.35.0 binary with `-j1 -DwarningAsError=true`. The Lake commands
used the original root config/manifest and a `--packages` override pointing to
private, copy-on-write views of the exact pinned checkouts. The override changes
where a package is read and where temporary outputs are written; it changes no
revision or Lean source. Actual complete argument arrays are in the archive.

On a normally populated checkout using the committed pins, the corresponding
project commands are:

```sh
lake build +CriticalEmbedding.ThirdBatch08.DiophantineBadSet +CriticalEmbedding.ThirdBatch08.IndependentChecks
lake env lean -j1 -DwarningAsError=true CriticalEmbedding/ThirdBatch08/IndependentChecks.lean
lake build
```

These are reproduction commands, distinct from the host-specific absolute
commands actually recorded. `run_native.py` and `run_lake.py` preserve the
window's final execution helpers; their scratch/cache paths are environmental,
not additional repository dependencies.

## Complete history without duplicate source copies

`RUN_HISTORY.json` is a lossless, content-addressed archive of the original
per-attempt text files. Each `entries` record gives the path relative to this
Validation directory, byte length and SHA256. Its exact UTF-8 content appears
once in `blobs[sha256]`. Reading that string and encoding it as UTF-8 recovers
the original file bytes. Repeated frozen source snapshots share a blob. The
extra `source/` copies used as compiler working directories have the same
recorded source hashes as the retained `.lean.txt` snapshots and are omitted
as duplicates.

The archive includes successful and failed native/Lake receipts and full raw
stdout, cache lock-busy records where no subprocess began, the actual targeted
cache restore, and the filesystem/device probes. A probe or a queued lock is
not counted as a proof compilation. In the producer-04 bundle, the producer
exited 0 and the first independent consumer exited 1; both exit statuses and
the wrapper's failure are preserved separately. The corrected consumer passed
later. The earlier `lake-A-02` success had two check-file format warnings, and
the final `lake-A-03` output records their removal.

`PLAN_PUBLICATIONS.json` preserves the earlier phase-one CAS/readback evidence,
including the unsuccessful first T8-B ref update and its rebased successful
retry. Publication of the current proof packet has its own later verification;
these earlier plan records are not proof-packet upload evidence.
