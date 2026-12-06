# Validation records

The accepted source chain is `Algebra`, `Dimension`, `Differential`, `Incidence`, `All`, `Checks`. The initial seven declarations were planned in commit `24609a3d7ce70f92c946130ae7989a41a3e6feb6`; G9 was planned in `49a027ffa94a282ffe89fb7d72fb12d05785ea1e`. Source hashes and complete commands are recorded with each run.

## Commands on the unmodified project configuration

```sh
lake build CriticalEmbedding.ThirdBatch04.GramRegularity.All CriticalEmbedding.ThirdBatch04.GramRegularity.Checks
lake build
lake env lean -j1 -DwarningAsError=true CriticalEmbedding/ThirdBatch04/GramRegularity/Checks.lean
```

The execution used Lean 4.35.0, `LEAN_NUM_THREADS=1`, and the existing shared build lock. All ten actual dependency Git heads matched the project manifest. No `local-packages.json` override was passed to these commands. That temporary environment probe is deliberately excluded from the published validation packet.

## Records and their scope

| Files | Scope |
|---|---|
| `lake-coefficients-02`, `lake-default-02`, `author-checks-02` JSON/log pairs | Current eight-declaration package, actual formal Lake/strict commands, full signatures and individual kernel axiom lists. |
| `independent-native.json` | Original seven declarations, from an initially empty independent project output directory; full raw process output, source hashes, independent consumer and boundary examples. |
| `independent-g9-native.json` | Separate G9 dependency-chain rebuild and the updated eight-declaration entry/query modules. |
| `author-g9-lake.log`, `author-g9-strict-02.log`, `author-g9-strict.sh` | Author's initial G9 Lake build, strict source compile, frozen-signature example and axiom query. |
| `lake-coefficients-01`, `lake-default-01`, `author-all-01`, `author-checks-01` | Earlier seven-declaration state. Their source hashes identify the old `All`/`Checks`, so those receipts are not substituted for the new aggregate. |
| `dimension-dev-01`, `differential-dev-03`, `author-algebra` | Successful original source-development checks. |
| `lake-ancillary-01`, `cache-default-01`, `cache-gram-incidence-01` | Actual existing avoidance build and narrow dependency-cache preparation. Cache retrieval is not a proof check. |
| `failed-derivative-only-01.log`, `failed-derivative-range-02.log`, `failed-g9-import-01.log` | Preserved failed attempts, never counted as passing source or axiom gates. The last is a search-path shadowing failure fixed without changing G9. |
| `run_lean.py` | The driver used for the recorded early direct native checks. Formal final Lake runs use the original root configuration. |

A log from a failed elaboration can mention `sorryAx`; that process failed and supplies no accepted declaration. The passing strict receipts enumerate each named theorem's actual kernel axioms. The accepted sources have no `sorry`, `admit`, or custom `axiom`.

The default root currently imports only the prescribed-metric target proposition. Its successful build is recorded with that precise meaning; it is not an end-to-end proof of Theorem 1.
