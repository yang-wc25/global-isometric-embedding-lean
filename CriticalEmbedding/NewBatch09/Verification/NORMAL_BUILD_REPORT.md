# Actual verification of the normal-strain consumers

## Scope and source freeze

This is the fourth B09 package: NS1–4, PN1–4 and LN1–4, twelve Lean
sources under `Normal/`. Source hashes in `Logs/strain-third/receipts.json`
were checked before and after each of the thirteen actual compiler commands.
They match the final files and both independent audit records. The run used
main `83cdb6fdf70f87f272cbbf69e3e2d4e1eeca03a5` and the unchanged pinned
Lean 4.35.0, Mathlib and globalEmbedding dependencies. The shared compiler
lock is `/workspace/shared/critical-lean-build.lock`; no other team's process
was interrupted. FR1–4 sources and their separate verification are excluded.

## Actual successful commands

The root ran this finite verifier:

```sh
python3 CriticalEmbedding/NewBatch09/Verification/verify_normal_consumers.py --tag strain-third --base 83cdb6fdf70f87f272cbbf69e3e2d4e1eeca03a5
```

The complete literal command arrays are in the receipt. The first command
was the real Lake executable with these explicit targets:

```sh
lake build CriticalEmbedding.NewBatch09.Normal.Checks CriticalEmbedding.NewBatch09.Normal.ProjectedChecks CriticalEmbedding.NewBatch09.Normal.LocalChecks CriticalEmbedding
```

It exited zero and reported 3879 jobs. Each of the twelve listed source
modules then passed its own fresh invocation of Lean with `-j 1
-DwarningAsError=true`, an explicit repository root and local olean/ilean
outputs. Those invocations use the same frozen source, not a replacement
check file. Existing module-system migration messages remain in the full
Lake output; no warning-free Lake claim is made.

| Actual process | Exit | Seconds | Full raw output SHA-256 |
|---|---:|---:|---|
| `lake` | 0 | 22.89 | `02c8cd4f67cf3f73b7bccafa7fea5c22708c7eeac565e8dcf7995a40a22b3c7a` |
| `strict-HessianPair` | 0 | 8.02 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `strict-NormalStrainJets` | 0 | 19.72 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `strict-ChartNormalStrain` | 0 | 10.55 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `strict-Checks` | 0 | 6.49 | `c109a43e3fed2dc7f352ef4123aa5e4f2294f63c09c4246b34d788b0c2dd3168` |
| `strict-ProjectedHessianPair` | 0 | 5.73 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `strict-ProjectedNormalStrain` | 0 | 19.98 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `strict-InitialShapeStrain` | 0 | 5.53 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `strict-ProjectedChecks` | 0 | 3.29 | `3f57a75ab6ed3cf7f1364bd61bee518df9f01383423872fa07bf0e750c1e0795` |
| `strict-LocalShapeRegularity` | 0 | 6.35 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `strict-LocalNormalStrain` | 0 | 5.56 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `strict-InitialWeightedStrain` | 0 | 4.17 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `strict-LocalChecks` | 0 | 2.47 | `4d40b28f9cde393c0e214109480bfd4bcc9921bd0989c576b443ab72b7a9651c` |

## Independent receipt and axiom coverage

`Logs/strain-audit.json` matches all thirteen raw logs, source hashes and
process exits to the original receipt. `Verification/validate_normal_consumers.py`
was actually run by the reviewer and coordinator; it returned exit zero with
28 public declarations, 34 exact query results and no error. Its full output
record is `Logs/strain-source-scan.json`.

The twelve sources have 22 public producer definitions/theorems and six
regression theorems. Every one is covered by its exact-name `#print axioms`
query. The six additional queries concern actually reused exports. Each
query is matched both to the source line reported in the Lake output and to
the corresponding fresh strict output, in source order. All 34 actual results
contain exactly `propext`, `Classical.choice`, and `Quot.sound`. The validator
permits legitimate subsets or no axioms; it does not manufacture an expected
result from that observation. No source contains a proof placeholder, custom
axiom, opaque substitute or assumed declaration according to the complete
uncommented source scan. The successful logs contain no `sorryAx` or error.

## Earlier failed attempts

* `Logs/normal-first/`: the NS-only Lake attempt exited 1. NS1 built; the
  explicit type argument for NS2 collided with the local notation. Its raw
  output and exact recovered failed source are retained.
* `Logs/strain-first/`: the eight-source Lake attempt exited 1. NS2 and PN1
  built, while the chart bridge and projected identity exposed API/typeclass
  and syntactic beta-reduction issues. All eight failed source snapshots,
  source-hash recovery description, original runner and raw output remain.
* `Logs/strain-second/`: the twelve-source Lake attempt exited 1. NS/PN
  identities and the local immersion regularity built, but the initial-radius
  consumer needed concrete norm instances and a fully applied equality of
  native functions. All twelve failed source snapshots and runner remain.
  A deprecated proof lemma in the NS checks was also replaced before the
  final fresh strict runs.

The successful files preserve the planned mathematical signatures: no
extra hypothesis was inserted to make a failed proof pass. Outputs containing
error-recovery `sorryAx` from failed elaboration are evidence of failure only;
they are never counted among the successful axiom results.

## Rebase and mathematical boundary

The exact main synchronization from the tested base to
`f4314ecd4a9bc2d461dcf3fb2d6040f71d27ec9a` read back 182 changed Git blobs.
It changed no existing Lean file, no Lake configuration, package pin or root
entry. `Logs/main-sync-f431.json` records every exact blob and local source.
This synchronization did not change the tested import closure. Any later
publication rebase is recorded separately rather than described as a new
compiler run.

These consumers prove actual full mixed-tensor bounds and the guarded initial
radius conclusions described in the three audit documents. They do not
construct the uniformly controlled Q04 correction, prove the original
residual tends to zero, preserve global embedding separation, or prove
Theorem 1. The root `CriticalEmbedding` entry still imports a target proposition
definition. Passing that entry's Lake target is not an end-to-end proof.
