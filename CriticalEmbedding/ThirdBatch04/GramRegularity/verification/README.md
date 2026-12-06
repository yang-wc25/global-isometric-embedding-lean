# Validation records

The accepted sources are `Algebra`, `Dimension`, `Differential`, `Incidence`, `HomogeneousFrame`, `All`, and `Checks`. The current aggregate contains ten proved theorems. H3–H9 have published plans and local candidates; H4/H5 have a successful actual author gate, while their independent gate is pending. None of these successors is counted in the accepted aggregate yet. The initial seven declarations were planned in commit `24609a3d7ce70f92c946130ae7989a41a3e6feb6`; G9 was planned in `49a027ffa94a282ffe89fb7d72fb12d05785ea1e`. Source hashes and complete commands are recorded with each run.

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
| `lake-coefficients-10-01`, `lake-default-10-01`, `author-checks-10-01` JSON/log pairs | Current ten-declaration package; actual formal Lake/strict commands, full signatures, per-theorem kernel axioms and unchanged inputs. |
| `independent-homogeneous-native.json`, `independent-ten-native.json` | Five-command fresh H1/H2 source/complex-boundary run, followed by a separately recorded three-command integration into the independent G9 output prefix. |
| `homogeneous-author-01` JSON/log pair | H1/H2 author's first strict source attempt, matching frozen headers and both complete signature/axiom queries. |
| `affine-publication-01.json`, `lake-coefficients-post-01`, `lake-default-post-01`, `author-checks-post-01` | Complete eight-theorem immutable-commit readback and real postpublication validation, all passed before expanding the aggregate to ten. |
| `affine-rebase-01` JSON/log pair | Actual combined explicit/root rebuild after the first ref-update failure and observed concurrent main advance; exit zero, 2784 jobs. |
| `lake-coefficients-02`, `lake-default-02`, `author-checks-02` JSON/log pairs | Eight-declaration package before its publication, with its own entry hashes, complete signatures and individual kernel axiom lists. |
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

`AffinePacket.json` records the files at immutable affine publication `4de6e08e7730b58b10643f4c2e6af3dbc7e8c3ca`. Later aggregate and report changes do not alter that historical receipt. The H1/H2 publication packet records its own new source and entry hashes separately.

## Ten-theorem publication and pending successors

`ten-publication-01.json` records the actual `1cd68b060868be35f0c8db1619c878e752d39cab` publication, exact parent, non-forced ref update, full 27-file readback and preserved other leaves. The `lake-coefficients-10-post-01`, `lake-default-10-post-01`, and `author-checks-10-post-01` JSON/log pairs are the subsequent real zero-exit runs at 17:24 UTC. They use the unchanged ten-declaration inputs. The strict query prints all complete types and exactly the standard three axioms for each theorem.

`pivot-gram-plan-publication.json`, `homogeneous-incidence-plan-publication.json`, and `quotient-family-plan-publication.json` record immutable phase-one document readbacks; they are not proof validation. The new H3–H7 sources remain pending. `cache-schur-01` records actual narrow cache retrieval; `lake-rectangular-schur-01` records the actual existing-ancestor build. Neither validates a new theorem. `h3-gate-01-cancelled.json` and its 28-byte log record cancellation of only a duplicate waiting request, before any native command started; the original H3 strict request was retained.

`TenPacket.json`, like `AffinePacket.json`, is an immutable historical snapshot. The graph and documentation in this checkpoint describe later pending work, and are not substituted into earlier native receipts. The next intended aggregate has fourteen declarations (G1–G7, G9, H1–H6); H7 is a separate later successor. `All.lean` and `Checks.lean` remain at ten until the four new declarations have actually passed their gates.

At the 18:17 UTC checkpoint, the original H3 strict request had actually run and exited 1 on one unused final `simp` argument. `failed-schur-gram-01-source.txt` and `failed-schur-gram-01.log` preserve that exact failed attempt; it is not an accepted proof or axiom gate. The sole correction removes the redundant argument, leaving the frozen theorem header unchanged. The second strict/query attempt is pending.

## Subsequent actual author result and phase-one readbacks

`pivot-gram-author-01.json` and its original log record the first strict H4/H5
source run at 18:24:09–18:24:23 UTC on 2026-12-06. It exited zero, printed
both complete theorem types and exactly `propext`, `Classical.choice`, and
`Quot.sound` for each, and preserved every recorded input and all ten package
pins. `pivot-gram-author-01-source.txt` is the exact 5002-byte source of that
run, Git blob `9d092dfae6c4bcf2b2d4eeb11bd37c02240470ae`. This archive is
not a new canonical Lean import. The separate fresh-prefix independent
source/consumer gate is still pending, so this author result does not expand
`All.lean` or `Checks.lean`.

`documentation-checkpoint-publication.json` records the 21-file full readback
of `600810263c56a531e9276bc9e67dea60f2a9aa89` and preservation of every other
leaf. `nondegenerate-cover-plan-publication.json` and
`quotient-incidence-plan-publication.json` record the three-file phase-one
readbacks at `e404823831d22b2512d158d4d6337c9d815faa31` and
`1c7467f0ef4fadc22045f17074487b1e94a4cc0b`. All three are document-only
publication records, not native theorem gates.

H8 covers the actual nondegenerate homogeneous Gram bad set by its rank and
pivot charts. H9 composes H7 and H8 on an explicitly rank-bounded smooth form
family, keeping the original equation `P D Pᵀ=0` and one common raw tangent.
Their bodies and real degenerate/moving-pivot consumers are prepared locally
after full plan readbacks but have not run in Lean. H7, H8 and H9 remain
separate successors to the fourteen-declaration H1–H6 integration plan.
The current accepted count is still ten; the root remains a target
proposition rather than a proof of Theorem 1.
