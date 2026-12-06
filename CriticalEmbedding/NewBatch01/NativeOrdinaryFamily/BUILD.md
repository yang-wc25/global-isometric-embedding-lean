# AH38 author verification

Lean 4.35.0 checked `CriticalEmbedding.NewBatch01.exists_native_ordinary_family_at_elected_mixedStress_angle` in `Reference.lean`. The file exports one theorem and uses three private lemmas. The final source has SHA256 `7594666ea7a5831f9c3ab31b9e5c3b6cf66a1fabd081e2eed6812eb3b3f3f795` and Git blob `5635bce51cd6b391aaaef33f7e504af9e0831922`.

## Registered statement

The initial 3986-byte statement was registered in Issue 1 comment `7448012862`. Before any compilation, comment `7448073143` added the reference readout’s analyticity at the same ordinary angle. The compiler input contains the resulting 4011-byte public head verbatim, with SHA256 `ebd67e493a3b7fdc0633f5a28436da4770d50678b0bf23e557c4b764757cb0d1`. The earlier source, query and plan are preserved. [Registration](Logs/phase1.json) · [Supplement](Logs/phase1-v2.json) · [Final statement and proof plan](DAG.md)

The reference chart, center and readout precede the quantifier over prescribed metrics. The accumulation statement uses the intersection of the two open neighborhoods. On the material and angular product guard, the moving Schur equation characterizes physical kernel dimension two. This gives the corresponding readout uniqueness, and positive Gram normalization preserves that same moving kernel. The Haar estimate uses the reference-preserving family and its original closed angular guard. The square budget, high-point normal surjectivity and the caller’s chosen ordinary mark enter as in the registered statement. [Proof](Reference.lean) · [Dependency map](REUSE.md)

## Commands and outcomes

Each compiler process held the shared build lock once. The formal commands use `-j1 -DwarningAsError=true`. The source and the fresh query used separate lock acquisitions in round 02.

| Record | Operation | Exit | Elapsed | Observed result |
| --- | --- | ---: | ---: | --- |
| [Author 01](Logs/author-01/receipt.json) | Compile the first v2 source | 124 | 34.22999 s | The controller stopped Lean at its 34-second budget. No object was produced. |
| [Diagnostic](Logs/probe-01/receipt.json) | Instrumented copy with 40000 heartbeats | 1 | 17.36758 s | Elaboration reached the finite-jet transfer to quadratic germs and reported its deterministic heartbeat limit. |
| [Author 02 source](Logs/author-02/source-receipt.json) | Compile the final source | 0 | 34.82354 s | Empty compiler output. The controller allowed 55 seconds for this source alone. |
| [Author 02 query](Logs/author-02/receipt.json) | Fresh import, `#check @…` and `#print axioms` | 0 | 16.55819 s | One declaration and three standard axioms. Lean’s default printer folded the conclusion following the reference chart’s three existential binders. |
| [Author 03 full query](Logs/author-03-full/receipt.json) | Fresh import with `pp.deepTerms true`, full `#check @…` and `#print axioms` | 0 | 9.88508 s | 13467 bytes and 137 lines. The expanded result contains the readout analyticity, final Haar inequality and all three axioms. |

The successful source factors the transfer of physical jets into a private lemma with explicit model and angular spaces. It pulls each quadratic form back through the inverse angular coordinate equivalence. This keeps the source theorem head fixed and discharges the affine quadratic germ condition of AH29. The retained diagnostic source contains additional elaboration markers and uses a smaller heartbeat limit. [Attempted source](Logs/author-01/Source-input.lean.txt) · [Diagnostic output](Logs/probe-01/raw.log) · [Final input](Logs/author-02/Source-input.lean.txt)

## Provenance

The author prefix selects the actual published versions of all six direct producers at main `840273db0a38a5a8555462d01ed97ef893b70495`. The dependency intake records SHA256 values, published Git blobs, Lake producer evidence and the objects selected from 136 project and pinned upstream modules. It also lists 100 direct Mathlib roots and all ten package pins. The private output prefix uses symlinks to the verified objects. [Dependency intake](Logs/dependency-intake.json) · [Main synchronization](Logs/main-sync-840273db.json)

The sole target object is `CriticalEmbedding/NewBatch01/NativeOrdinaryFamily/Reference.olean`, SHA256 `3a08e93955e9796684d2d44890ce3346f7f9dcb3e48b44a6d233bf5368319236`. The 02 source and query receipt has SHA256 `c3c0a486d56bb6a246a1b32c2006edf1ab33f6a64be2448b9b9e19035534140e`. The query reports `propext`, `Classical.choice` and `Quot.sound`. [02 query input](Logs/author-02/Query-input.lean.txt) · [02 query output](Logs/author-02/Query.log)

The query-only round 03 verified the same object and printed the complete type. Its raw output contains zero instances of the pretty-printer elision character. The expanded output has SHA256 `15a8fd93b8de79c874d140383c36b4ce941cc1205ed76219262aea22258db12b`. The receipt has SHA256 `f5f17c4c4b86ae111165e5d3e693a70ff6f5c7835f8cba338fe588fed6c0f493`. [Full query](Logs/Queries.lean) · [Complete type and axioms](Logs/author-03-full/Query.log) · [Query-only receipt](Logs/author-03-full/receipt.json)

## Coordinator canonical verification

The explicit Lake build included `All` and `Checks`; `Checks` imports the
anonymous `Consumer` module as well as the one production declaration.
The three actual commands all exited zero.

| Gate | Result | Elapsed |
| --- | --- | ---: |
| `lake build ...NativeOrdinaryFamily.All ...NativeOrdinaryFamily.Checks` | 3234 jobs, exit 0 | 156.332729453 s |
| `lake build` | 2608 jobs, exit 0 | 7.202132203 s |
| `lake env lean -j1 -DwarningAsError=true .../Checks.lean` | One full production type and standard-only axiom query, exit 0 | 32.665368099 s |

The114 project and control inputs are identical before, after and at the
independent reread. The first command released its shared lock when it
finished. The later two commands acquired a new lock after250.130082800
seconds in the queue. That wait is recorded separately from compile time.
The fresh canonical output is13285 bytes and135 lines, has no elision
character, and reaches the final Haar inequality. Its single axiom report
contains exactly `propext`, `Classical.choice`, and `Quot.sound`.

Receipt SHA256: `0c06d4fd392f94c5b136de14794151d95fe616d5e0aa83afe4895e847693cbf7`.
The actual default raw log is `c7c02ce2566ba37711c7bb8eee98146d1ac49f9e6c55616552ad3c23174ea963`;
the fresh query raw is `839ee72d58fbe85ec2f45468ab1508003461ae1b6578056e631129ff5a23d217`.
[Canonical receipt](../Logs/lake-native-ordinary-family-01/receipt.json) ·
[Complete canonical type and axioms](../Logs/lake-native-ordinary-family-01/canonical-axioms.log) ·
[Independent audit](Audit.md)

The anonymous integration check had a real declaration-elaboration defect
in its initial binder syntax. Its failed source and diagnostic output are
retained. Moving the identical logical binder list inside an explicit
`forall` closed the type; eight bound proof names received an underscore
prefix solely to match the explicit-binder linter. The same six universes,
17 typeclasses and all original mathematical inputs and outputs remain.
The final consumer strict run took21.602 seconds and exited zero with
empty output. The production theorem's4011-byte head was unchanged.
[Consumer plan and revision](CONSUMER_PLAN.md) ·
[Binding revision receipt](Logs/consumer-phase2.json) · [Consumer](Consumer.lean)

These gates establish the registered conditional local family and its
actual radial-readout consumer. The default public target remains the
prescribed-metric embedding proposition awaiting its complete proof.
