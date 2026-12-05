# Finite Gram readings

The section below records the version published at `799d5b714f471e911dccd84754a02b352d8ce600`.
The later joint-import repair is documented in the final section and in
[Compatibility.md](Compatibility.md). Historical receipts remain unchanged.

One production source exports one theorem,
`CriticalEmbedding.NewBatch01.contDiffOn_quadraticCoefficientFunctional_comp_iff_basis_readings`.
The formal author-05 build of that version used Lean 4.35.0, `-j1 -DwarningAsError=true` and the
published producer's objects for `FiniteJet` and its two B07 dependencies.
That published source has SHA256
`7a20afdb885c99bfc0e6bd51f43caf68d8eee141b1b0b30bcbf68aa6aa7c0fd6`
and Git blob `705a1adc379cca31a177342b267ef8c7b6add60c`.
[Production source](FiniteReadings.lean) · [Dependency intake](Logs/dependency-intake.json)

| Published version author gate | Seconds | Result | Output SHA256 |
|---|---:|---|---|
| Compile the frozen source against its published dependencies | 2.97309 | exit 0, empty diagnostics | object `6584ab3885b188ada42df88a6d5cb4e85836110fcd8b05c5bfe27ce23066832a` |
| Import that object and run the exact signature and axiom queries | 1.93503 | exit 0, one theorem, three standard axioms | raw log `e903e80f803ecd76b05331cfd07b82bf9b3df2860a952790e3673e11e403e7b1` |

The kernel printed the full biconditional with algebraic `H`, arbitrary
`m`, order `WithTop ℕ∞`, and arbitrary `O`. Its axiom list is `propext`,
`Classical.choice` and `Quot.sound`. The query input has SHA256
`d7458565d376b1a17c193e425ed0fec8f84a46a8f6bae40bc8434854001af6a5`.
[Exact queries](Logs/FiniteReadingsQueries.lean) · [Kernel output](Logs/author-05/Query.log) ·
[Final receipt](Logs/author-05/receipt.json)

| Author attempt | Source / query exit | Observed result | Source snapshot | Raw source output | Receipt |
|---|---|---|---|---|---|
| 01 | 1 / unrun | `Pi.single` needed the explicit function codomain on the local axis. | [Input](Logs/author-01/Source-input.lean.txt) | [Log](Logs/author-01/Source.log) | [Receipt](Logs/author-01/receipt.json) |
| 02 | 1 / unrun | The continuous-linear evaluation operation needed its calculus import and explicit namespace. The local pullback needed its `QuadraticForm` type for matrix projection. | [Input](Logs/author-02/Source-input.lean.txt) | [Log](Logs/author-02/Source.log) | [Receipt](Logs/author-02/receipt.json) |
| 03 | 1 / unrun | The scalar in pointwise multiplication was underdetermined. The final proof specifies the real half with `ContDiffOn.const_smul`. | [Input](Logs/author-03/Source-input.lean.txt) | [Log](Logs/author-03/Source.log) | [Receipt](Logs/author-03/receipt.json) |
| 04 | 0 / 0 | Source and query passed against an earlier private `FiniteJet` object. Input hashing identified that dependency during intake. | [Input](Logs/author-04/Source-input.lean.txt) | [Source](Logs/author-04/Source.log) · [Query](Logs/author-04/Query.log) | [Receipt](Logs/author-04/receipt.json) |
| 05 | 0 / 0 | The same source and queries passed against the published `FiniteJet` producer's dependency closure. | [Input](Logs/author-05/Source-input.lean.txt) | [Source](Logs/author-05/Source.log) · [Query](Logs/author-05/Query.log) | [Receipt](Logs/author-05/receipt.json) |

The three failed source runs took 2.07130, 2.34176 and 2.61629 seconds,
respectively. Attempt 04 took 3.11937 seconds for the source and 3.35961
seconds for its query. Receipt 05 has SHA256
`1920a900c757fa417dbf7b9d1385e42a2eb7959335bd38d510be59c00cb15791`.
Its dependency intake has SHA256
`431f814cbb7f7e09bd3646620fb07bb69edd8d6a65e7e5222e05aa6f4ddb5096`.
The independent reviewer also rebuilt the source and ran the exact query
against the canonical Lake dependency objects. [Independent receipt](Logs/independent/receipt.json)

## Canonical aggregate

The actual canonical explicit build completed 2436 jobs in 8.110564148
seconds with exit 0. The default root build completed 2608 jobs in
1.563336964 seconds with exit 0; it still defines the requested proposition
and does not prove Theorem 1. A fresh strict native query then exited 0 in
2.627354026 seconds. All 11 project/control source inputs were unchanged.
The canonical receipt `../Logs/lake-gram-coefficients-01/receipt.json` has
SHA256 `bf84462d8e38e1f67680e11fa85988036a301d02a4441f4b78273d826934bad5`.
The explicit raw output has SHA256
`f77b89102cd780132523b27ecc833bdb20e5bec6fecf618fc0d40519c418ff89`.
The fresh exact query has SHA256
`a6a7ebe0981069ba6879783636bf1bc68162943c93683d50d37dbed396aa2f18`,
identical to the independent query, with exactly the three standard axioms.

The independent two-command verification took 4.503 seconds, both exit 0,
using four project sources and three prerequisite objects. Its receipt
SHA256 is `e6799661fbfa3680f2964acdb5d4e81de0a86a90ee3d4821c3fb0b12a6e677b6`.
It used the correct published FiniteJet dependency from the outset.
The canonical Lake build also uses the current published source closure.
Author attempt 04 remains historical evidence and is not a gate for this
release; formal author 05, the independent source build and the canonical
checks all succeed against the proper producer closure. Every attempt
01–05 retains its exact source snapshot, including the `.lean.txt` files;
these historical inputs are not counted as production declarations.

These are successful cached Lake builds and fresh strict queries, not a
clean rebuild of all dependencies. The native tangent-cometric producer
and radial measure successors are separate scopes and are excluded.

## Verified joint-import repair

The actual AH25 failure found a duplicate anonymous top-level local instance
when AH21 and QuadraticUnitSphere were imported together. Both earlier
individual entries had passed, but their logs do not cover this joint entry.
The retained original failing source has SHA256
`a1ab2aa663ed775af786567d42462652783f81cfaa2094d33d50cd3d5fb7e5ed`
and its raw error has SHA256
`86d58db4206a830988e4dbc2313635e3896b2d815b50e9a1361f4a33d8b95712`.
The files are copied exactly in `Logs/compatibility-original/`.

The repaired AH21 source has SHA256
`5f2c0c1e0b2978cd7447adc49f4c73578e72c467019cafac7ae6371f06d3eeb8`
and Git blob `0485b268a6d46205f3b0310fdb84311d46b9060a`. Its entire public
theorem header is unchanged. It replaces only the anonymous top-level
instance by the same instance in a proof-local `let`. Author attempt 06
used `letI` and exited 1 under the strict style check; its source, raw and
receipt are retained. Attempt 07 compiled the final source in 2.91915
seconds and checked the original FiniteReadings-then-QuadraticUnitSphere
import order in 1.98870 seconds, both exit 0. Receipt 07 has SHA256
`6be9ff50414776b774076978ed885b95da70999b7f5559ee73ac6f6e6810cecd`.

Independent verification rebuilt AH21, the unchanged native-cometric source
and the actual AH25 combined consumer from a fresh directory, then queried
all three exact declarations in that combined environment. All four commands
exited 0, about 20.24 seconds together, using 106 sources and 103 prerequisite
objects. The receipt has SHA256
`2bb4e6d872cb66894b2c7c5d4fc9b1566dd34e3ee08e66e28f128e15fe559c73`,
and the raw three-query output has SHA256
`68c24a0e9b3c6dcbe1cbf4cbe625e688a70f48f031a1bb4b36450ad305504efd`.
All three closures contain only the standard Lean axioms. The independent
source-header comparison covers the deeply nested AH25 conclusions that
the default pretty-printer abbreviates. AH23 and AH25 are workspace
integration evidence here; neither is added to this repair's production
exports or claimed as a newly published declaration. The combined query
source is retained as a `.lean.txt` evidence snapshot.

The canonical Checks now permanently imports the published QuadraticUnitSphere
after AH21. The new explicit build completed 2482 jobs in 11.994229791
seconds, the default build 2608 jobs in 2.079871506 seconds, and the fresh
strict native query in 2.586782137 seconds; all exited 0. All 12 inputs were
unchanged. The new receipt `../Logs/lake-gram-coefficients-02/receipt.json`
has SHA256 `4a1cc5e6919e0dabb81012566529ff27bbb2e73af66eadda4e70a1908233a377`.
The explicit raw log has SHA256
`f2492f98e23e7de7d2325d9606b420bf14271fa3999f867ce2e5e6f6a6003b69`.
The exact native output remains
`a6a7ebe0981069ba6879783636bf1bc68162943c93683d50d37dbed396aa2f18`,
with only `propext`, `Classical.choice` and `Quot.sound`. This repairs
compatibility without changing the theorem statement or adding axioms.
