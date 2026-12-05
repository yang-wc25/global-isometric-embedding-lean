# Finite Gram readings

One production source exports one theorem,
`CriticalEmbedding.NewBatch01.contDiffOn_quadraticCoefficientFunctional_comp_iff_basis_readings`.
The final author build used Lean 4.35.0, `-j1 -DwarningAsError=true` and the
published producer's objects for `FiniteJet` and its two B07 dependencies.
The frozen source has SHA256
`7a20afdb885c99bfc0e6bd51f43caf68d8eee141b1b0b30bcbf68aa6aa7c0fd6`
and Git blob `705a1adc379cca31a177342b267ef8c7b6add60c`.
[Production source](FiniteReadings.lean) · [Dependency intake](Logs/dependency-intake.json)

| Final author gate | Seconds | Result | Output SHA256 |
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
