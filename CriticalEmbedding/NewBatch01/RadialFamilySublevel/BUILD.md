# Compact-material radial sublevel compilation

The one production source exports `CriticalEmbedding.NewBatch01.mixedStress_gram_family_radial_model_and_image_sublevel_bound`. The theorem header agrees byte for byte with the registered DAG. The final source adds the canonical Mathlib Borel-space import for continuous linear maps. [Source](Gram.lean) · [Pre-code declaration](DAG.md)

| Author gate | Elapsed seconds | Observed result |
| --- | ---: | --- |
| First production source | 5.86373 | Exit 1. Lean could not infer the strong-dual measurable space or the actual joint projection in one chain rule. The query was skipped. |
| Second production source | 4.47097 | Exit 0 with empty diagnostics. |
| Fresh import and the two declaration queries | 2.07575 | Exit 0. The theorem depends on `propext`, `Classical.choice`, and `Quot.sound`. |

The second source imports `Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap` and explicitly identifies the input map `(p,(r,z)) ↦ (p,z)` to `ContDiffAt.comp`. Its public quantified hypotheses are unchanged. Each attempt ran with Lean 4.35.0, `-j1 -DwarningAsError=true`, and a single shared build lock. The receipts contain each command, working directory, start and finish, exit status, and raw-output digest. [First source](Logs/author-01/Source-input.lean.txt) · [First diagnostics](Logs/author-01/Source.log) · [First receipt](Logs/author-01/receipt.json) · [Successful source](Logs/author-02/Source-input.lean.txt) · [Successful receipt](Logs/author-02/receipt.json) · [Query source](Logs/GramQueries.lean) · [Kernel output](Logs/author-02/Query.log)

| Artifact | SHA256 |
| --- | --- |
| Registered DAG | `f2454d4aa78fc9fa6795cb45748bba1df46b7ed9fcc80fb8def7e5953e60817c` |
| First source | `de12fb105f553acea68cc0b59c6b1ec3cb76616d659d7c8bb99da437e1f568a6` |
| First raw output | `acad67d54d42d08c17509e85e3aa4657863e6445d54f13e42f337f3c48968ffa` |
| First author receipt | `9ea1b46eac88c992ed70c77a6e574e4334367a254568a98821e77ad48b302ca1` |
| Final source | `f984a7ac60d47ac058fedcf109c9a348c983332dc3fe8afb51698cb52eb7e6a7` |
| Final `.olean` | `5328025b34a344151318052e02c8c756735bf429e71bb79b13d5fed2b62dc2ac` |
| Final author receipt | `4523e3336aa1bdecbc100633d4031c618dc2026eaff8634d07d2d96d732469d8` |
| Query input | `fcc65a406aaa72fe3ac4f314076644fb031f08e2943e540dfde64c9c55318837` |
| Query raw output | `213ef923e23d0d8a5edabe9443bc89928583f9304ce2c669cc76f2db6c265096` |

The final Git blob is `3b1bfbab0464f2f1570d45e06e1bc29e91095019`. The final dependency intake has SHA256 `bc55f1380e8c41bdd04e5638e6121ea57ee40d9248a0f1f0761cde364ffed7ad`. It records 87 project or external project sources, 79 direct Mathlib roots and 175 selected project objects or accompanying files. The predecessor intake with 78 direct Mathlib roots remains alongside the initial failure. The author object is one `.olean`. [Final input inventory](Logs/dependency-intake.json) · [First input inventory](Logs/author-01/dependency-intake.json)
# Canonical verification of the material-uniform radial estimate

The canonical All/Checks, unchanged default root and fresh strict query
really ran and all exited zero. The explicit build completed2955 jobs in
17.810648043 seconds; the default completed2608 jobs in1.863423260 seconds;
the fresh one-name query completed in2.752617277 seconds. All73 recorded
source/control inputs have identical SHA256 and Git blobs before and
after. [Canonical receipt](../Logs/lake-radial-family-sublevel-01/receipt.json)

The receipt SHA256 is
`c6cf1e185cae7d2eb56c48152441a8a4bc30d3f99722798bb1138ba22567292c`.
The explicit-build log SHA256 is
`1e8055daf9661d5d81d767c500917a7a125a94dc61030d5383d8f3eb0d4c9c72`.
The fresh query log SHA256 is
`6eb1d7ae1ea3bae8039085a0da6e30467b35455d97a26b9ce7ee6d55b77c637f`.
Its permanent pp.deepTerms query prints the complete type and only the
three standard axioms for the sole public name. The independent fresh
source/query verification also exited zero; its receipt SHA256 is
`ccb7d008b2da766b1385d64f32ec59f5e0b8a3bcafc069c19cb62dda9cc558b2`.
The author01 failure remains recorded below under its exact input.

