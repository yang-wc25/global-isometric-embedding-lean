# Author verification of the fixed-material sublevel transfer

The one production source has SHA256
`63d447100501eb149530988ae39af8edd3036144e4e6d7b8dbd67829870a8546`
and Git blob `ea40caa394e24e05ba396b400c287c239cec352f`. Lean 4.35.0,
one thread and warnings as errors were used for the recorded runs.

| Author check | Exit | Evidence under `Logs/production/` |
| --- | --- | --- |
| Initial source | 1 | `first-Gram.lean.txt`, `first-Gram.log`, `first-receipt.json` |
| Final source | 0 | `second-Gram.lean.txt`, empty `second-Gram.log`, `second-receipt.json` |
| Exact type and kernel axioms | 0 | `Queries.lean`, `second-AuditRadialBound.log` |

The initial proof introduced names before accounting for the local definitions
in the public conclusion. The final proof names those definitions explicitly
and expands the radius squared in the homogeneous quadratic reading. Both
full production snapshots and the native logs are archived.

The final receipt has SHA256
`da5b2b44063e587e33fdb95c3ef905b2e9125c9e2973eca3cee071ba2f2c6a5d`.
The 2012-byte query log has SHA256
`e6af03a6f17dd3ffe264ea68cc43e5dc4dd51a6ad396c1501c90220e5532166b`
and prints only `propext`, `Classical.choice` and `Quot.sound`. The
author object SHA256 is
`5e3a1b364ff0f934633220201022fd633c5b6bee81373acf75cef2470ee8c8c7`.

The input inventory records the four actual imported project sources and
objects, including the AH22 author object with hash prefix `000a94ad`.
The recorded source and native queries can be checked from the project
root using an import prefix containing the relevant compiled objects.

```sh
lean -j1 -DwarningAsError=true CriticalEmbedding/NewBatch01/RadialSublevel/Gram.lean
lean -j1 -DwarningAsError=true CriticalEmbedding/NewBatch01/RadialSublevel/Logs/production/Queries.lean
```

## Actual-host consumer and combined canonical entry

The second production source MixedStress.lean directly consumes AH14b
and this fixed-material transfer. Its separate author evidence is in
[MixedStressBUILD.md](MixedStressBUILD.md). It keeps the same elected
chart, derivative menu and original quadratics, with the three cutoffs
epsilon, mAng*epsilon and mRad*(mAng*epsilon).

Both sources and their two exact public names were subsequently checked
in the same canonical All/Checks entry. The explicit build completed
2968 jobs in18.118309847 seconds; the unchanged default root completed
2608 jobs in2.043919855 seconds; the fresh strict two-name query completed
in3.293805077 seconds. All commands exited zero. The86 source/control
inputs have identical SHA256 and Git blob hashes before and after.
[Canonical receipt](../Logs/lake-radial-sublevel-01/receipt.json)

The receipt SHA256 is
`e394f5e3a7783d96b68936233cf370f8996898dc2fe600cacccb69effd2e58a1`.
The explicit raw log SHA256 is
`9297805e2954a04efbf682babbe32b706ceb4433ef4b4bd3578c93d55831b8f2`.
The fresh query raw SHA256 is
`7f090114e8406b48e5c6c16d33b13fba9f24521633d6da645e964c1835c7748b`.
The permanent query uses pp.deepTerms and prints the complete deep types;
each name occurs once with only the three standard axioms. The original
AH24 source and its failed first attempt were preserved unchanged.
