# Reference-family sublevels in the prescribed tangent cometric

One production source exports one theorem,
`CriticalEmbedding.NewBatch01.exists_reference_family_tangent_cometric_sublevel_guard`.
It imports the native tangent cometric and the existing reference-family
Gram estimate together. Its source has SHA256
`a1ab2aa663ed775af786567d42462652783f81cfaa2094d33d50cd3d5fb7e5ed`
and Git blob `8e1594bb946697214b101f8e84b6efb9147afeea`. Both attempts
used these exact source bytes. [Production source](Reference.lean)

| Author gate | Seconds | Actual result |
|---|---:|---|
| Initial joint source compilation | 1.97873 | exit 1 at import, duplicate generated instance name |
| Joint source compilation after the upstream repair | 4.31056 | exit 0, empty diagnostics |
| Fresh import with exact signature and axiom queries | 2.43144 | exit 0, one public theorem and three standard axioms |

The first import placed the old coefficient-module definition of
`instInvertibleRealOfNat_criticalEmbedding_1` in the environment before
`QuadraticUnitSphere` attempted to introduce the same generated name.
This failure preceded elaboration of the consumer. The original failed
run is preserved, including input, command and output.
[First input](Logs/author-01/Source-input.lean.txt) ·
[Original diagnostic](Logs/author-01/Source.log) · [First receipt](Logs/author-01/receipt.json)

The repaired coefficient module introduces the scalar instance locally
inside its theorem proof. After its minimal joint-import test passed,
the native tangent-cometric source was recompiled and its theorem queried.
This consumer then passed both gates under Lean 4.35.0 with
`-j1 -DwarningAsError=true` in the same import order as the reported
failure. The kernel printed only `propext`, `Classical.choice` and
`Quot.sound`. [Repaired dependency's joint test](../GramCoefficients/Logs/author-07/receipt.json) ·
[Native cometric rebuild](../NativeGram/Logs/author-03/receipt.json) ·
[Consumer query input](Logs/ReferenceQueries.lean) · [Consumer kernel output](Logs/author-02/Query.log)

| Verified artifact | SHA256 |
|---|---|
| Successful native output | `07ecb2f9d2a6dd533fed7d3e151b01dcb5ec18bd0424ce181b98e661be5db69b` |
| Exact native query input | `990e6cea8f1d23f11de5617c586135d3e4393d09d424d5b80b7ac8d3f3866a96` |
| Query output | `781d0a6fac9e2f662ba006c1352fd67b211a18965a5cd54c56ffc6743f9672a7` |
| Post-repair author receipt | `c45fa6de81ed9fa69ad5852380ae84b4e9e75c7b77aee6128a11e8d772b91088` |
| Initial dependency inventory | `d21a5b5682d1802a0c34f4d9b054b6ff5ac85ed83ae5a11b46d5eb2500b3b665` |
| Post-repair dependency inventory | `b8ef1b1d84582f7848fc2f52a34e86263b2f5c6e80b6df6327ca435402380116` |

The final receipt records the rebuilt AH21 and AH23 objects and the
AH19 object together. Its general inventory covers 71 AH19 project
sources, their 22 external imports and the native cometric's external
dependencies. The post-repair inventory preserves the hashes of the
195 prerequisites used to rebuild the three affected modules. Each
changed dependency and the chosen output are explicitly recorded.
[Initial inventory](Logs/dependency-intake.json) ·
[Repair inventory](../GramCoefficients/Logs/compatibility-dependency-intake.json) ·
[Successful input](Logs/author-02/Source-input.lean.txt) ·
[Strict output](Logs/author-02/Source.log) · [Final receipt](Logs/author-02/receipt.json)

## Canonical aggregate and actual joint verification

The canonical All/Checks build, unchanged default root build and fresh
strict query all ran under the shared lock and exited zero. The explicit
build completed 3193 jobs in17.536717766 seconds; the default completed
2608 jobs in5.021623943 seconds. The one-name fresh query completed in
3.494609962 seconds. All84 recorded source/control files retained their
SHA256 and Git blob hashes. [Canonical receipt](../Logs/lake-native-sublevel-01/receipt.json)

The receipt SHA256 is
`b08694af21b4cd0637072b7a4741f09b11f84a4dd4e0100950f717339cabbd0c`.
The explicit build log SHA256 is
`a3f8da6bf27e0667e7db17c1ea6cdc963a4223f11dd4ee9e87f7798123801479`.
The fresh query log SHA256 is
`140c45efe55d66dce6e8bffb5c87ed4ecd20b6d4236149a0c687d8225e3c3b97`.
The actual kernel query reports only the three standard axioms for this
declaration. The default pretty printer abbreviates some deeply nested
terms; the independent review also compared the complete source header
against the pre-code DAG, rather than treating the abbreviated output as
an unabridged type.

The independent repaired-chain run freshly compiled the coefficient
producer, native metric producer and this unchanged native consumer in
one environment, excluding all three old target objects. All four
commands exited zero. Its receipt has SHA256
`2bb4e6d872cb66894b2c7c5d4fc9b1566dd34e3ee08e66e28f128e15fe559c73`.
This is actual mixed-entry evidence; the older isolated successes do not
replace it. [Independent review](Audit.md)
