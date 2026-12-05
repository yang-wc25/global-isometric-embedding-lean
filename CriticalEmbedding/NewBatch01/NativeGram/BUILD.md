# Native tangent cometric

One production file exports
`CriticalEmbedding.NewBatch01.tangentChart_cometric_posDef_and_contDiffOn_coefficients`.
The author compiled the frozen source under Lean 4.35.0 with
`-j1 -DwarningAsError=true` and imported its object in a fresh process
for `#check @…` and `#print axioms …`. The kernel printed the prescribed
metric, the smooth material map, chart membership and the fixed linear
test map in the statement. The axiom list contains only `propext`,
`Classical.choice` and `Quot.sound`. [Source](Tangent.lean) ·
[Exact queries](Logs/TangentQueries.lean) · [Kernel output](Logs/author-02/Query.log)

| First successful author gate | Seconds | Observed result |
|---|---:|---|
| Strict compilation of the frozen source | 11.17372 | exit 0, empty diagnostic log |
| Import and check the exact public theorem | 2.41245 | exit 0, one full signature and its axioms |

The production source has SHA256
`48298b973c777d2573e7a93a2310bd19318b87fc3734d42e9babef7d1d79af97`
and Git blob `39274e859c1edf45e00ec107ca2e670d8d8e547d`. The sole output
object has SHA256
`d4c43eec45eb600d66de1e1afbed83f3ff51761578b2ca92dce08d5fab516293`.
The query input has SHA256
`efe1b0b5c99838678e265b2d4800e72657c674e14d4029d3664741a615ab0352`
and its output has SHA256
`14d9ad99236d6779625a2eb91758b06ef0b88bc719cf53a2cfe91042ee96875a`.
[Successful source snapshot](Logs/author-02/Source-input.lean.txt) ·
[Strict raw output](Logs/author-02/Source.log) · [Receipt](Logs/author-02/receipt.json)

The first source run exited 1 after 11.52741 seconds. Projection notation
failed to resolve the diagonal quadratic constructor on an unannotated
curried linear map. The chart smoothness step needed the explicit Hom
trivialization. The proposed transport of a native Riesz equivalence met
two incompatible inferred fiber-norm instances. The final source uses the
full name `LinearMap.BilinMap.toQuadraticMap`, passes the chart explicitly,
and obtains invertibility in the fixed model from the original metric's
positive diagonal and the equality of the dimensions of a space and its
dual. The first source error prevented its query from running.
[First source snapshot](Logs/author-01/Source-input.lean.txt) ·
[First diagnostic log](Logs/author-01/Source.log) · [First receipt](Logs/author-01/receipt.json)

The initial successful author receipt has SHA256
`8a7a867abd9d1839cf57bafb9d748ad3b89602eb83f95d9634e605bf35267683`.
The dependency intake has SHA256
`11e65aa3a42b6d6083a445264260f3d11e336e43022dc7b0ae0f49dde134a98a`.
It covers the three original project modules, their nineteen pinned
GlobalEmbedding dependencies, nineteen directly referenced Mathlib modules
in that intake, and the eight imported objects of AH21 and its B07/B01
dependencies. AH21's author-05 output has SHA256
`6584ab3885b188ada42df88a6d5cb4e85836110fcd8b05c5bfe27ce23066832a`.
[Dependency intake](Logs/dependency-intake.json) ·
[AH21 published-dependency build](../GramCoefficients/Logs/author-05/receipt.json)

## Rebuild after the coefficient-module repair

The first joint import with the reference-family estimate exposed a
duplicate generated instance name in an upstream coefficient module.
AH21 moved the half-scalar instance inside its theorem proof. The native
tangent-cometric source retained SHA256
`48298b973c777d2573e7a93a2310bd19318b87fc3734d42e9babef7d1d79af97`.
Using the repaired AH21 object
`f9970d010cfb75428c00cddc05530b5903445992f25ac368c05f3c063cca989f`,
author pass 03 recompiled the native source in 11.38180 seconds and ran
its exact signature and axiom query in 2.43356 seconds. Both exited
zero. This rebuild emitted the same native object bytes as pass 02. Its
receipt identifies the new input object and the actual separate commands.
[Recompiled source](Logs/author-03/Source-input.lean.txt) ·
[Strict output](Logs/author-03/Source.log) · [Kernel output](Logs/author-03/Query.log) ·
[Post-repair receipt](Logs/author-03/receipt.json)

The post-repair receipt has SHA256
`5b4869b43936e6eb114bc7292bf7f8344e56efcbc39574df28f3d39788a41c58`.
The full reference-family consumer subsequently compiled against this
object and the existing reference-family estimate.
[Joint consumer receipt](../NativeSublevel/Logs/author-02/receipt.json)

## Canonical joint-entry verification

The current `Checks.lean` imports NativeGram.All and then the actual
ReferenceSublevel.Gram consumer. The coefficient repair is therefore
tested together with the reference-family chain in this permanent entry.
The three canonical pass-02 commands really ran and all exited zero:

| Command | Seconds | Result |
|---|---:|---|
| Lake build of NativeGram.All and NativeGram.Checks | 19.344706581 | 3192 jobs |
| Default lake build | 2.170105590 | 2608 jobs |
| Fresh strict Lean on NativeGram.Checks | 6.271579704 | one exact signature and axiom query |

The 83 recorded input files have identical SHA256 and Git blobs before
and after the run. The receipt has SHA256
`4a252922817e39ea344ea32e90c99de04f061a536944933967621cb2d70d8e67`.
The explicit-build log has SHA256
`6c4cfa896c12082308e4ef5f4c8da16b8dcf4d21fa4386b482d5d405d6543e3d`.
The fresh query log has SHA256
`f0a7f912e3257e3412bbac3dde0bf630cb6990701c0c974a796d226f8e2af7a3`
and prints only `propext`, `Classical.choice` and `Quot.sound` for the
one public declaration. [Pass-02 receipt](../Logs/lake-native-gram-02/receipt.json)

Pass 01 also really exited zero, for its earlier isolated entry and old
coefficient input. Its logs and exact All/Checks input snapshots remain
under `../Logs/lake-native-gram-01/`. They are historical evidence;
pass 02 is the release gate for the current joint entry. Independently,
the repaired coefficient source, this unchanged native source and the
actual native-sublevel source were freshly compiled in one environment
before checking all three declarations. That four-command run, the
original combined-import failure and every author attempt are preserved
in the coefficient repair evidence. No signature was weakened.
