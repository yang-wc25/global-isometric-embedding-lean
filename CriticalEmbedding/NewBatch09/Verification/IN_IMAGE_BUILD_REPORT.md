# Actual image reconstruction and the same normal strain

Scope IL1–5. Compiler base: `eba67350ecbc69fc6fc3c4e7a6b63715015ffce9`.
Successful receipt SHA256: `8a777db34687909c4b2d1b71169d835f52f7bd1d496243fb12a9208927a244ad`.

## Actual successful processes

| Process | Seconds | Exit | Raw SHA256 |
|---|---:|---:|---|
| lake | 27.31 | 0 | `93cd9239e9cd6696426acecdd76edca47c9acfa76f9a3250148d6fb5e1f285fb` |
| strict-BilinearEntries | 3.82 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| strict-ShapeRowSynthesis | 12.03 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| strict-InImageCoefficients | 3.13 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| strict-InImageNormalStrain | 4.82 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| strict-InImageChecks | 3.67 | 0 | `76720f5987cd5d9b2d7b703341f0053d125b2be0faff95375a9411f5845f0227` |

## Exact final source hashes

| Source | SHA256 |
|---|---|
| BilinearEntries | `059ebc9c2dae508d29caa53434bd58e88d16e2fe2379d3985327bdbd44cdc4b2` |
| ShapeRowSynthesis | `53f23d310fa1f1f522a6b68b9edd71dee104338ec0673c7f0445be1e97f3d9ac` |
| InImageCoefficients | `3c0d4af29b90f2fb40d3f9e2a3c2eefac95a9c6d33cca0e4c95206b5cfdf6026` |
| InImageNormalStrain | `dec3837049e4059165083676fb167f1f4a198cc082892df8e6a9b4a842b77cab` |
| InImageChecks | `2781b4b8f746cef26a60dccdbd5eef2e6f8efbf0c5e28c7c75bf528b2b93f376` |

## Verification and exact meaning

The actual Lake command was
`lake build CriticalEmbedding.NewBatch09.Normal.InImageChecks CriticalEmbedding`
and completed 3773 jobs. Five fresh strict source processes followed, all
zero. Sixteen explicit producer types and twenty actual axiom queries
cover sixteen producers, two zero-dimensional/empty-row regressions and
two reused Gram exports. Every query reports exactly `propext`,
`Classical.choice`, `Quot.sound` in both the original Lake locations and
fresh strict output. All eighteen public declarations are covered; the
scanner finds no proof placeholder or custom axiom.

`Verification/validate_inimage.py` checks exact source bytes, successful
raw hashes/exit codes, source-located queries, public declaration coverage
and both failed attempts. The independent reviewer and the root each
actually ran it with exit zero. The reviewer additionally built a temporary
IL-only evidence checkout with no CB file and reproduced the same default
source-scan bytes. This validates the independent IL evidence scope.

The successful third IL run was the first scope of the archived combined
runner, whose overall process later exited one when its second CB scope
failed. All six IL commands had already succeeded, and that IL receipt was
not rewritten. The driver froze 51 then-existing B09 sources; this is an
input-stability count, not 51 new compiles. Its historical CB1 bytes differ
from the final CB1 by the later coordinate-unfolding repair; the historical
manifest points to the exact archived CB1 evidence. The final CB four-source
scope has its own second, fully successful runtime receipt.

The standalone `verify_in_image.py` is provided for future reproduction.
It is not misreported as the driver that generated the successful third
IL receipt. The exact successful historical driver remains in
`Logs/inimage-third/runner.py`.

The first IL failure was a real strict warning-as-error: deprecated
`ContinuousLinearMap.sum_apply`. The second was a genuine unfinished
definitional-coordinate goal after removing the final `rfl`. The final
source uses root `sum_apply` and a separate `rfl`. The public signatures
and coefficient/strain formula did not change.

The full faithful ordered entries recover the original bilinear tensor.
On the actual image, twice the synthesized tensor equals W; the same
finite normal field consequently has normalized strain -W. Actual image
membership and injectivity remain explicit inputs. Neither uniform inverse
prices, a stress-metric off-image projection, equality across different
normal-column spans nor global Q04 follows from this local result.

## Runtime and evidence scope

Lean 4.35.0, compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
Mathlib remains `56a005855ea17e0b0958f73ec801ae140b0a1679`; globalEmbedding
remains `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. All heavy commands ran
under the one root-controlled `/workspace/shared/critical-lean-build.lock`.
Every strict process used `-j 1 -DwarningAsError=true`, explicit local
outputs and the actual source path. Full argv, timestamps and original
outputs are retained in the scope's receipt. No exit is inferred from an
editor, static plan or a previous dependency build.

The later exact main synchronizations through
`c3d6c9fa51784459d99e52f9c9dc6fd025bea538` changed no existing Lean input,
root entry, Lake configuration or pin. Their immutable Git-blob records
are retained. The sixth publication contains both separately verified IL
and CB scopes; the new SP support scope is excluded. No global theorem
completion is claimed.

## Original failed attempts

### inimage-first

Compiler base: `b74fc0943d1597a7ea45ca996b894b68a3b8a6b0`. The exact failed sources and actual runner
are retained in this tag's snapshot directory.

* `lake`: actual exit 0, 26.38 seconds; raw SHA256 `2b317aa7d188b04c8422cd62d4b8b569e3adacb34fe936d179306af531fc0158`.
* `strict-BilinearEntries`: actual exit 0, 3.22 seconds; raw SHA256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`.
* `strict-ShapeRowSynthesis`: actual exit 1, 11.8 seconds; raw SHA256 `5bd1592f1ee1e0b168189cbfe523714f1f40e7ea9c7a13c2170c17c02c01c288`.

### inimage-second

Compiler base: `5141253d4fad314a0e434eb17ea376110eb2055b`. The exact failed sources and actual runner
are retained in this tag's snapshot directory.

* `lake`: actual exit 1, 17.48 seconds; raw SHA256 `47cdc6973a37159a14b480e6c20c7d3bb8c22596abf8d8a19ba6f379e739d7c5`.
