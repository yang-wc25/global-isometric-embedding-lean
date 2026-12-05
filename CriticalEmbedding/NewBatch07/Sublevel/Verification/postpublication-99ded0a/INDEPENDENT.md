# Independent check of publication 99ded0a

The five recorded commands all exited zero on the separately materialized snapshot for `99ded0ab9d605ecec736ac23e5939aa28d580608`, built from parent `76851e705cadfebd76bd49e13e9984aedb412afc` with `force = false`. An independent check witnessed the empty local build directory before the run. The snapshot used the pinned shared dependency checkouts and their caches. A fresh read of their Git `HEAD` values matched all ten manifest revisions.

Both before and after the run, independent verification recomputed the length-prefixed Git blob SHA-1 and SHA-256 for all 1,175 files. The snapshot contained exactly the expected paths outside Lake's work directory, totaling 10,442,253 bytes. All 305 owned files matched the frozen owned content byte for byte, including all 125 submitted files. The SHA-256 and Git blob identities of those 125 also matched the publication receipt. The other 870 were baseline files with the expected Git blob. All seven future uniform-inverse and Hausdorff production/check files were absent.

| Operation | Exit | Recomputed log SHA-256 |
|---|---:|---|
| Lean version | 0 | `eb22144228dd41cd51a0c84af4f976cd0cef473102dcf99b60be756b11f2b95a` |
| Explicit aggregate and repository root Lake targets | 0 | `0dcd6cd7c8a70edadbe5c8606766c535c83d7bc7db5fde680287920f62ee1ec9` |
| Default Lake target | 0 | `150602ae73b55fd9b25eb260c3550c8c1cb9500e5d4d6452bd6ac34638ac6a9d` |
| Strict public entry | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| Strict 111-declaration aggregate | 0 | `484c61260499ba0d7629127e4dbcf19654e2452f327cfce2020f4567886271b2` |

Independently parsing the strict aggregate reproduced `axioms.json` and the 111 manifest names. Each root reported exactly `Classical.choice`, `Quot.sound` and `propext`. The raw aggregate output matched its prepublication run byte for byte. The verified public entry exposes the target proposition. The paper's global theorem remains open.

The run recorded `2026-12-05T18:53:17.224280+00:00` through `2026-12-05T18:54:59.178046+00:00`. The recomputed SHA-256 values are `302cd4f74387daecdaf8337646afef42636801a784991510b565cfb27694331d` for `summary.json`, `d77b94a11c12f5fc61aadcd09ff15abee0b6cd08004c3de66f628cbbfd6dfaa7` for `materialization.json`, and `4e4cd51b82820bcf0134ff449aa433284e736a91d0206ff9edaac873fd5b5736` for `axioms.json`.
