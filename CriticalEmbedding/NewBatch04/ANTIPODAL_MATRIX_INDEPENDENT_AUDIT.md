# Independent audit of antipodal pullback and matrix Toeplitz defects

Four production sources export 12 distinct declarations. I matched the public source names to each individual target list, the combined list and the fresh native outputs. All 12 are distinct from the 321 declarations in the fixed seventh-commit audit. The four sources and their per-module evidence were independently checked in `A10_AB_INDEPENDENT_AUDIT.md` and `M7_INDEPENDENT_AUDIT.md`.

| Module | Public names | Source SHA-256 |
|---|---:|---|
| `SphereAntipodalPullback` | 4 | `97098f34a2b76ea2084b4529da430f6980e615ae674ca144fd138502df0a5729` |
| `SphereHardyAntipodal` | 3 | `10ee907996c7f089e21d8d0cdd4a79c61c2ef7e11112d37d07b0ee49a52f41f0` |
| `SphereMatrixToeplitz` | 3 | `34bc08be70eb08db456f0a54b9561c52a13585e101cdceda3096c12ba728521b` |
| `SphereTensorToeplitz` | 2 | `5aa38a1066a958bdc6f3cd809684b89d8dd8fea99ffa934e233908fd2538f30d` |

The antipodal map preserves the positive-dimensional normalized sphere probability. The induced L² pullback restricts to the actual closed Hardy subspace and agrees with the Hardy coefficient degree sign under the existing unitary. The matrix result acts on all continuous complex rectangular symbols. Its ordered product defect is compact both on the finite product and on the corresponding actual Hilbert tensor. Empty finite index types are allowed. The two sets of results share the published sphere Hardy model. Their joint validation covers neither the later compressed antipodal covariance nor construction of a Fredholm index.

| Joint check | Exit | Tracked files | Actual result | Raw SHA-256 |
|---|---:|---:|---|---|
| `antipodal-matrix-build01` | 0 | 41 | 3176 jobs in 13.032 s | `8e710ee1a4a114fc227ffdb4542af7c50eb0d87dff305be29b0c86ebe055a5a7` |
| `antipodal-matrix-axioms01` | 0 | 42 | 12 fresh outputs in 2.921 s | `b78f5e276050fd1504fb7f59662a9e092fc661b4eeb2f93a170ecd780eec0672` |

I recomputed all tracked source hashes and both raw log hashes. Each tracked input remained unchanged. The joint Lake build reported eight module-format warnings. Its plain-import entry includes the two legacy-format matrix modules. The separate warnings-as-errors native query reported each of the 12 names in the specified order with exactly `propext`, `Classical.choice` and `Quot.sound`. These joint results validate a working copy. With the preceding 321 published targets, publication would bring the cumulative count to 333.
