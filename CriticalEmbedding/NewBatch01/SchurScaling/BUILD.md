# Author check of the fixed-reference Schur scaling identity

Lean 4.35.0 compiled `Basic.lean` with one thread and warnings as errors,
then imported its one fully qualified declaration in a fresh process.
The frozen source SHA256 is
`7411c3488abe9331205abad25ebd3d3c580d1c39e3f4f7b08031c2b65b9d3848`;
its Git blob is `8fe203712ac1d5de7ab2fe506ba759612b01d016`.

| Native gate | Exit | Evidence under `Logs/production` |
| --- | --- | --- |
| Initial elaboration | 1 | `first-Basic.lean.txt`, `first-Basic.log`, `first-receipt.json` |
| Final elaboration, 3.014 s | 0 | `second-Basic.lean.txt`, empty `second-Basic.log` |
| Signature and axioms, 1.846 s | 0 | `Queries.lean`, `second-Queries.log` (683 bytes) |

The initial proof left the defining equality of the continuous-linear-map
composition at the final vector. The successful proof expands both sides
before cancelling the continuous linear equivalence. The theorem head is
unchanged. The final query shows precisely five typeclass assumptions and
reports `propext`, `Classical.choice` and `Quot.sound`.

| Evidence | SHA256 |
| --- | --- |
| First receipt | `eac00d665942121b9e0b414aeeba7357c0a428c58d1a90523249be53e934741b` |
| Final receipt | `0ca04906efb51586cf82839fb1e1a10b7a22850378cadb12c0e0379139e69a5e` |
| Direct input inventory | `6976b5a9532ee18241008a433c1688e3265de327dbc6c0abe8c9024eaaae1f7f` |
| Final raw query | `484818f6f1313a7c8628e26ca102ccd9c01310b30b149394420cb5b7992bb546` |
| Author object | `dc49c51c674d79e905217f07431e0dfc68c1bf416d17f10b2dd4bd9903d6f5b5` |

The direct import is the pinned `Upgrade.RankQSchur`. The inventory
records its source, upstream compiled object, upstream build trace and the
matching Lake manifest. The author's fresh prefix contains only this
candidate's output. All imported dependencies resolve in the pinned
package paths.

## Canonical Lake checks

The receipt at `../Logs/lake-schur-scaling-01/receipt.json` has SHA256
`79555f81e70179101724d4be316ec9caddb9ea7edae2ce58b5fa467d050c72d3`.
Its eight input files have identical hashes before and after the checks.
The three raw logs in that directory match the SHA256 values below.

| Gate | Exit | Result | Raw log | SHA256 |
| --- | --- | --- | --- | --- |
| Lake build of `SchurScaling.All` and `SchurScaling.Checks` | 0 | 2498 jobs | `schur-scaling.log` | `0a81bd6e17f30a9d64780a09a918c0fbe9519423bffbbbbba527d4e2f793a8aa` |
| Default Lake build | 0 | 2608 jobs | `default.log` | `81a9a5831aa1c222c48c7b4e52f4a02899d78813316d8ca7fef1da516bd1fd53` |
| Fresh `lake env lean -j1 -DwarningAsError=true` on `SchurScaling/Checks.lean` | 0 | One declaration, with `propext`, `Classical.choice` and `Quot.sound` | `canonical-axioms.log` | `6542a6d2551b064c34fe876803d212c523fc79e9a97e9cf879d115b9a86a44b2` |
