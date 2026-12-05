# Independent check of the fourth publication snapshot

## Before the build

The materialization is identified by commit `2e634036ced75121993cd076e259f9daaaa3280b` and parent `f4314ecd4a9bc2d461dcf3fb2d6040f71d27ec9a`. The publication receipt records that parent as the expected commit, `force = false`, full content and Git blob readback, and a comparison containing exactly the 91 submitted paths.

The independent pre-build check read all 1,301 materialized files. Each matched both its own SHA-256 and Git's length-prefixed blob SHA-1, and the snapshot contained exactly those paths outside Lake's work directory. The 393 frozen owned files matched the owned manifest byte for byte. The 91 changed files also matched the submitted UTF-8 content, byte counts, Git blobs and SHA-256 values in the publication receipt. The other 908 materialized files matched the recorded baseline Git blobs. The local build directory was observed to be absent before the verification run.

The frozen manifests and source contain 40 public modules and 119 public declarations, comprising 114 theorems and five definitions. The snapshot excludes `OrdinaryHostMeasure.lean`, `TopCoefficient.lean`, `BivariateSpecialization.lean` and `ChecksBridge.lean`. Those four files were later candidates. The fourth-release receipt has SHA-256 `4b6d27cfe46a0f86ed36181b9d3b0f747a0c7ec261d995099d02d387f307036b`, the boundary manifest `258fb3d90ee046c9e02caee578b3a33e6b86731daec678427b8247da8999c6be`, and the materialization manifest `f4a21653e54e7827bc4e65c955c21fd29c360e19e0cb2e30a507fe0efa6225cc`.

At this pre-build checkpoint the post-publication commands had not yet run. The observations here identify the input bytes and release boundary; compiler exits and kernel queries require the subsequent receipts.

## After the build

The verifier recorded five successful commands from `2026-12-05T19:23:44.398340+00:00` to `2026-12-05T19:25:52.466288+00:00`. A second independent checksum pass matched all 1,301 source SHA-256 values and length-prefixed Git blobs after the run. Each of the ten actual dependency checkout `HEAD` values matched its manifest revision. The local build began empty; the pinned dependency checkouts and their caches were shared.

| Operation | Exit | Recomputed log SHA-256 |
|---|---:|---|
| Lean version | 0 | `eb22144228dd41cd51a0c84af4f976cd0cef473102dcf99b60be756b11f2b95a` |
| Explicit aggregate and repository root Lake targets | 0 | `cf6bf9f597f1d7bbe85bbe9d545b580102d1f4d8785fff65923d6c5fcfe78ea1` |
| Default Lake target | 0 | `150602ae73b55fd9b25eb260c3550c8c1cb9500e5d4d6452bd6ac34638ac6a9d` |
| Strict public entry | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| Strict 119-declaration aggregate | 0 | `13f7264a56cfb6d880f3dcaf6f9e37a3faae2a751513e0bc70201498154bfd22` |

Independent parsing of the raw aggregate log found all 119 distinct names in the immutable snapshot manifests, each with exactly `Classical.choice`, `Quot.sound` and `propext`. The result matches `axioms.json` entry for entry and the raw aggregate output matches its prepublication run byte for byte. The summary SHA-256 is `afb40bc150e1f4d561cebc3c636c3e4d889a6d780890e7101ff2c420d59c3d23` and the axioms file SHA-256 is `ec80bb37adeb5f7b2b126d720835593786984cd5e06abaedbae680419586b1b2`. The repository entry continues to expose the target proposition; its global proof remains open.
