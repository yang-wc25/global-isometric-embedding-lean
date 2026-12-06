# Review of the public nonzero-incidence interface

**GO for the declared producer and reader.** I extracted both fenced Lean fragments from the 9,258-byte `CubicNonzeroIncidence-PublicPlan.md`, SHA-256 `ddc0dfefd50cd7f4f19628f3606dd763beb8a6f3da9de7a85a4d242635735e59`. Each length and digest below includes its final LF. I compared the actual bytes with transformations of the original 1,089-byte fragment, SHA-256 `c3b8d8d0cd65934df19e4daf34ba424c6f902b14b2aef3d33e19d03268692301`.

| Fragment | Bytes | SHA-256 | Exact change from the original |
|---|---:|---|---|
| Producer | 1,120 | `2b0585eb913aa4baf39905ee7650e5e0cef0283afc66d071ad7c0d8fcbdccbfc` | One token sequence, `example` to `theorem cubicWitness_nonzero_incidence` |
| Reader | 995 | `9d251ee99949726f3a71afc08fd7b49fbf5bec19532fb8eed8efe76827e8bba0` | The original three imports are replaced with the single `import CriticalEmbedding.ThirdBatch06.CubicNonzeroIncidence` |

All three fragments use `namespace CriticalEmbedding.ThirdBatch06`. Their 884-byte suffix starting at `{K S Y` is identical, SHA-256 `23e75ff994e27b94031a9347e26da271c41a9e84f2bd77d23200e7a520af0885`. Thus the earlier review of the field and finiteness assumptions, spectral difference, and pointwise biconditional applies verbatim. `CubicNonzeroIncidence.lean` would expose one public theorem. Its downstream `CubicNonzeroIncidenceChecks.lean` would independently elaborate the same type and consume that theorem by name, with `(ρ := ρ)` available explicitly. Both proposed modules belong to `CriticalEmbedding/ThirdBatch06`.

The previous review still hashes to `ed40153ad50009dd99cb84338241840cb27cb24425d577d17b2cc2dad6d4a41b`. This is a source-level review of two declaration heads. Native invocations, proof bodies added, and remote registrations performed in this review: zero.
