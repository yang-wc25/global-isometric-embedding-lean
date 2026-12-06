# Independent publication readback of the carrier envelope handoff

Fixed commit `d01c3f7a7a25701f3a7c4bf3c88d04cb76c82484` on `yang-wc25/global-isometric-embedding-lean`. I fetched each of the seven complete files at this commit independently, decoded the GitHub content responses, compared the UTF-8 bytes to the prepared payload and local files, and recomputed all seven Git blob IDs and SHA-256 digests. All seven matched, with 37,622 bytes in total. The first six additionally matched their original team notes or previously completed publication receipts byte for byte. The seventh file lists precisely those six items.

| Path under `CriticalEmbedding/ThirdBatch10/` | Bytes | Git blob SHA-1 | SHA-256 |
| --- | ---: | --- | --- |
| `reviews/schwartz-center-separation.md` | 3260 | `2e4d93d42981b07dfe94245ede8900e1e4ddab53` | `599a89eab3d5b9e8046ff040539a3c73246f6122ea43b3e9c13c6b4b61501622` |
| `reviews/physical-quadratic-schwartz.md` | 3426 | `df28c81db3ca5eca3c9d9db523e625512ed35d1b` | `ee14a99644f1eb0060e4186ea034ba8bc3b3ed4e0e3317c41ec0216e23be7839` |
| `reviews/complex-gaussian-seminorm.md` | 3827 | `dc370ba2913c884c8eac5d4f36b78788d15362b0` | `a924ef1e569740916dc733bbb920ab68ce25689695306075e82d01536d858e5e` |
| `reviews/complex-gaussian-seminorm-independent.md` | 4692 | `c44ec03faaad5402e7644b093974d66d264492b1` | `58caff3b1d8c68e197c643ca90bb70aefbb7f2facc66793f43754c3524fbb19a` |
| `verification/carrier-failure-publication.json` | 14144 | `082a2abef0b1f61c96243d0844cbb2ef2cb3892d` | `167d2d8aa7366b922c379409be70c4ea7f16d25e3aab7f39e62f9a090fd395b9` |
| `verification/carrier-failure-publication-independent.md` | 6303 | `6490b6482e7a1d50143e8ec3dc5bad2dfe6097d9` | `20d99400aa8194575cb0f263f0b1066b435529a5c9d9765f1af497f5d9ccc0a8` |
| `CARRIER_ENVELOPE_REUSE_MANIFEST.json` | 1970 | `fbc6b665cbaef8b740ff0078b71f512ba012d8d4` | `28be41c437e07d5999ed929f69f0e56982235191148f575d6e47fcbed8898a35` |


## Ancestry and path scope

An independent GitHub parent lookup resolved `d01c3f7a^1` to `2bad8056373601284a02c23dfff6881fef236b36`. Looking up `d01c3f7a^2` returned HTTP 422 with no such commit. The full parent-to-child comparison used the same merge base, reported one commit ahead and zero behind, and returned exactly the seven paths above, all added. The publisher's update receipt records `main`, that expected parent, `force=false` and a successful ref update. These command parameters come from the update receipt.

I independently serialized the supplied raw Git tree entries, sorting names using Git directory order, and recomputed the before/after root, CriticalEmbedding and complete ThirdBatch10 subtree objects. All **14** tree hashes matched. The parent root was `b36db9984f4b15d76101e7652832a538b7df4de9` and the child root was `0dd1e0bdcc73a237c34f5470adba4a016a5230dc`. All six listings were untruncated. The root kept all 12 siblings of CriticalEmbedding, and CriticalEmbedding kept all 29 siblings of ThirdBatch10. All 105 previous ThirdBatch10 file entries kept their paths, modes and blob hashes. The child has 112 files. The seven additions are regular files with mode `100644`.

## Scope of the records

Four documents hand center separation, the signed quadratic envelope and quantitative Gaussian derivative estimates to the existing physical-response owner in original team #8. Two records document the earlier publication of the first failed native run at `e6d37a1cb76196aac7d446af6a9934164f8f861e`. The remaining record is the inventory for this seven-file publication. New claims, canonical Lean declarations and native acceptances in this change each total zero. Theorem 1 remains open.
