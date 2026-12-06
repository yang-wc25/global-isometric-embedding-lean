# Independent J6e phase-one publication readback

I independently fetched all 16 complete files at `06f0899858c6ca963db590e536507b299bcbda48`. Strict UTF-8 decoding succeeded for every response. Their raw bytes matched both the frozen payload and the corresponding local file byte for byte. I recomputed every Git blob and SHA-256 from these responses. The two batches contained 48,889 and 47,307 bytes, for **96,196 bytes** total.

| File under `CriticalEmbedding/ThirdBatch10/` | Bytes | Git blob SHA-1 | SHA-256 |
| --- | ---: | --- | --- |
| `BLUEPRINT.md` | 10397 | `d4b1d702b87adea299166fd3b00496eb30b67cc4` | `9bf7f1637dcbb8c677b6f0841c77de5721a1127a3a7f94e485bab06bd6de2a37` |
| `CARRIER_QUADRATIC_PHASE1.md` | 9306 | `3d3aab64564769fac7b530335cf4d047204cfa67` | `5873116060ba7504e6029e3eba6cf61d3e26c976176dcbbd3e95ecd8277a8342` |
| `CARRIER_QUADRATIC_PHASE1_MANIFEST.json` | 4049 | `4bfa7507ae2b42f5c580acb4c6630349cbd72d8c` | `6b8b0e039a7ba31a3c471744bc28771f912a22e8de4334687ddfabc97d38fbc9` |
| `README.md` | 16558 | `d7a9748445d97532775df2e1def0358a24dc8852` | `3659e1de98ff1e9c977d1aa73927e4f41f0ee09f5e33c41c735903a7b3a28ab9` |
| `interfaces/N02Quadratic.lean.txt` | 869 | `a35acf5a767af08c5900619c6080b4f78dc4b9e4` | `0cdce93ab92c4817c7f36c346d9f8b3a22c68d447061e2ac79aacbb4d0e0d4b5` |
| `reviews/carrier-envelope-width-interface.md` | 2583 | `df4d1f40c295f6677c38faf0352b46fdce6b65af` | `cfe87bc479379407c68268b97fbd9a993e79430161d689b53dc26493f7d0a2ff` |
| `reviews/quadratic-carrier-independent.md` | 2198 | `26a2b928bf7089bc39d734120adbf5aed7a5ee1e` | `1d3b845c0ed873eaa289b85cea7e098a50946b52103ff4cc5fd220d2bdf48352` |
| `reviews/quadratic-carrier-module-compatibility.md` | 2929 | `92fcb0051a61d5ba19dae009294ae4ddbb11e140` | `4bb833cd78bc389afb58b6ff9ac35b7a8466c289c56235ada4772aedfc476725` |
| `reviews/quadratic-carrier-plan.md` | 2865 | `d53697ed48c383cae38a583733c651dc1b86fe6f` | `3801ffb52c3ba24063034fc6c45ce488c6ae29232b9ae34d068a6359599ad3ec` |
| `reviews/quadratic-carrier-reuse.md` | 1664 | `a953546dbfac2a90cae76804ecafc889a46c0963` | `7227a4e42533d5b137e0d94892f919d3e90d58e40bcb536f38dcd6c8e24988ab` |
| `subgraph.json` | 12546 | `d11026c065312997e7d86543927b42e09e66913a` | `2805c4d95927356da445a734b2c615c02cd18eac3c987d89231ea2015d824168` |
| `verification/CARRIER_QUADRATIC_PHASE1_PREFLIGHT.json` | 11194 | `dff23fe6aab4701d040391a151bd1537c1dbd131` | `d0854b01a6afee1fec371ebb7bb6b8015e28eb44d8401c9ef3670b86ba8b47a5` |
| `verification/carrier-envelope-publication-independent.md` | 3650 | `419d4ab72ab2113e19e07135d38e314fe9bfa182` | `06953110c6bf52b5d851b32a5f19f68a062fa3d907c7492d17479190341bd1f1` |
| `verification/carrier-envelope-publication.json` | 6154 | `27e202c2e29d4f34a2ea4c5a37e22261406eed38` | `cc335602b573793d7058719f08c8dfa772a89635f3ab0fc9857187ce1a032737` |
| `verification/n02-archive-timeout-review.md` | 1042 | `940f5c1e2e6de9d5bdfa9a0f977bc542ebaa65e8` | `8b57b9184c2bc4e34e6f23d8d30066e076463a5bb83ab6614a9a8ea82e70ab83` |
| `verification/n02-author-02-archive.py.txt` | 8192 | `5dcdd024632a77bd07026f5d4b85b6894e291b9e` | `44e0997a44402b079656beee9da7433a8409012ac00d83eccdef359b5c276172` |


## Scope at the immutable commit

The independent GitHub comparison returned the parent and merge base `1fa89f9435aa79a0248ed6c41c71debd0d42faff`, one commit ahead, zero behind, and exactly 13 added plus three modified files. Resolving `06f0899858c6ca963db590e536507b299bcbda48^1` returned that parent; `^2` returned HTTP 422 for no such commit. A separate content GET for `IntegerCarrierQuadraticCheck.lean` at the child returned HTTP 404.

I additionally fetched the three original full files at this parent. README and BLUEPRINT start with the original 15,882 and 9,692 bytes respectively. In subgraph.json, removing the one final J6e object from the consumer array reproduced all 10,638 parent bytes. The object contains Q1–Q4. The complete Lean fence in the fetched phase document exactly matches the fetched 869-byte interface. The fetched manifest lists the other 15 original file identities.

I separately serialized the before/after raw tree entries from the publisher's Merkle record, recalculating 14 Git tree objects. All matched, including the child root `b219d0d6fd8780e00e451e5d60d47589e0ce54d7`. All six source listings were untruncated. The 12 root siblings and 29 CriticalEmbedding siblings outside the affected chain are byte-identical entries. The own subtree grew from 112 to 125 files; 109 of the earlier files kept their paths, modes and hashes. The published 16 are regular files, exactly the three modified and 13 added ones.

The preparation observation was at `82b5f30ce68011f1187ffa254ddda03d51bb34d2`; the publication used the later parent above. The publisher reports an expected-parent, non-forced successful update. The remote comparison and first/second-parent lookups independently validate the resulting ancestry. This packet publishes an anonymous interface and its checks before implementation. It adds no Lean proof or successful native gate. The distinct Schwartz request remains a separate owner-release matter.
