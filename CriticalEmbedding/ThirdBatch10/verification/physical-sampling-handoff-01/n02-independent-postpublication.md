# Fixed-commit independent readback of the accepted N02 sources

I fetched all 15 complete files from GitHub at commit ff8092bc7c110148c670df412abf8a82831fc7c7. The byte-, tree- and nested-evidence checks finished at 21:30:02 UTC on 2026-12-06. I used fresh per-path GETs with the complete commit SHA. The returned Git IDs matched individually. The Base64 responses contained exactly the expected number of bytes; across 26 comparison chunks their decoded content matched every local file without newline or Unicode normalization. I then compared those same bytes to the frozen publication payload and independently recomputed the UTF-8 byte count, Git blob and SHA-256 for every file.

| Path under CriticalEmbedding/ThirdBatch10 | Bytes | Git blob | SHA-256 |
| --- | ---: | --- | --- |
| IntegerCarrierChecks.lean | 3018 | 3e14131f1d886362f9b943f45c2ddad725645539 | 68f2f7485734fd859bb76359658f4e8487d98a72fa3d5942ac237a37cf84b3ab |
| IntegerCarrierJets.lean | 5752 | a37c7b0978e710ce6af9c4ce8e98c7d459ec9cb0 | d779be772f2907128d3c0c4a57ab3958b24b53ed5ab67fc154bc8e14d8648ea8 |
| IntegerCarrierTreeCheck.lean | 3781 | d1aa4195cee7343d1c7bd7fc9788630438223f84 | fee3f335c53adc9598475b72e26cc0d197a8baba0dab85b4becc3e2593ee7a67 |
| README.md | 18842 | aac812a866dc1167b87fa7f296a3110aa45fed4b | 000a2ab409965aadd312c8c21f33b73852ca0cbf092d16138ffdb7e5458689ff |
| reviews/physical-ratio-normalization-independent.md | 4149 | ee18bfcae6b576c5c4806eabe35611876c33eb5d | 81d29a7e89a830061a741d8bccb6b7699e497571fef48b46da87a21a394cc317 |
| reviews/physical-ratio-normalization.md | 4175 | 169990c5bca27e61e64f9838f27a4b7b99052865 | 4eeaa43d94c90df3ab591899ae32bc3dcbf4023da2dfeea785dc27734ef1dc48 |
| subgraph.json | 18356 | 8eccaf82d452926bd848effd7db824b70f47f09c | 423eee1b2597c5848a98971e4ff89f8d4bbf5af787bebe119b164590a654d075 |
| verification/candidate-snapshot-01/MANIFEST.json | 1083 | 1f4fc7954bb96d64e6bbb3fe23f8eb4422a1be57 | 693cc47f10a8651ea7cd270bbd9f0b2299961475dca67a278b8df9ddd431d4b8 |
| verification/candidate-snapshot-01/STATUS.md | 8245 | 8a416d5b744e9c850b41698d990da5229a14fecf | 0a76d1788f48ec648cf7f7b2c314622752a68f386e3eb74f37729202d0486eb9 |
| verification/candidate-snapshot-01/records.json | 75483 | 38aed9b7b6c1abbfd97345c45028d9916c379479 | 545bdffb31e021558bdf51b76aef5af3f56ed3066214ab3c0d9254e04f0adf90 |
| verification/candidate-snapshot-01/sources.json | 62520 | deb3995b9784f745fa4029426a6d917c5ff520e5 | 20302d6e5f77868869b5e25973abc43b4a01655958e2ee1e41077ac73911030f |
| verification/n02-author-02/MANIFEST.json | 4200 | 149f36cf53ed9adddc21ecceb632869899d704f6 | c57ad45f16f227c7087761d174ade33f11683baa709109727c2063de6e7573ad |
| verification/n02-author-02/STATUS.md | 5884 | 3b482a8173992bc6f39ca7d1a0e41b03117ec99e | 288b01631867418ce9b8cb8e7f58e25e39c2ff34dae8db494daa3c302ce2277e |
| verification/n02-author-02/independent-native-review.md | 6367 | 32433b3ce5f955b58558566dae29ce590baadeda | 63f4cc71333002a36a3ef4301828dcca1cf3a84580cf04425f96053298ab708c |
| verification/n02-author-02/original-records.json | 158309 | 5bf49700660337a4352755efd218c5878298f160 | 0228c92c19df4decb94555bf26ba8e9ed1acdcba2b7bc426a5cda86d5072bfa1 |

The remote payload totals 380164 bytes. The historical candidate sources and records containers retain 17 originals (52591 bytes) and 15 originals (63519 bytes). The completed native container retains all 35 snapshot originals (142091 bytes). I decoded and rehashed all 67 nested entries, totalling 258201 original bytes with intentional overlap between containers. The historical waiting receipt retains its archived byte identity and observation time. The completed native container matches the completed local manual snapshot, including its final receipt and all five actual logs, file for file.

## Commit lineage and actual ref update

I checked the original operation-response record in recon/n02-success-operations.json. There were two ref-update attempts. The first used parent b9168e342030df8a1ed78ca6c948c9ea14aa172e and created tree 5ef0671be0426c21b013052ecda74605d6668f36 and commit 810a4f43cb25d2386f2c9e081d1587de227b9685. The response to its update_ref was isError=true with GithubGraphQLAPIError, error code UNKNOWN at 21:27:36 UTC. Subsequent GETs of main and the ref both recorded 03b50c55449ba9051c89551a1872682370bc7208. I independently fetched the first commit metadata and the compare from b9168e34 to 03b50c55. It is ahead by exactly one, behind by zero, with six files confined to ThirdBatch09. 03b50c55 has b9168e34 as its sole parent. The first candidate commit was not part of that observed main history.

The second response recorded success=true with force=false and expected parent 03b50c55449ba9051c89551a1872682370bc7208; the immediate main GET recorded ff8092bc. My independent Git commit GET for ff8092bc confirms that sole parent and root 4539190d8a0c3001cc6bd0d1f12bd0a707919287. The direct compare from 03b50c55 to ff8092bc is ahead by one, behind by zero and reports exactly 13 added and two modified files. In my later live-ref GET, main had advanced to 160af66deb43881d48e107c7bf0c49f4784b1429. A separate compare confirmed ff8092bc as its merge base and one subsequent commit. The fixed-commit readback refers to ff8092bc.

## Independent Git object and ownership verification

I fetched the parent and child root and CriticalEmbedding trees and both recursive ThirdBatch10 trees. All six listings were complete and untruncated. I reconstructed the real Git object bytes with modes, names, raw object IDs, Git directory sort order and the tree header; all 16 tree hashes matched. The owned subtrees include five actual trees before and seven after, plus the two root and two CriticalEmbedding trees.

| Git tree | Parent | Published child |
| --- | --- | --- |
| Repository root | 2fb79ae416aeecaf69e21d090f1171d32144e43d | 4539190d8a0c3001cc6bd0d1f12bd0a707919287 |
| CriticalEmbedding | 242fa7a5d9f8c3e1d41e1428e5de1ddc5e6368f6 | a1bcd044397b78a4b53b43cbabfa950007474e31 |
| ThirdBatch10 | 1d3665f65fe0fb178a1f492a05130a490ce3fe98 | ce9ee5176b9ed0cb15ae37fc670ddcc2924da63c |

All 12 siblings of CriticalEmbedding and all 29 siblings of ThirdBatch10 have identical names, modes and IDs. The owned leaf count rose from 137 to 150. Every one of the 135 preserved paths, including the nine historical manifests, retained its original mode and Git blob. README.md and subgraph.json are the only modified paths. No other file was added or removed. The three published canonical Lean sources match the completed run inputs exactly. Their recorded acceptance covers one public producer and three anonymous consumers. J6d, J6e and N01.C2 were outside that run. Theorem 1 remains OPEN. This audit performed no ref update and ran no Lean or Lake command.
