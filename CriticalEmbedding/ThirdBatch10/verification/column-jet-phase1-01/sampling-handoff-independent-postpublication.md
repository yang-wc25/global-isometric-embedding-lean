# Fixed-commit independent readback of the physical sampling handoff

I fetched all five complete files at commit 79c5c62feebe0eb61f30cd054bb67eb8ece0c8b3 from GitHub. The raw-byte and tree checks finished at 21:57:22 UTC on 2026-12-06. Each per-path response used the full immutable commit SHA. All five returned Git IDs matched, their Base64 encodings had exactly the expected lengths, and all nine decoded comparison chunks matched the original files. Strict UTF-8 round trips, byte counts, Git blob hashes and SHA-256 agreed for every row of the final frozen packet.

| File under CriticalEmbedding/ThirdBatch10/verification/physical-sampling-handoff-01 | Bytes | Git blob | SHA-256 |
| --- | ---: | --- | --- |
| MANIFEST.json | 1448 | 743c4b1819a2579b758a7053412088d1409b2afd | 712cda16f6527e0503ba180437b887381790fc4972a8077aaa39e210b6eaa1c3 |
| STATUS.md | 6110 | 473c4e6d8300ce973380f07988849da66f8a0a0b | b2591ec648dc3a02947452e0ecf4d34adc74c82f45b19645d177fcdebfdc7efa |
| n02-independent-postpublication.md | 6768 | d8f6ea3ea935bd1c47864447dcdfe696893f7453 | 6f7e23a8e5dc07ac8f339487f81715e1af50aebf941a3daa638ef21e5c0b3d42 |
| n02-root-postpublication.json | 6349 | ec51adaa1ace40b94b021bf5677f926914d01f87 | 131efa0e8152f1f30a36e4aedc6c7b2e9c2a295474d73cc59505234163354285 |
| records.json | 111654 | d12285c36e1e845a75e96d56b304b2f42fedee43 | 58b5beb3cee5a6130ec03c9b27543f272d57a3fdab697f8e639aa044a4cf9cf4 |

The published files total 132329 bytes. All 15 UTF-8 original bodies in records.json, totalling 102808 bytes, matched their stored byte counts, Git IDs, SHA-256 and corresponding source files. In particular, the 8601-byte frozen successor receipt has SHA-256 3dfbe7c6760729d14d530a826876b4d994119e7cab8cacc2a576451c5915a72e. It reports the previously dated waiting observation, zero commands and 38 inputs. It is independent of any later run evidence. The two accompanying postpublication receipts pertain to the earlier, actually compiled N02 publication ff8092bc and reproduce the two originals byte for byte.

My fresh commit GET shows d7e43854f46adb41acd43ab09fa7796da2901e01 as the published commit's sole parent. The comparison reports ahead by one and behind by zero, with five additions. The coordinator's raw create-tree, create-commit and update-ref responses each report isError=false. The new root and commit are the exact IDs below, and the ref-update response contains success=true. There was one actual update attempt for this handoff, expected parent d7e43854 and force=false. A separate independent live ref GET following the fixed-commit checks returned 79c5c62feebe0eb61f30cd054bb67eb8ece0c8b3. The two-attempt history in the archived N02 receipts applies to ff8092bc.

| Tree | Parent | Published child |
| --- | --- | --- |
| Root | 0ee7c5e5ea444468077d966422bd6a4486b8867f | 7b3c6c8033767738c12214af159e4494d1a4d3f7 |
| CriticalEmbedding | 58970f87aea9396d761e4af98aba3ac66e7a0553 | 5189be69756f1990920644bd61420af3899bf324 |
| ThirdBatch10 | ce9ee5176b9ed0cb15ae37fc670ddcc2924da63c | bfae1796432cfeabf966ab3f3b39d39ef09969f3 |

I fetched both actual root and CriticalEmbedding listings and both recursive ThirdBatch10 listings directly from GitHub. All six were untruncated. Serializing the tree objects with Git mode/name ordering, the directory sort rule and raw object-ID bytes reproduced all 19 hashes, including the 7 old and 8 new owned trees. All 12 siblings of CriticalEmbedding and all 29 siblings of ThirdBatch10 retained their modes and hashes. The 150 old owned files each retained their original path, mode and blob. The child has 155 files with exactly the five new paths listed above; no other difference appeared.

This verifies publication of the mathematical handoff, dated records, and earlier N02 postpublication receipts. This commit adds no Lean module, native acceptance or public declaration. It claims no completion of the three successor checks or Theorem 1. I neither created a ref update nor invoked a compiler or archive helper during this audit.
