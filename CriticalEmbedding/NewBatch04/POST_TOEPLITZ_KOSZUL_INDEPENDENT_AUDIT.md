# Independent postpublication audit of the fifth packet

The published commit is 50c28530118568bcde126f9ff333e96c4bf8db12, with parent fc1d8b4a771cf46c84bb29d8101ff95bddcf4d67. I independently compared those refs through GitHub. The comparison was one commit ahead, zero behind and had the stated parent as merge base. Its 117 paths exactly matched the verified candidate, with 114 additions and three modifications, all under CriticalEmbedding/NewBatch04/. A fresh comparison with main returned identical at audit time.

The final candidate contained 1129608 UTF-8 bytes and had JSON SHA-256 07eda83af9b2659a44d9c6d1eb41829de8d507ba25beab7ba1f421ed3c7568e7. Its first 111 entries remained identical to the 734059-byte frozen base. I matched the coordinator’s 117 fixed-commit content records to this candidate. I also independently fetched the complete bytes of the publication metadata, history, source sync, parent build receipt and control timeout evidence at that commit. All five matched the local bytes and returned Git blobs. The actual parent build exited 0. The decision-window control process exited 124 following a timeout. The successful build was revalidated against the same parent before the expected-parent publication.

## Isolated build and cumulative native query

I recomputed SHA-256 and Git blob SHA-1 for all 1503 published snapshot files. The inventory contains 1065 foreign source/configuration files and 438 cumulative B04 files. The additional native query is listed separately, has SHA-256 8efd02464f1a6fd6594ed56d689935a358449cf267417f6fa9880804a59cb217 and is absent from the published file list. It uses five plain imports and reads the 269 distinct names in the recorded order.

| Receipt | Result | Time | Tracked source files | Raw log SHA-256 |
|---|---|---:|---:|---|
| `post-toeplitz-koszul-build` | 3260 Lake jobs, exit 0 | 125.528 s | 55 | `2c0100245b80a1305f11eb1a0b5d3401d1dc5be44f2c6f174e727a1224af9ccd` |
| `post-toeplitz-koszul-axioms` | 269 native results, exit 0 | 3.023 s | 54 | `e778ac43fa691567a20d3d2d24e27d058f6b5531481ef86154c9137a359d18b3` |

For each receipt I recomputed its raw log digest and every tracked source digest. The before and after lists are identical and match the snapshot. The native output contains the same 269 names in order.

| Axiom closure | Declarations |
|---|---:|
| `Classical.choice`, `Quot.sound`, `propext` | 263 |
| `propext` | 3 |
| `Quot.sound`, `propext` | 2 |
| None | 1 |

The fifth packet adds 30 of these 269 public declarations. The isolated results verify that packet together with the preceding four published groups. They do not establish the manuscript’s global embedding theorem.
