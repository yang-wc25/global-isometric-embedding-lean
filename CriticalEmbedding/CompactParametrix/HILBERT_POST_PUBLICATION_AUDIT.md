# Independent verification of the published Hilbert-factor sources

The exterior Hilbert model and finite tensor-factor isometry were published at `551883148319e1b8760d36deb85f3b2c50b9b72f`, with parent `46aeee674f698f58c2bc1cdc2c1a43f6d74fc789`. The frozen payload covered 40 paths. Independent rehashing of all 40 downloaded texts reproduced their SHA-256 values and Git blobs, including the six Lean sources. The commit changed 38 paths. `EXTERIOR_PLAN.md` and `TENSOR_PLAN.md` already had the submitted contents at the parent.

The downloaded Lean files were materialized at 18:28:57 UTC on 2026-12-05. The cache-reset receipt records removal of 96 reproducible build artifacts associated with those six modules. The subsequent Lake command started at 18:39:52 UTC, 655.106 seconds after source materialization. It built the two named consumer targets and the project entry point. All six packet modules appeared individually as built modules in the raw output. The source hashes matched the immutable download, the working files and the before/after command receipt. The two recorded hashes for the unchanged project entry and target definitions also matched.

| Built modules | Declaration queries | Independent examples |
| --- | ---: | ---: |
| `ExteriorHilbert`, `ExteriorMatrix`, `ExteriorAdjoint`, `ExteriorHilbertChecks` | 11 | 8 |
| `TensorEuclidean`, `TensorEuclideanChecks` | 4 | 5 |

The postpublication Lake command exited zero after 17.432 seconds and reported 2,901 jobs. Its 15 printed names matched the 15 source queries exactly. Every declaration printed `propext`, `Classical.choice`, and `Quot.sound`. Seven existing module-format warnings were replayed in `GlobalEmbedding.Paper.InducedMetric` and `CriticalEmbedding.Foundations.Target`. The published modules produced zero warnings. The surrounding batch subsequently returned exit one because separate, unpublished CP17 and CP18 sources failed their own strict checks. The successful command in this audit covers the six public Hilbert-factor modules and the unchanged project entry point.

| Evidence | SHA-256 |
| --- | --- |
| `READBACK_HILBERT.json` | `116b3401eb73be92e4ba063eb94343355985a98b31b91729b33892a82670de41` |
| `Logs/hilbert-postpublication-cache-reset.json` | `8d086ce638e72270d0bc9efb7d8eff82541171ac44551745684f6ae6c5c1f7ef` |
| `Logs/HilbertTensor-lake-hilbert_post15.log` | `0369e2f6b76ef90ceb401f8ebf8f0d6aa39f2668351479050888af6be2560eaa` |
| `Logs/HilbertTensor-lake-hilbert_post15.json` | `486dc088628e5a3f50607695e65688f016c2a8898911fb3232782f275641201f` |

This packet added ten theorems, four definitions and one abbreviation to the earlier 22 public declarations, for 37 in this window. The paper's completed Hardy/Koszul index computation and the global embedding theorem remain open.
