# Independent check of the 111-declaration workspace refresh

All three refresh commands exited zero. Independent checks recomputed the current SHA-256 of the 40 files named in `summary.json` and matched all 40 recorded values. The raw aggregate output contained exactly the 111 distinct public names from the first, second and next declaration manifests. Every root reported precisely `Classical.choice`, `Quot.sound` and `propext`. The raw aggregate output matched the previous successful 111-root strict run byte for byte.

| Recorded operation | Exit | Recomputed log SHA-256 |
|---|---:|---|
| Explicit aggregate and repository root Lake targets | 0 | `c0b172512446205478c5ac3af6dad68dfb40af77fdb8d916760477175eb60673` |
| Default Lake target | 0 | `150602ae73b55fd9b25eb260c3550c8c1cb9500e5d4d6452bd6ac34638ac6a9d` |
| Strict aggregate check | 0 | `484c61260499ba0d7629127e4dbcf19654e2452f327cfce2020f4567886271b2` |

The `2a5ffed` directory label identifies the queued baseline. The commands ran in the shared workspace after it had also received 169 files from `4c15bdc83fef604e1c24cfa37496c17e6ca54516`. All 169 current Git blobs match the synchronization receipt. Their paths are disjoint from the 39 repository files in the recorded source-import closure. Independent length-prefixed Git blob checks also matched all nine external or shared baseline checks in `import-closure-4c15bdc.json`. These observations identify the compiled sources and support the workspace refresh result. An isolated build of an immutable `2a5ffed` checkout would require a separate materialization.

The refresh summary has SHA-256 `baaec66b7c73c5dda5627a8c64c9852b2a2539ef069c92967dfe33c6f952aab4`, and the import-closure receipt has SHA-256 `314a5a28010aba3f926f18dc7ce287cfe075b79c3e443ae0821f2dbebc5085d0`. This refresh covers the prior 111 roots. The later uniform-inverse and intrinsic-Hausdorff candidates require their own verification. The repository entry still exposes the target proposition; its global proof remains open.
