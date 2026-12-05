# Independent verification of the published fourth packet

The fixed fourth commit is `c84f8c4112ddd864677eb3af7bdbe5b2c76f29e3`. Its isolated Lake build passed all 3244 jobs. The corrected independent native query returned precisely the 239 cumulative public names in the target manifest, in the same order. Their axiom closures use only Lean's standard axioms.

## Commit and file attribution

I independently compared the fixed parent `90cdafb3ad620b7bfffa44d2221b8705de9a9507` with the published commit through GitHub. The comparison had one commit ahead, zero behind and the stated parent as merge base. Its 83 additions and three modifications matched every path in the 86-entry candidate. Each changed path is under `CriticalEmbedding/NewBatch04/`. The modified files are README.md, BUILD_STATUS.md and DEPENDENCIES.md. A simultaneous comparison of the published commit with `main` returned identical, zero ahead and zero behind.

The final candidate contains 725738 UTF-8 bytes and its JSON SHA-256 is `72c31266a89928134b3d5271fa8a1412c26d1ca134b15043258ae341141428a4`. I had checked every candidate entry against its workspace bytes, SHA-256 and Git blob digest. The frozen 76-entry base remained byte-for-byte identical. I separately retrieved the publication metadata, build history, final parent receipt and source sync from the fixed published commit. Their complete remote contents and returned Git blob IDs matched locally. The final build used the stated parent, the source sync contains 992 entries and the history records three builds. Those four direct fetches supplement the coordinator's recorded full remote readback of 86 files.

## Isolated verification

I recomputed SHA-256 and Git blob SHA-1 over each of the 1316 published files in the isolated snapshot. All matched. The inventory contains 992 foreign source/configuration files and 324 cumulative B04 files. I checked the extra native query separately. Its path is absent from the 1316 published entries.

| Receipt | Result | Tracked source files | Raw log SHA-256 |
|---|---|---:|---|
| `post-sphere-koszul-build` | Lake build, 3244 jobs, exit 0 in 96.662 s | 43 | `b5d0396c1c6e7fcee9619e39c57a8223a46adc1b35a7e36193e6b496898cb82e` |
| `post-sphere-koszul-axioms` | Initial query, exit 1 in 1.117 s | 42 | `5ccdc107b603f93a1111f6ac4945805f9e8cdff7a40a93575bbeae136d47e7cb` |
| `post-sphere-koszul-axioms02` | Fresh 239-name native query, exit 0 in 3.331 s | 42 | `f407990491c418eeb55aabc0c4fbf471b99542a1a5d9b1bb7e6b68abefe8423d` |

The initial query used `module` and `public import`. Lean rejected its import of the legacy `ContinuationAll`. I reconstructed that original query from the successful query by changing only the module header and four import prefixes. Its resulting SHA-256 is `589810e8589c6ba37be1cdff638f1f5ad9cb83f75574b5879ff1b4dd6365d5a7`, matching the failed receipt. The corrected plain-import query has SHA-256 `f0eb7139a7e7390433cd78d77beed1a6f7e5ffaa8889eca12a6f60d58ddc8f76`. The original 239 query lines are unchanged. Both successful receipts have all before-and-after source digests equal to the independently recomputed snapshot digests. The first receipt that failed differs from the current files only in this extra verification input.

| Native axiom closure | Declarations |
|---|---:|
| `propext`, `Classical.choice`, `Quot.sound` | 233 |
| `propext`, `Quot.sound` | 2 |
| `propext` | 3 |
| None | 1 |

The fourth packet adds 48 of the 239 declarations. It contains the M2, M3 and K5 production files. The published source and isolated native results leave the global embedding theorem open.
