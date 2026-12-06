# N02 首轮失败包的固定提交独立回读

独立从 `yang-wc25/global-isometric-embedding-lean` 的固定提交 `e6d37a1cb76196aac7d446af6a9934164f8f861e` 完整 GET 以下全部 22 个路径。每份返回链接均指向该提交和该路径。将返回的 Base64 原文解码后，独立计算字节数、Git blob 和 SHA-256，并将原文与最终待发布载荷及本地同路径文件逐字节比对。22/22 全部相同，共 288458 字节。下表使用 ThirdBatch10 的相对路径，Git blob 同时与服务返回的对象 ID 核过。

| 路径 | 字节 | Git blob | SHA-256 |
| --- | ---: | --- | --- |
| README.md | 15882 | `aef65e5c8fc73b2b6d0c7d488823d710e7df7dbd` | `042e1944cd68b0e3f1115fa3a08571c9f0a4e4d1f86471fd06c215228ea94a21` |
| CARRIER_NATIVE_FAILURE.md | 6778 | `e3e5fccf5d86c4c0324e936584831f23532af9ad` | `3fa800d80981480d196383c2b37bf57145a5d3d4e4ca37516503cbb16dd130a3` |
| verification/carrier-native01/original-records.json | 133497 | `8a08e4990ecb45410a3c03fdbb6c6de40d60e61b` | `7e35f6f61d492d12ab69a5a31b68915eb1aa20c32945d85dc94560290f85dcaf` |
| verification/carrier-native01/manifest.json | 7569 | `56b95ca9f9dcc2b9b9383ebaac41157b9d474629` | `dec9978bd9ae92101785db27890be16ffd45c2882d07ed47ef5bc48467feeef3` |
| verification/carrier-native01/repaired-producer.lean.txt | 5752 | `a37c7b0978e710ce6af9c4ce8e98c7d459ec9cb0` | `d779be772f2907128d3c0c4a57ab3958b24b53ed5ab67fc154bc8e14d8648ea8` |
| verification/carrier-native01/independent-failure-review.md | 1989 | `0c2875774b3b48ad814fbef0ed1604054f80cb41` | `d7f3873083d02e4fd5d73cbdf4fe56479762453db444c5e3ef982d41da242c99` |
| verification/carrier-segment-phase1-publication.json | 6771 | `21a4cfe0ee8d246031048e11dc37e7fc0780905c` | `8b4bb5c33c69de0063466e55d01f8b46bda26752651a7ffd2a9c2708f39ab97d` |
| verification/carrier-segment-phase1-independent.md | 1688 | `9a6125c6098390a4a2b9b6431298147bcc34714c` | `a41dc92b776d81659ee24dac3d8c11b27bb965d10089d85ef82117519a5550d6` |
| reviews/original-carrier-typed-handoff.md | 3898 | `3fad0ce93c61a1aa8d15c247d812ed86742ebe0a` | `510d2d2a42a2eab2444af3c59b61f5fcf573ba4e0994340d3bb3173fa1e65e7c` |
| reviews/determinant-guard-reuse.md | 3655 | `8ef43d75408444e89544ba8ef7c5b1eea30840b5` | `863b45def797e35ce78581a76b6f2e1bbf7203252a7133dfa03944f0252b2664` |
| reviews/n02-source-acceptance-matrix.md | 5012 | `94b7a4791de126a5a5325e83b98481b6801fe1d0` | `3a9850a4295330a82037f20bc76628699e64dc6b2344186b6ab19e31a673d9fe` |
| reviews/finite-return-exponent-order.md | 5853 | `34eea201301328e6e206771b4d38b38f6810bcc4` | `fc3469185c4abd10b4b57243bd695e1bb20b9327a31abf450f178fd6c29ac776` |
| reviews/physical-ratio-draw-coordinate.md | 3537 | `daa6ef14405d578cdd05efd08ad6d41569e7a951` | `39fd41ec6f7832e3ed224f884f58a329aec542c346095bd43ce97fde5dd86a6a` |
| reviews/physical-ratio-sampling-direction.md | 6361 | `90df0f3f8d754ad3176ab43ea9118c788116a19b` | `c995c9192a9b2600058577fc49b1f6fc8ad2c8c8944c9f6a9a9fffeeb213002f` |
| reviews/physical-ratio-c1-opening.md | 7376 | `3706f4cc75cdff4ab16af7d05fd08821144c2f28` | `2979a13ac86e4bd815376d54670fd3c9f1bd1969929c665c0575f726bba5c017` |
| reviews/physical-ratio-measure-bridge.md | 4099 | `c36532afff07b87f78e632b0524cc1c89b601d48` | `afbf076ef5cf7cad5d22f262f17e11edbca5a884f418599dac42cd491f16d059` |
| reviews/local-carrier-stress-interface-review.md | 3465 | `08ddaa59d64d53f9fef8947c53c6eb20362c3665` | `cd2c5d4f386b84fae1d1f8abaf7c53c69ccae42f833afe4f65a3be4241c31615` |
| verification/carrier-native01/second-run-observation.json | 6173 | `c067a7494b8254c422998ec7ecdb8c5c343794d1` | `63267788e5454dc0c8b41a7d33dabceec199d8c2978aa876d6933946c3a84909` |
| verification/carrier-native01/publication-pre-review.md | 3613 | `2510897ddee5fc0b7354662dbcfe3a6368858a3f` | `c8f0c57b3c271e234089bf4ca67a6f258006f4c2e892ef047df74fe755285993` |
| verification/carrier-native01/initial-packet-files.json | 4658 | `11594458a857047a1c265f3cae7de1db06f1f861` | `5ac7cd1c8722adb848e8d5bf002554b4b9a96f1df7c863c043f10d98b6d60930` |
| verification/carrier-native01/publication-preflight.json | 44670 | `d3025a5c6c2e94105feda7478c79f25ef76aeb38` | `e997d27f78ae0390a32122e2b89ac1dd363271c57c087622ba8c6ee2775c11f1` |
| CARRIER_FAILURE_MANIFEST.json | 6162 | `de7c7063e9a1e6921c44e61b2ecf8ec201e3cddf` | `7757a69aff02b81858f1065d8525a69dc512567757488bf38c5bc4db0550806a` |

## 唯一父提交与变更范围

用固定发布 SHA 向服务独立查询第一父提交，返回 `c98f62256f31790bb2e0d3fe2240a5313854aa31`；以同一 SHA 查询第二父提交，服务返回 422，明确表示不存在该第二父提交。服务比较该父提交和发布提交，给出 ahead_by=1、behind_by=0、total_commits=1，合并基恰为父提交。比较出的完整 22 项恰为本表，仅 README 修改，另 21 项新增，无其他目录变更。此检查固定提交，不要求其继续位于流动分支最新端。

另按主控保存的前后原始 Git 树条目独立序列化并重算 13 个 tree 对象，均等于各自记录的树 SHA。发布根树为 `06c33321756b68e275c3df57ff50d55d7280fe3e`。前后根目录各 13 项，CriticalEmbedding 各 30 项。根的其他 12 个兄弟节点、CriticalEmbedding 的其他 29 个兄弟节点，以及本前缀的 83 个未修改旧叶的 mode、type 和 SHA 完全相同。本前缀文件数由 84 增至 105。本次固定提交可由唯一父提交快进到达；实际 main ref 更新的 success=true、force=false 和 expected_sha 等于该父提交取自主控保存的发布操作回执。

## 内嵌原件与证据结论

从本次远端返回的 original-records.json 再解码 29 条原文件，将每条正文直接与 logs/n02-author-01-failed-snapshot 对应文件比对。文件名集合、全部原始 119552 字节以及每条 Git/SHA-256 均相同；远端相邻 manifest 的 29 项及包总清单对其余 21 项的摘要也逐项吻合。原首轮的 23 项编译前后输入相同，缓存返回 0，目标构建返回 1（18:35:47 UTC）。独立的第二次观察记录的是 19:19:45 UTC 的 session 63362 正在等锁、无已执行命令；J6d 未列入第二次 spec。这个提交发布的是失败证据及后续候选审查，未增加规范 Lean 文件或 N02 原生成功结果。此次独立回读没有运行 Lean 或更新远端。
