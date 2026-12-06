# J6c 阶段一发布独立回读

我从 `yang-wc25/global-isometric-embedding-lean` 的不可变提交 `8960d9f04f12a33aa5e9ffc72ac9252e6afcfc24` 独立读取下列两份全文。两次请求及返回的文件链接均固定该提交。经 Base64 解码的 8,993 字节分别与本地冻结副本逐字节相等。字节数、Git blob 和 SHA-256 从远端正文重算，与阶段一清单相符，GitHub 随文件返回的对象 ID 也分别吻合。

| ThirdBatch10 内路径 | 字节 | Git blob | SHA-256 |
| --- | ---: | --- | --- |
| CARRIER_TREE_PHASE1.md | 8001 | `24fa9e891830f0e56349012c93c14dd9bb7460ed` | `07ca20f1c8cf8c8ae8d2bce9c278d5e6b0b70384ed28812d33e06b96e44cdeec` |
| interfaces/N02Tree.lean.txt | 992 | `0335237ba0641a6d9164b1c9d8e3bb618598a8a4` | `647f1cc25db2d0f53fccba8b021ad090d531e4d102f57387a2ef26329c69ac5a` |

说明的唯一 Lean 围栏完整等于单独的 992 字节签名，且与独立审查过的接口原稿逐字节相同。首轮 N02 已冻结的 23 项输入另经本地复核，均保持原 Git blob。

主控发布回执给出的唯一父提交及 expected SHA 均为 `621e2f0496b338654b7cadf9d2e280243748096a`，发布树为 `ec1ba62442aae3e007c1db77181c08321778d5e3`。主控已读回完整 12 件、58,983 字节，变更为 9 个新增、3 个修改，其他目录无变更。上述完整增量另已逐项在本地核过，阶段一清单自身 SHA-256 为 `a63dd07748b4715db64e0e01c8f2cdb94c5ae7e2778d5909591f385d5760d811`。本次额外独立远端回读的范围为表中两件。这个提交发布了 J6c 无体规格，提交中 J6c 的规范 Lean 证明和原生结果均为零。
