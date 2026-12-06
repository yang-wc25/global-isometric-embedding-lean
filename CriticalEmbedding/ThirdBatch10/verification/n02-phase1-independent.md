# N02 阶段一签名发布回读

我对 `yang-wc25/global-isometric-embedding-lean` 的不可变提交 `6463e385cfec563cb4ae0581fdaf0ec5fbe251ba` 独立读取了以下三个文件。三次请求都固定完整提交 ID；返回文件 URL 也指向该提交。逐一解码完整 Base64 内容后，12,430 字节均与本地冻结副本相同。由原始字节重新计算的 Git blob 均等于服务端随文件返回的对象 ID。

| ThirdBatch10 内路径 | 字节 | Git blob | SHA-256 |
| --- | ---: | --- | --- |
| CARRIER_PHASE1.md | 10306 | `05243b20200130398c93f2413f6a3760f77d01b4` | `058e7867477008820278c8d235bc2d123dc2c1d008fdeaabbb43ce7c676a90f9` |
| interfaces/N02.lean.txt | 899 | `7925e165b9fb8e4bb8b60cba7f657f844cbc5442` | `5159417f201e27f03753554136441cb7ea7d0275f88501ec59d60ca22f6ba23e` |
| interfaces/N02Consumers.lean.txt | 1225 | `3f0c0085a56e7ecd9cc780b4971d7647f88886e7` | `8f85522ab58de64bb14161597baba0251797f7838994f6cecd65e8b4525b692f` |

阶段一说明中两个 Lean 围栏的内容与各自原始签名逐字节相等。另以最终本地清单核对发布增量，19 条记录的长度、Git blob、SHA-256 全部相符，计 103,750 字节。清单自身为 5,447 字节，Git blob `b9c4245fd2b31d1f7fcfe9070abee9928ac628bd`，SHA-256 `377cf78fe1a69a2cbd9f2d3bcc783bd3add081e7a873bd2be946af07ce806b31`。共 20 件、109,197 字节，17 个新增文件，3 个修改文件为 BLUEPRINT.md、README.md 和 subgraph.json。N01 历史清单仍指向 `0c08d07afe618e7f0112f546e8eca9f77c6ccef5` 的 38 件首包。

阶段一清单记录的准备基线为 `d0ec2707e700a314bcbb668288c7f52f08c3329d`。主控发布回执记载实际唯一父提交为 `cf896296a9687a6ccdf0c8a1c79b2e484d5986cf`，发布树为 `9e990509c0a40cc3395091245dbf5d2df86c7bff`，且已完成全部 20 件的远端回读。本独立核验的远端范围为表中三件，本地核验范围为最终 20 件。该发布锁定了单个公共头与两个匿名消费目标。发布当时 N02 的规范 Lean 证明数及原生检查数均为零。
