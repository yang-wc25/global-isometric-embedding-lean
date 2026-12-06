# N01 源码发布的独立回读

我从 `yang-wc25/global-isometric-embedding-lean` 的不可变提交 `0c08d07afe618e7f0112f546e8eca9f77c6ccef5` 逐份读取下列六个文件。每次请求的 ref 均为完整提交号，均返回指向该提交及所请求路径的 URL。我解码完整的 Base64 内容，与 `repo/CriticalEmbedding/ThirdBatch10/` 下冻结副本逐字节相等，再从解码结果独立计算字节数、Git blob 和 SHA-256。六次 Git blob 重算都与 GitHub 随文件返回的对象 ID 相等，总计 44,925 字节。

| 前缀内路径 | 字节 | Git blob | SHA-256 |
| --- | ---: | --- | --- |
| SubmersionSlicing.lean | 4485 | `3cd89cfff3484a29c8370215d146bf67856eca7f` | `77d562a7eb85df3f87c0a78f037f654c47943ac18ff32b31d294434dfa45e7ef` |
| Checks.lean | 2361 | `258a7db6fea7fdcf57ae3e631a0b03d9094bff96` | `b8d3ba36925b704f73a48996f9fe7bdcc46de938da8160df979cd85d4912a1d0` |
| MANIFEST.json | 9860 | `c7ea46ede77f0d463a021d7562cff083812b0203` | `62e6763ee5dc2d10b065f0b22d46097d636622df87821a5bb4223f769b15ec1e` |
| README.md | 11709 | `da24722aec328425f94927950abb58c8320a20ce` | `7641180a194c266f031bc8fe44b446342e265ba65a04a2c737922df17132dd4b` |
| subgraph.json | 3110 | `7c201e1ab8ccdf3dc7dc3107f3874ce720693f15` | `fcd2887077b3e5dbc1acd795f36195413a6dcf9664ae9e861a5f26e18edec04d` |
| verification/rebased-native-01.json | 13400 | `102138731c1ad4060e4bd8267a8fd69cfa7cd7bc` | `70cdfe5d0496b60009d865fae27eabe3deec0f6f4d1c6a4bd7dbb45511999115` |

以本次远端回读的清单对全部本地副本再核一次，37 条记录逐条通过字节数及双摘要验证，无遗漏、重复或额外项。清单覆盖 168,194 字节，加上自身的 9,860 字节，当前本地首包共 38 件、178,054 字节。远端逐文件独立回读的范围为表中六件。

发布的 N01 是给定实际切片导数下界后的测度控制，附一个匿名加权应用。基线 `4de6e08e7730b58b10643f4c2e6af3dbc7e8c3ca` 上的四项命令和完整类型、公理核验见表中第一轮再验证回执。包内另附的第二轮回执记录在 `a5ff86a016203157b07e9ddd28cec088fa480428` 上实际执行显式目标与默认入口，两者退出码均为 0。提交父版本 `3c5c8e161897fd0893fbfbdb8c1edfbf15902493` 的包内预检记录 18 项已跟踪构建输入和四项已有阶段一文件的 Git blob 一致。发布时点的回执对进一步排队的命令只记录排队状态。构建默认入口的证明范围是 Foundations.Target 命题定义。固定原文 Theorem 1 仍为 OPEN。
