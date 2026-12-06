# N02 两份复用说明的独立发布回读

我在 `yang-wc25/global-isometric-embedding-lean` 的不可变提交 `f2a3f7770347903f61be5ca191c9b8105d02107d` 独立读取以下两份全文。每次请求均使用 40 位提交号，返回链接指向该提交及所请求路径。从原始 Base64 解码后的 8,625 字节分别等于本地发布文件和各自原稿。下表列出的字节数、Git blob 与 SHA-256 从解码内容重算，并分别与发布清单及 GitHub 返回的对象 ID 校验。

| ThirdBatch10 内路径 | 字节 | Git blob | SHA-256 |
| --- | ---: | --- | --- |
| reviews/net-carrier-product-reuse.md | 5114 | `050ac6eae7ec495ba687b1342f259a09a01fb84f` | `c2c01cb4aea5b3c62cebded46e281ac91955612cb1e4125b9215eaf0e7216b78` |
| reviews/carrier-transport-reuse.md | 3511 | `1e0c11da5ce6719aa98b04b79701b95294050895` | `c47432d459b38373c6101360f40942ad007f59a42b50c1e7750eaedf6f244bef` |

此前本地核对的完整交接包含 7 个新增文件，共 24,872 字节，清单自身 1,980 字节，Git blob `ac8b5c6bfa8f704f39b408f92a434fac4d1e92f5`。主控的独立发布记录给出唯一父提交 `741b3a1b6f603e15db528825c61c7bcdd5e96a84` 和树 `43f78d29526cc9eea55c3830ac20551db2036b41`，并报告七份全文已回读、原 55 个路径对象不变、其他目录无修改。本次额外远端核验限于表中两件。

作为后续本地复核，我比较了首轮冻结的生产者和候选修订笔记。5865 字节的规范输入 SHA-256 为 `43061a2fd2ed85c5608207b25065557a15362cbb1dd4aa05e6e438dbe7de5153`。5822 字节的本地候选修订 Git blob 为 `95920717d1646fba70abfbc5fb22797a010a5670`，SHA-256 为 `9b77161910f510ebd536881587117560efb888c3a5626700273a7cebb47f023f`。唯一差异在源码第 77–78 行，`horder` 改为要求有限阶 k+1 非零，证明写为 `by simp`。该类型与固定 mathlib 的 `ContDiffAt.differentiableAt` 第二参数一致。这次静审没有编译修订笔记。首轮查询仍是 4360 字节、SHA-256 `9891a36c333af790acefb5551d1ea44cd01aecff5528120aba39d553f117a5cc`。
