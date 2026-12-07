# B06 两条 LTAR 侧车的现成读取与重算路径

Issue 1 的 7474301099（06:51:15 UTC）登记由 TB01 执行一次 30 秒 host Python/bwrap 私有写隔离能力检查。公告附有 12969 B 检查程序、787 B 同 FD 启动器和两份执行前静审。检查需取得三个允许写入位置的实际宿主 inode、只读哨兵 EROFS、挂载/FD/namespace 原始结果。公告把 native 入口和后继队列登记留在能力实测之后。该条没有任何工具链执行回执。较早 4078 B Issue 交接保留原时点。

## 数值相等之外的实际字节

- Mathlib.Data.List.Find 的 1386d59cf2a2db4b.ltar 为 13015 B，SHA256 7164c529f1dc994c4799a99a39477835db69bc5f496ed30b62eaaa80b018c819。tag-2 读出文字 195716609731108，trace 的 16 位描述符为 0195716609731108。历史私有 olean 大小 141912 B，Git 99813d35c7a39bfca44a07a3549126f1bd66cc0d，SHA256 66a8ebfc5180c7d19e20b9340deb1811ca0c0aa4c0ac42fbb74a4296b6f87909。
- Mathlib.Topology.Algebra.Module.Equiv.Pi 的 d0b36e13295589b2.ltar 为 36976 B，SHA256 4f682746fae7489db2a9ae9f3f0e266fc0c9225b6ba1b810809f8da4c8eb282c。读出 52969465956927，描述符为 0052969465956927。历史私有 olean 大小 88688 B，Git 2fb5cd61f14de2f7279e9f92614d0533cd0de042，SHA256 d458ed1bfd706c47e1de7b4d227c73f7d93aa395266e29461d98b6306a170d34。
- 两份原侧车预期均 16 B、无末换行，Git 依次为 e90316a16cd167b7c863b42060e09303c9b950a7、7f45437486fa1e29ad8fdf83fe35d0d2a044a526。归档给出的短文本不能判断私有 olean 的二进制内容是否匹配。子进程前 v3 就逐字比对侧车，因此不能把将来目标构建过程当作该次 preflight 的数据来源。

## 可直接复用的固定函数

1. Mathlib 固定 56a005855ea17e0b0958f73ec801ae140b0a1679 的 Cache/IO.lean（Git 5565fd2c223bf23a5a89eea4c3d457d6c3cb8626）在 479 行以 mkLeanTarConfig 给出 file/base 的原包路径映射，514 行的 unpackCache 经 140 行的 spawnLeanTarDecompress 调用 sysroot 附带的 leantar。该操作会写目的路径，带有 --delete-corrupted。是否实际启用以及私有目的、供者输入保护和原回执归属，由恢复方决定。已有官方 ELF 身份 2692960 B，Git 2fd341709659d68b57585826c79d26d0f2cdd9ca。离线静态符号及词典匹配与真实解包退出应分别记录。
2. leangz 固定 46485d0eca748ed2d2678e70d59949bbc602f32c 的 src/ltar.rs（Git edf88b33dde4ccd390a536e340eae2e8f98b2685）。371 行的 unpack 在匹配现成 trace 时可能跳过；493 行调用 unpack_one，临时文件在正常完成后逐件提交。567–582 行处理 LGZ 或现代模块组，按格式解压、取得 ranges，再分写 .olean、.olean.server、.olean.private。871–877 行 pack 将至多 20 字节且可解析成十进制 u64 的文本标为 type 2，583–587 行 unpack_one 将该 u64 以十进制普通显示写入。两个特例的前导零由这个转换消去。完整 LTAR SHA 和解码后的私有 olean SHA 各有独立作用。
3. Lean 固定 eb6cafb7290e8bd5f2937522d8d804f58f02bafc 的 Lake/Build/Trace.lean（Git de10607e262a092d9ce977fd544e207193729238）139–156 行用 ofHex? 要求长度 16 且合法十六进制，ofString? 和 Hash.load? 沿用该条件。二例的短字符串使此读取返回 none。228–253 行 computeFileHash 取 text=false 时对文件原字节调用 computeBinFileHash。
4. 同一 fixed pin 的 Common.lean（44904 B，Git da81fecaf0ab81cf0d797a92916c696e9747eee4）376–409 行，cacheFileHash 从实际文件无条件计算并调用 writeFileHash 写 hash.toString；fetchFileHash 仅在 getTrustHash 且 Hash.load? 返回 some 时复用，其他分支实际算哈希并写入。633–636 行 computeArtifact 调用 fetchFileHash。Module.lean（67492 B，Git 2c82aefd2a2f0df17e438ef03d9cfc542e9e506d）901–918 行对现代模块的实际 .olean.private 走 computeArtifact 的二进制分支。1093–1102 行给出非可写包缓存、已判 up-to-date 时的明确调用路径；缺产物时还要走相应回放、解包或编译条件。993–1004 行是真编译后先清侧车再计算的另一路。714–729 行 cacheOutputHashes 是另一个已有 API。只调用外层 Mathlib 解包并不保证这些 Lake 分支实际执行。

最小剩余凭据是同一私有路径的两份实际已解码二进制大小/Git/SHA、各自对应的 trace 输出描述符、原 type-2 文本，以及在获准上下文中从同一二进制重新产生的 16 字节文件。如果实际内容不匹配或短记录仍原样，保留该观察并交缓存 owner。这样可以区分真正的内容重算、原格式文字以及回放或跳过。这里没有执行解码器、Lean、Lake、npm 或队列，也没有改写任何侧车、源文件和 STAGING。
