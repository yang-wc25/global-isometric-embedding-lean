# B06 SpectralRatio 单模块真实编译的验收语义

依据 leanprover/lean4 固定提交 eb6cafb7290e8bd5f2937522d8d804f58f02bafc。项目源 CriticalEmbedding/NewBatch06/SpectralRatio.lean 为 6197 B，Git 3b50d716d522684150ce03b75f94220609168e6b，SHA-256 e4bf12e341651624be62e955f7e34b082d60540d769f740ca0ff6a82e34e1d31，文件首行 module。本票为源审；没有本轮进程、产物或编译结果。

1. CLI/Build:70–77 将不带冒号的模块目标解析为 mod.leanArts。Build/Module:993–1004、1017–1024、1140–1141 在全名下登记这个 job。真正的 buildLean 构造 setup、清理目标输出后由 Actions:29–65 调用本工具链的 Lean。Actions:84–109 检查真实 exitCode 与 Lean 错误日志；在 compiler.postponeCompile 生效时另走该配置规定的 leanir。成功才清理旧 sidecar、重新计算产物描述符并在 Common:307–327 写入目标 trace。预先存在的普通 setup 由控制器完整另存原字，之后 Lake 可以替换。Actions:54–59 在启动 Lean 之前就写 setup，故单有新 setup、mtime 或同一 setup 的重复字节均不能推出编译完成。

2. Job/Basic:29–64,85–91、Job/Monad:57–58、Job/Register:17–44 和 Run:112–145 的 monitor 对已登记 job 打印动作。非失败 .build 是 Built，.replay 是 Replayed，另有 Reused、Unpacked、Fetched。Common:242–256,276–286 与 Module:1026–1114 有多个真正的缓存分支；回放会重放旧命令文本。默认界面不保证输出每个无消息的 replay，不能由缺少 replay 行倒推出编译。成功汇总中的总 jobs 不是 Lean 编译次数。非目标的 replay 不妨碍验本目标。

3. 单叶窗口的最低可操作门是在原有两锁内先核固定命令、源与上下文，根据绑定清单复核 3730=1 project+1656 platform+2073 external；15 项目标路径按 lstat 核查，任一预存即如实取证前置退出。setup 单列原有/无与前后原字。真实子命令自然结束的 Lake exit 0、可归属本次的完整日志中全名精确的成功 Built caption、同窗口中新生的七件正常产物及七个 sidecar 和一份非 synthetic 目标 trace，三类证据相互对照。忽略 ANSI、计数、图标、耗时的呈现差异，必须区分 Built 与 Building 和别的模块全名。trace.log 中当前目标的 Lean 命令核对实际冻结源、-o、-i、--setup、--json 与绑定工具链；rawProc 在实际调用前记 trace 级命令，若 UI 过滤则从真实 trace 原字读取。仅旧缓存回放、只有 trace 内命令、只有成功汇总、控制器超时/信号或锁忙均不足。若已经选定的结果捕获缺少本次动作证据，报告“本次真实编译未证实”并保全实际输出；不能改写为 Lean 源码失败。此门不扩大至数学校验查询或别的叶。

4. Config/Module:95–132 给出六件 lib/lean 下的同名 .olean、.olean.server、.olean.private、.ilean、.ir.sig、.ir；.c 位于 ir 目录，.trace 位于 lib/lean，.setup.json 位于 ir。前缀用项目真实 build 和模块路径。Build/Module:836–847,890–918 对 isModule=true、当前无 LLVM bitcode 的配置给以上七件。有 LLVM 后端时还生成 .bc，故七件以绑定配置为界。Build/Common:376–409、633–636 与 Build/Trace:98–101,108,139–181,228–229 表明每个侧车名为产物全名追加 .hash，本版输出是16个小写十六进制 ASCII 字符，无末 LF。七产物均按原二进制字节计算，包括 .c、.ilean。各件同时保存独立的字节数、Git blob 和 SHA-256，把 Lake 的 UInt64 另列。

5. 当前新鲜 trace 的 JSON 见 Build/Common:57–75,126–149,176–189。schemaVersion 是 2025-09-10，synthetic=false，depHash 是有序组合的输入摘要，inputs 是有序 caption/value 对树，outputs 是模块输出对象，log 是 level/message 条目数组。Build/ModuleArtifacts:29–51、Config/Artifact:16–17,42–65 的具体对应为 outputs.m=true，outputs.o 是依次对应 .olean/.olean.server/.olean.private 的三个字符串，outputs.i 对应 .ilean，outputs.rs 对应 .ir.sig，outputs.r 对应 .ir，outputs.c 对应 .c。每项必须是对应16位 sidecar 的值、字面句点及完整扩展名（如 HASH.olean.private）。Module:594–633 的输入还涉及依赖、工具链、模块名、选项等，depHash 不是源、setup 或产物的 Git/SHA，也不是将3730个SHA排序串接后所得。缓存可以回放一份原 synthetic=false 的 trace，必须同时核本次真实动作。

6. 纯文件重算 sidecar：读七件原字，按 x86-64 小端执行 src/runtime/hash.cpp:15–58 的 MurmurHash64A(bytes,seed=11)，然后外层 mixHash(1723,k)。m=0xc6a4a7935bd1e995，所有乘法取模 2^64。内层起 h=11 xor (len*m)，每个八字节块做 k*=m、k xor= k>>47、k*=m，随后 h xor= k、h*=m。剩1至7字节按小端异或入 h 后乘 m；无余数不作这步。结尾 h xor= h>>47、h*=m、h xor= h>>47。外层令 k=h*m、k xor= k>>47、k xor= m，返回 (1723 xor k)*m 的16位小写十六进制。外层第三步是异或常数。固定依据 ByteArray/Basic:142–146、Prelude:4820–4832、runtime/object.cpp:1883–1885,2703–2705、runtime/hash.h:15–23、include/lean/lean.h:2293–2301。独立云内 BigInt 移植的参考向量为空字节 21c42906adea99f5，单0字节 0a3709df87e5625c，ASCII abc 为 4ee8255398c6e574，连续字节 00..0f 为 53dbe9afa39431d9，00..12 为 a43f45885016a82c。它们不是现场 Lean 日志。源叶另按 Module:30–35、Trace:173–178、runtime/object.cpp:2550–2554 把 CRLF 归一为 LF，对绑定 B06 源计算为 5a05c30a52617cba。

7. setup 是 Lean/Setup:188–212 的 ModuleSetup JSON，Build/Module:659–671 设置 name、isModule、可选 package、importArts、dynlibs、plugins、options，imports?=none，使用原文件头。派生编码会省掉 Option.none 的带问号字段，并从存在的可选键去掉问号；据此不能要求存在 imports:null。importArts 是预解析模块表，每项为变长双层路径数组，见 Lean/Setup:65–85。Module:246–298 对导入可见性、meta 和 Lake 可解析模块作选择，不能强令 setup 的键数等于外部冻结的3730。核 name 精确、isModule=true、真实路径及配置上下文与护栏一致；setup 原字单独归档，Lake 不为它生成上述七件的 .hash 或 trace.outputs 槽位。即使 setup 前后完全相同仍是合法情况。本票不要求新 helper 子进程。

固定官方源码全文身份（TSV，依次为 path、bytes、Git blob、SHA-256）：

src/lake/Lake/CLI/Build.lean	8447	273a5eb58721bb87d70c485ffed9ab064c4e7e4a	54c0be50b874fbe993831628f7b86d30cebf4e4bfbcbb9cc394c3015597dd652
src/lake/Lake/Build/Module.lean	67492	2c82aefd2a2f0df17e438ef03d9cfc542e9e506d	c67fff2c7bd95671b49ea64482c4f843f55fefdc4c038858f22a269f0b070b69
src/lake/Lake/Build/ModuleArtifacts.lean	3245	023c77ff518975314123f6dc925b6246e96af41d	92e702732989b39f4597ae89feee18262d5a44a4810e96ada3a195c58c64af23
src/lake/Lake/Build/Actions.lean	7407	88a4677a9f1ffaea6d82a40cf2fe6099b9a8395f	9c7d7101f89eb1d0618d8a76b86c30d628932ed2d2088db29792fdf88fb1e870
src/lake/Lake/Build/Common.lean	44904	da81fecaf0ab81cf0d797a92916c696e9747eee4	ac4245ce6f64078d0204503c0340d27572e331c2a3df452b29432b463fe2fccd
src/lake/Lake/Build/Trace.lean	13333	de10607e262a092d9ce977fd544e207193729238	1e8c5fc3965fa87a215ff707b536b40372eb3edbb7807a68e6fddaa86af1f738
src/lake/Lake/Build/Run.lean	17040	9b9c8764d5b3fcdbf03045e75a0fc3f006a8c381	5fa858b9ced499937ef703e32db31fad00118ca4982bf8ad0e250c435ce5e08c
src/lake/Lake/Build/Job/Basic.lean	7846	ec9922e8f84efec5ee616c872c55928fd41925f4	2b3784ac07cc9cf44cf4da8986355d0b2de642b53c563261a5ddeb5515d9e5d1
src/lake/Lake/Build/Job/Monad.lean	13368	0c434907881707d0a2df435db36aee51894f6a51	37e72e8c86410e64672e750aa77b92b947fa5028b061c38ae449aa9baaba3f8c
src/lake/Lake/Build/Job/Register.lean	2717	700ecf9be3b0628952f0cc9b32ce9cac99a07607	9765e051367d8254ca339107326f2134e55bd1d7fee1abe0889cf53d31ca22e9
src/lake/Lake/Config/Module.lean	7842	1f8d74ee0164ca77922dd05fc2f2fd3487659bbc	87c14d8552b5115d2c1e0f22436ae6f7b5d03b8ccec125d2991327dc55535455
src/lake/Lake/Config/Artifact.lean	3464	41d6af1a9aa52d6888d3f245df38b4cd76a4dd5d	6edd8e732af8508a860320f99f54c154f6cae473bfe9e2b0d51c609987bb70aa
src/lake/Lake/Util/Proc.lean	2752	9ec2cba3546f9067f6121c1b9f6c2bd7122293ba	ac766e6c3ffd82923781cb302deee636d1d80018e72366f0cbcf6ad589f95097
src/lake/Lake/Util/Log.lean	22562	93ff18daf5c508d7b31c153f2ca5fdb5aa29d170	037657c055d4e9d29ad5d757f19c729c1b1e751650f07e793ead97423ee45f7b
src/Lean/Setup.lean	7655	fb9fbd413e65ea6c1eded3dcab8a8200be827994	eff05a30636e084ecf7c52e4019a1f5497d48b5b023b73f0e979abde91d419a5
src/Lean/Data/Json/FromToJson/Basic.lean	13419	2b2815f5d412cd0ece92838b0a2b0267ddd563d0	d572c3a48a97ab550ca3ae264274b6760ced60164652ac3ad00eac65bee1b22d
src/Lean/Elab/Deriving/FromToJson.lean	11302	9e1f6e6d0ddddc9e050cd6d5c7f28b75c5881d74	f77b755cef1930a76ac51a631467de28e23e6c183a8657d349cbb13a9206a0ca
src/Lean/Compiler/Options.lean	1705	415d943f74341c45597860e38bf2686db9d4e7d2	26077071ffc64e4032d2d573c4013e96078367dc832a677afc981fb16c7496f2
src/Init/Data/ByteArray/Basic.lean	16698	a5af34e5a60912bbb1d918219572dbcc7a368488	d5c8d0931f8d65a6abf13a4da3cfe6b2d3c9b2dc24bad3b180d865978411dc93
src/Init/Prelude.lean	241385	58a4c37053f30d37b824190b934e759c16e53d7a	390e6b57ead28cb821a65533b21357f2f02d0a1525602f5a1ce9ee3eeb81fd12
src/runtime/object.cpp	103506	9ed90394aef37e09135ddb1382bb70bf84d5086a	1dba3476a698ab05f8f0a56c323487755790675046e90219218cb9727658ead4
src/runtime/hash.cpp	1480	526411ac184d7cb4b56ee6f8f205366df3607d5e	9b677d0ef3d7f1dbcb9e6c019b15b2fec1fd0cbe112cd103655c56a8220ddfac
src/runtime/hash.h	503	105ec6ca67d3ed18b0e64dffd8a96a256697490e	fe27044afcc40e24c69287cbd7c5b6ac4989221cdfb839dd00c8b3831609155a
src/include/lean/lean.h	142530	32f869d2740de59bd52b1e4108904d1a1fad1aa1	eb951e1171d39b828e7ad60aed0b90759598b678bfe58cf85c65a1559c021bf9
