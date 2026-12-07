PI1 固定 source-index 消费核查（只读）
固定项目 27fdb0124a190e5c858693de3515835560dab455。逐行核 controller-v3.py.txt（Git 45fb5b7b483aa719a7a186d078980cfe42459f68）、layout-v4.py.txt（ec0d30f65eccdc51be749d60b2bcdba45d474ace）、materialize-inputs-v3.py.txt（977ee15f3c9a2a90620f1c4a6e9e7ce2a23e279f）。

位置 | 实际取值与范围
controller 141–179、588/612/623 | 排队前、取得原锁后、全程末尾，三次读取同一 plan.source_index.path，校压缩 fe646d0c…、解压 1f01db27…。全局 index.package_pins 恰10并逐固定 checkout 的实际 Git HEAD；all_source_rows 3758，module 为键。全部按 record.source 宿主原路读 bytes、SHA-256、Git blob（source_bytes/source_sha256/source_git）。package 挑出31个 root，logical_source_relpath+SHA 对应独立工作区快照。旧83/94/132完整映射与实字仍各核，37项 source_snapshot 在141–144及每一阶段474–476另核。
layout 68–69、110–118、254–263、462–503 | 每个用索引的阶段先压缩/原文双哈希，再取 all_source_rows。只读门遍历全3758，按 package+logical_source_relpath 从挂载命名空间读实字核长度、SHA、Git，并逐项要求实际 .olean/.trace。29个非本组 root 模块依398–421单列供 fresh。这里不使用 record.source，宿主物理供方校验与挂载后源码校验是两道门。
layout 304–329、340–375、424–458、467–478、506–547 | actual_setup 对实际运行成功的 canonical 模块，用 row.direct_imports 和全体键求集合交，要求包含于实际 setup.importArts；逐 import facet 再按 package/同 inode 核。canonical 32必+2可选共34（28 root、5 GE、1 Mathlib），34全在原new110，28个合同 root imports 与110逐序同，93条列项。按 module 排序 compact [[module,imports],…]+LF 为6305B/SHA 1e9d0f69050a6759694299dedf90c5ff42ab1de343638c082e2210cd1d9e3fb5。default 的表外 CriticalEmbedding 使用固定 [CriticalEmbedding.Foundations.Target]；strict两源及public/private两探针从各自实源按行读 import，不遍历全3758的 direct_imports。
materializer 132–182、210–222 | 不读原索引。固定合同 project_modules 给31件相对目的、bytes/SHA/Git及具体供方。24取固定 supplement.files[relative].source_utf8，6取旧项目文件，1取 v2，并单独核旧 v1不变；加4原控与2原探针构成37。Tensor 7独列、Positive 15只读引用。未来实际复制收据才给 source_snapshot_absolute_sha，当前没有执行收据。

物理路径可复核到 3727 外包 = 3645 个旧表逐件 package/source相对路/Git相符 + 82个新外包在 branch-source-closures 源记录逐件等于固定 checkout + 包内路径。10 pins均须验，本闭包实际用9个外包，Cli无源码行。31根源由合同6+1+24给出；新110中28根的实际物理供方逐项吻合。24的历史供方是 b1a940cedd9f/repo 21项、本窗 LG1 source-supplement 2项、777bb40701e5/repo 1项，归档能给物化字节；controller仍到原供方绝对路径读取。若某历史供方失去可读性，工作区正确副本不能满足原路径读取。以上没有测当前文件可读性。

现行三脚本直接索引全体3758的有序 imports、row.pin、host_source_exists、matching_prior_3870_trace、顶层 parser/notes 等的需求分别为零；与此相独立，压缩与原始JSON的双哈希覆盖这些字段、编码和顺序。原门按原样运行仍需要原 gzip 本体与当时真实路径等先决证据。六字段表和已知34份直接导入可作额外交叉校验或未来另立版本的输入依据；无脚本/门禁改动、无物化、无原生命令。
