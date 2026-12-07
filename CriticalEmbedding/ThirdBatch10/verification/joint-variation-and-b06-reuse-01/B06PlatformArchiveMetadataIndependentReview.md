# B06 平台归档成员元数据独立复核

完整实读 B06PlatformArchivePayloadIdentities.json（1836829 B，Git 471e15e647fe7595ff79d9e7866d735de8bdbb80）、B06PlatformArchivePayloadReuseReceipt.json（5701 B，Git 30282b4f03a5e2a94581ea53cc6f7d66a0b435d0）、B06PlatformHistoricalSourceIdComparison.json（2993 B，Git cf426482219490511fc45571c54f6c2bb66b3284）。另读 TB07 的两份清单及复用票所列七个证据文件，重算三身份，并将原 9936 个二进制成员及 1656 个源码/ilean 元数据表的相应行与本窗选择表配对。

8280 行均有不同的成员路径及 (module,kind) 键。按真实文件名对照，1656 个源及各 1656 份 olean、olean.private、olean.server、ir 的记录三身份均同上游。五类合 1488936827 B，其中源码 22321971 B。Lean/Lake 五个 Lake 模块的源码路径使用官方 src/lean/lake 区段，二进制均在 lib/lean。以上是已实际归档读取结果的元数据复核，本审未扫描官方 release tar 或重算其成员载荷。

另 fresh GET 项目 28b5b899a1b48f2002dfc8915771162be36eb770 的历史依赖记录 gzip；解压的 10916355 B、Git 40629f1ce0ab33d2a3ada554ccddb355d948fdeb、SHA-256 8973bac006f3e12ae19be4ed1dcccc3ee24341eeba8c6cad3bb1be9a1266fae9 与原 4526 条来源相同。从 6197 B 的 SpectralRatio 原模块重新 DFS 得 3730 个可达名，1656 个平台名排序表 44831 B，Git 7d998b72be747af68439b9e79aa0b1e26091e31f。逐行直接比对全部 1656 份历史 source_id 与官方源码成员的字节数、Git、SHA-256，三字段零差异。两份排序后的四列来源表各 242207 B，Git 98298d6ac33623d7ebaf8aa8b41e541ec0e1cb9d，SHA-256 336fd36d221dbc3badf8c0427c5bf362efb09d36ea7b73d33af7f5c390af81db。

历史同源结论止于 1656 个源码。另 6624 个二进制的身份由上游官方归档读数提供，历史运行使用的二进制、实时 Lean 搜索顺序与首命中路径、其余 2073 个外包来源、B06 真实编译与公理仍各有独立证据要求。未调用 Lean/Lake，未探锁、创建 staging 或修改上游证据。

签署：ThirdBatch10 独立审查角色。
