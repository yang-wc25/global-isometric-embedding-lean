# B06 外包源与已解码 ILEAN 独立复核

审 B06External2073SourceAndIleanReuseReceipt.json，9809 B，Git 112783497f988eb5b7dd8203cb18485e995441a0，SHA-256 c88fec5e89d72d1c451d1196c25a2be56d33e4ec321c9f53bb9439d3ff46dcc8。独立完整读取两套表中列出的 NB10 六件与 TB07 七件证据，重算其字节、Git 与 SHA-256。重新以本窗固定 28b5b899 的历史记录计算 B06 导入闭包；该文件展开 10916355 B、Git 40629f1ce0ab33d2a3ada554ccddb355d948fdeb。另实读 Mathlib 56a00585 的 Sqrt.lean 全 6406 B，Git 97eb457d12cd8d572257fca6f330c5b3788f7dd9。

在 3730 个可达名中，逐项对照 2073 个外包模块的三字段源身份，共 25341664 个源码字节。6308 次显式导入按首次出现保序去重，再加入隐含 Init，精确恢复 8303 条历史有序命名边；历史源图没有三项导入旗标。主交集 2071 项的实际 ILEAN 细项，共 66415966 B，其字节数与 SHA-256 逐项等于历史 ILEAN 身份。逐次导入的名称与三个旗标已比对 2072 个模块：主交集加 Deriv.Inv。后者只有另一次完整 LTAR 哈希及已解码的有序 ILEAN 结构，单独 ILEAN 的新哈希未见。Sqrt 两个 public import 由固定源第 8–9 行独核；此次只有 ZIP trace 索引与历史 ILEAN 身份。故 2073 个索引 depHash 的比较成立，保留的完整 LTAR SHA 数为 2072。

上述对照没有产生任何新的原始 .olean 载荷 SHA。历史每模块七种输出身份、ILEAN 结构、压缩 LTAR SHA、短 depHash 和有效磁盘首命中分别有其证据对象。未重扫官方 TAR/ZIP、加载产物、运行原生构建或新建 staging/锁；B06 首个实际门仍未执行。

签署：ThirdBatch10 独立审查角色。
