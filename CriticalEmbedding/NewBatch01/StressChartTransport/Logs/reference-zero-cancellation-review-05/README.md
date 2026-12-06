# 同一稳定法丛的实际零点修改与消去

本包继续原 Reference L22–L29。完整数学与复用说明见 [HANDOFF.md](HANDOFF.md)；固定源和原始历史日志身份见 [SOURCE_EVIDENCE.json](SOURCE_EVIDENCE.json)；未发表稿的精确修订、三角色终票和主线增量审查见 [REVIEW.json](REVIEW.json)。

## 具体推导

显式光滑球面泡给出全部两个新零点及其实际相对指数。固定同一材料坐标和同一个物理法框后，两符号为 γδ 与 γ(−1)^nδ。因此可直接用有限个泡消去原偶整数指标，而不把未实现的一般拓扑度分类当作证明。

对实际秩 n 交空间 E'=normalSpace(i,0)∩N'⊥，从真实投影构造双向局部框。逐点删除有限禁点及小平移的开轨道给有限搬移；拉回真球得到恰含两个旧零点的坐标盘。在同一比较管内完成无零变形，只对变化量作保持支撑的光滑近似，其他旧零及外领圈逐点保持。有限归纳后得到同一个稳定化浸入的两个实际正交单位法场。

这两场可直接进入已编 B02，得同一 c/G 的重构和原诱导 Gram 形式，再接已有实际浸入及临界短种子接口。形式 Gram 等式不自动传给实际浸入。若需保留已选 u，直接调用接受该 u 的 MetricReserve 短化定理。

## 验证边界

新数学装配尚未运行 Lean。一般 degree=k 标号、边界度加法和 degree-zero 球映射分类没有被本包宣称完成。实现仍归原 owner，本包0新增claim、0新规范Lean、0新公开名。主定理仍OPEN。

最终发布基线为8d6d8ed23bb2b015b8d3fe2a50b1f9fe16746c63，仅新增本目录8文档。先后两次B10增量为五件109934B与七件80849B，全部保留。旧包在创建tree/commit/ref之前被最新main守卫拦下，未发布。SOURCE_EVIDENCE保留较早91c38c33准备快照，其全部来源与控制已在新父树重新核同；最终expected_sha见STATUS。T25的纯欧氏共同参数正则零点叶属于B10，不与本包的实际局部零点消去混同。

HANDOFF终稿45359B，Git f5702515b8beebae21fad43f90d48c7ca37168e6，SHA256 e53fd007e096bbb56345e560077e137f649bd900917b8dc622fe0c46fe41c634。三个原角色已全文接受。55份选定完整源共1083851B；54处正文链接对应49份完整来源1056078B。定向核验不是全导入闭包。B02旧两包的14源、11原始日志和35/12项公理输出分别核同；本次新增原生执行为0。

[STATUS.json](STATUS.json) 记录实际执行器状态及未闭义务。随包携带的 [previous-619-postpublication-root.json](previous-619-postpublication-root.json) 和 [previous-619-postpublication-independent.json](previous-619-postpublication-independent.json) 是前次619dcf6f发布后实际生成的原字回执，不是本包尚未发生的发布后票。本包实际发布后另取完整读回，下一实质包携带。

[MANIFEST.json](MANIFEST.json) 对另七文件列出字节、Git blob和SHA256。未发表v1–v3及逐字修订在REVIEW保留，不覆盖既有成果。发布、静审和离线均不作为停止点；原三直属继续推进，无新团队、孙代理、分支、强推、定时或自动唤醒。
