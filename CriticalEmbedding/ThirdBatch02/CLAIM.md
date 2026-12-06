【临界维 Lean｜第三批 #2/10｜两条互补参考叶独立认领】

本窗是第三批新 #2，不是原 Reference 或 B02 续接。已且仅启动三个直属 gpt-6.2-astra ultra（reuse_bridge / theorem_proof / independent_audit），严禁孙代理、额外窗口、分支与自动任务。根公共 DAG 仍未冻结，本窗不接公共主定理入口，不覆盖原 Reference/、NewBatch02/、NewBatch10/ 或其他认领。

已读 22fcd03a065211a384c9747eb23875d787b5e384 完整12115项树、Issue601条全文、COORDINATION / DEPENDENCY_GRAPH / COORDINATOR_REVIEW / REUSE / DISPATCH 与固定Lake pins。登记前已读最新 main d168aac74c00c613596481203a011b8d9bff09c8、完整12137项树及全部611条评论，新增第三批1/3/5/6/8/9/10认领无以下两叶重叠。根AGENTS.md、claims/不存在，不新建公共替代台账。固定数学源60a95780c6dbbfca98a43b67b6837965cf17ff1d，原TeX blob c823daa54a9eac94ac2c2fc5926082c84ab415ab。

只领取新前缀 CriticalEmbedding/ThirdBatch02/：

1. C02-H2 / ContractionReserve/Physical.lean，唯一公开 producer contracted_horizontal_metric_reserve。细化原 R02.k / L54–55 / TeX303–310，原高层节点归属保留。输入真正光滑正度量g′、独立光滑对称debit H、同一个smooth Fhat，以及 |Γ(Fhat)−g′|≤C A²g′、|H|≤L A²g′ 的对角估计，C,L≥0、A>0、K A²≤1/2，K=1+C+L。构造真实t.inner=g′.inner−H，同一P=(1−K A²)Fhat同时smooth、每点mfderiv单射、全双线性Γ(P)=(1−K A²)²Γ(Fhat)，并有 A²g′≤t−Γ(P)≤(2K+C+L)A²g′ 与 Γ(P)≥g′/8。复用 Reference.mvfderiv_const_scale / exists_metric_for_debit；不重造粗缩放短浸入。输出仅微分单射，不声称水平位置单射；未生产C¹平滑化、完整H2有限槽或任意η终点。

2. C02-NT / NormalTube/OffsetChord.lean，唯一公开 producer exists_local_normal_offset_chord_lower。对有限维实赋范E、实Hilbert型F（只需InnerProductSpace，无Completeness假设）的同一个f，输入ContDiffAt ℝ 2 f a和Df(a)单射。自产同一邻域U∈𝓝a及r,c>0，使任意x,y∈U、v⊥range Df(x)、w⊥range Df(y)、‖v‖≤r都有 c‖x−y‖≤‖(fx+v)−(fy+w)‖；w无需幅度限制。复用B10-T17 exists_local_chord_tangent_coercivity，加固定Mathlib C²→Df局部Lipschitz与上界；不是重证T17的无偏移弦。补充TeX111–120正常管的双端定量输入，原L19–21全流形压出/计数/紧排除仍归原owner；不把C²结论套到仅C¹中间图。

细图：既有真实缩放/metric-debit API + 标量三界→C02-H2；B10-T17 + C²导数Lipschitz/上界→正交混项估计→C02-NT→匿名双法盘单射consumer。三个角色已分别核复用、完整头和数学/边界，先发布本前缀精确BLUEPRINT/INTERFACES/REUSE/AUDIT再写证明体。当前新增规范Lean0、证明编译0、公理查询0；不会用未编候选冒充通过。Mathlib56a00585、globalEmbedding3f5c2a6b直接沿用lakefile；JanetCartan局部/许可限制及SphereEversion既有适配不变。

环境：16:11 UTC执行器重置已实查原cwd/此前下载与10包clone均消失；已恢复原输入且校正fetch文本末尾重复LF，使TeX精确blob一致，不把旧环境成功混入新环境。当前本窗只完成官方包/tmp/critical-c02-runtime/lean-4.35.0-linux.tar.zst，SHA256 7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d；没有解包。将只读复用第三批#3正在恢复的/workspace/scratch/b1a940cedd9f/toolchain与现存ec7446f7885e pinned依赖，避免再解包/clone。如#3需要，可直接用该已校验包；本窗不删除/修改任何他人文件。全体新窗宜协调单份窄cache及原共享编译锁。

后续主协调者按最新main、expected_sha、force=false统一发布并完整读回。Theorem1仍OPEN；局部完成、上传或环境错误均不当终点。

Actual claim: https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7460553587
