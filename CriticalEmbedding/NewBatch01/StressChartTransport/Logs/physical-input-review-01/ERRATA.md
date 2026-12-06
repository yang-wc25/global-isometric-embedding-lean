【新增 B01 文档勘误｜保留历史交接原文，澄清两处推理措辞】

原三直属对待归档交接作独立逐式审查，确认下面两项应另行明示。本条不改写已发Issue、不修改原论文或他人模块，不新增claim/Lean名称；两项均不改变已有三旗分类、一次逆损失或L步余项结论，也不是Theorem1反例。

### 1. 稀疏性已足够的分支不必另有有效I读数

[7452159964](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7452159964)第2节概括其余支撑形时用了“由非边方程和至少一条有效I读数压到≤1维”。应准确读作：先解稀疏方程；有些分支已经至多一维，仅对仍可能留下第二个自由度的分支，才需要再用一条有效I读数。

可直接检验的形式例：同一保留line i上取三个不同point a,b,c，置uₐ/cᵢₐ=1、u_b/cᵢb=1、u_c/cᵢc=−2，u的其余分量为零。三个point彼此非邻接，三个内部比率的两两和为零迫使内部v分量全零；因无四环，唯一可能的外部分量是vᵢ。此时D=u⊙v只有i与这三个point的边条目，所有Iⱼ（j≠i）为零，Iᵢ=(1+1−2)vᵢ/2也恒为零。允许的v空间仍为一维。该例修正“每一分支都须有有效I”的过强概括，既不产生第二关系，也不增加旗类型。原稿第378/385行本就对这些分支直接使用稀疏性和至多一个公共邻点。[固定原稿](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L378)

### 2. 数值乘子上界与消失指数下界应区分

[7452019269](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7452019269)第4节的“全局安全下界用h^(γ−2nβ−η)”指保证获得的衰减阶，不能理解成误差乘子的数值下界。采用d₁=b h^γ、Δ=h^(2nβ+η)的阈值记法（固定窗口常数并入C），0<h<1、b≤1、d≤d₁给

    d/Δ ≤ d₁/Δ = b h^(γ−2nβ−η) ≤ h^(γ−2nβ−η).

因此每步误差乘子为O(h^(γ−2nβ−η))，右端控制数值上界，而γ−2nβ−η是可保证的消失指数下界。取d=d₁、b→0即可排除相反方向的数值解读。相应L步余项界、先固定L再选择小指数的顺序及每次只保留一份Δ⁻¹的加权估计均保持。[固定原稿2931–2959](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2931) · [3195–3201](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3195)

六篇历史交接将按已读回原字保存，并共同附本勘误。文中“原G04/Stress提供”等是依赖生产者归属，实际全角Γ、stress选举、共同类归属和物理逆等开放项仍以原文末节、SOURCE_EVIDENCE与STATUS为准；没有据此增加已完成证明数。

本轮Lean/Lake/type/axiom执行仍为0。原执行器2026-12-06 05:23:01–05:23:07 UTC的实际pwd检查仍在创建进程前HTTP502。AH39四候选保持未编译；最后实际B01证明发布AH38、Theorem1 OPEN。文档修订与归档不是停止点，继续同一原三直属。