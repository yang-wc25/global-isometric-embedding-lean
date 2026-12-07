# 第 1941 行联合 Gram 谱底的来源

沿用论文 60a95780c6dbbfca98a43b67b6837965cf17ff1d、目标库 8b71041425718dd95b0fa25608e907258570cabb、globalEmbedding 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b。此票补上已存联合变化公式从单一标记到一个参数球的量词。未运行 Lean。

## 哪些几何条件给出定点满秩

TeX 1573 的擦除结论控制活动标签上的二次评分。1605–1615 随后测试真实三次列 u′ⱼ⊗vⱼ，构造“所有右对均失败”的方向集 B。1921–1923 在同一已选 C、同一带符号实高余秩片上，按旧弱读数之张成空间 S₀ 逐组选实点。选点须同时避开 A、B 和旧左、弱读数的失败集。在这个实点，一个三次子式在右对坐标中是非零实多项式，所以其非零集与“新两条弱读数模 S₀ 独立”的非空实开集相交。这样得到同一个实右对。每组活跃列给 Wᵢ 满行秩，按旧张成空间追加的 2G 条弱读数给 Λ 满行秩。只有不带掩码的列张成，或只有各组两条读数分别正交，都不能代替此步骤。

固定 DAG 的 P01.04.c 负责裁掉过大的全右对失败集，P03.02.b–c 负责选点与实对。P03.02.d 的 weakReadingFamily_extend（WeakNormalFamily.lean 29–43）已经从模旧张成空间独立推出新旧族联合独立；同文件 46–79 在实际拉回配对已识别时得到全法向抬升族独立和 Gram 正定。正交化一对右矢量保持原秩测试，却不给不同组的夹角下界。例取两组正交单位向量 (e₁,e₂) 和 (cos t e₁+sin t e₃,cos t e₂+sin t e₄)，0<t<π/2。其联合 Gram 的最小特征值是 1−cos t。对每个固定 t 它严格为正。这个例子只区分定量前件。

## 如何在原有限参数族取共同下界

固定 n。在标记中心和同一参数 θ₀，各组各选 d=2r² 个非零掩码列成可逆方块，再在同一局部欧氏标架中为 Λ 选 2G 个列成可逆方块。令 s 为这 G+1 块的最小奇异值之最小值。在同一真实 Schur 图、同一被旋转场中，只要这些方块的算子范数变化都小于 s/2，则 WᵢWᵢ* 和 ΛΛ* 均 ≥(s/2)²I。理由是每个方块的最小奇异值仍 ≥s/2，剩余列贡献半正定矩阵。各小片可以换见证列和局部组框架；未选的掩码可以变为零。列/行数的必要界已由存在这些实际非零子式支付。

TeX 1950 在每个原标记延续其 G 组的同一枢轴和框架，取覆盖紧标记空间的有限小片，原有限旋转与慢变量截断共同定义一个参数 θ。在这一族上用连续性给各小片及 θ₀ 的邻域，取有限参数邻域交和有限最小下界即可。若局部球参数须嵌回全部原旋转参数，还应证在各中心所需切向属于该原参数微分的像。Stress/QuantitativeKernelSurjectivity.lean 55–60 的 exists_uniform_preimage_bound_of_compact_marks 对已给的同一 F，要求每个中心 (p₀,k) 连续且 F(p₀,k) 满射，推出在 p₀ 的一个邻域内对全部标记 k 有同一有界原像常数 L。可用于每个固定坐标紧小片，未给实际满射时不能调用来产生满射。若需要光滑右逆，另用 FreeGramRightInverse.lean 19–24、52–59 的实际单射框架公式和光滑性。

各片同时有满秩的 G 组后，P04.02.b 只负责各组坏秩型的余维。P04.02.c 才在同一参数球排除坏像并再次排除先前坏 K，取一个 θ*，使每个标记在其组中至少有一个成功。紧性取极小计入脉冲闭段的端点。在用光滑分层或 Sard 处理带端点参数的投影时，须确认使用内区和两个端点层，或在共同开邻域延拓该模型及其真实切向。这里没有要求整个标记空间使用一组全局框架或同一组被选标签，常数也可以依赖当前 n 与固定几何。

## 实现图继承的量

TeX 1936 将 held/残余分解与实现图比较分开。2196–2216 的 H7 包括指定有限阶的正阶 native 导数及有限左乘子误差。2218–2241、2249–2265 先固定模型普通窗、Schur、Gaussian、读数变化和弱速度的严格余量，再使实现误差占这些余量的一部分。2382–2425 从原低数据 L（含实际材料方向的形状导数）、同一极分解框架与普通枢轴重算物理读数。2428–2441 连同原两端点保留中间全窗的 ratio 导数下界。沿此顺序，后续每个 h 不必重跑 1941 的选举。若另要证明安装后映射对原旋转参数的微分仍满射，须另在同一参数坐标验证 ‖(T−T₀)R₀‖<1，才有右逆 R₀[I+(T−T₀)R₀]⁻¹。H7 的 native 导数界本身没有声明这类参数偏导估计。

## 可逐字读取的原件

以下均在本目录 primary-sources-proof 内，保持仓库原相对路径。globalEmbedding 文件另加 globalEmbedding/ 前缀。

- globalEmbedding/src/Foundations/GlobalEmbedding/Paper/FreeGramRightInverse.lean，19–24、52–59。真正框架的右逆与光滑性。
- CriticalEmbedding/SignedPencils/P03/WeakNormalFamily.lean，29–43、46–79。共同弱读数与全法向族。
- CriticalEmbedding/ThirdBatch06/ContractionCoordinates.lean，30–34、69–75。四张实表的规定与真实收缩。
- CriticalEmbedding/ThirdBatch06/CubicWitness.lean，25–28。给非零泛函的加权评分满射，算子方向与 1941 不同。这两文件第 13 行均声明 ThirdBatch06；前者另外导入 NewBatch06.PhysicalCompatibilityForms。
- CriticalEmbedding/Stress/LocalSphereSpan.lean，142–154。局部有限球参数与切向读数。
- CriticalEmbedding/Stress/ReferenceNormalSphereSpray.lean，68–73。截断为一处的实际法向切向实现。
- CriticalEmbedding/Stress/SphereEvaluation.lean，131–136。四槽球上两个独立向量的联合读数。
- CriticalEmbedding/Stress/FourHarmonicReadings.lean，100–108。能量坐标下的值、速度及二者独立。
- CriticalEmbedding/Stress/QuantitativeKernelSurjectivity.lean，55–60。紧标记族取共同参数邻域。

首个待原 owner 装配的是由同一选举的真实标记、C、活动标签和右对给出的两个满秩结论，再把联合右逆实现为原场的微分。上述源码不另需一个独立假定的、对所有 h 或 n 的联合 Gram 谱底。本票不新增节点。
