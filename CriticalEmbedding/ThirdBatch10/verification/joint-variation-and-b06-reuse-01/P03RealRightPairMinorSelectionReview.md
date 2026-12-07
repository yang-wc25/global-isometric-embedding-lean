# 第 1923 行在同一实右对上选择两个子式

固定论文 60a95780c6dbbfca98a43b67b6837965cf17ff1d，目标库 8b71041425718dd95b0fa25608e907258570cabb，globalEmbedding 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b，Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679。以下给原 P03.02.c–d 的单步装配；本次只读源码，未运行 Lean。

## 固定一个实高点

在 TeX 1921–1923 先固定真实测量 C、同一符号片的实点 u、其左实基 Qₐ、真实活动标签及旧读数张成空间 S₀。设 R=ker M(u) 实维 r，取实基 eₖ，并令 L=S₀.mkQ ∘ λᵤ，其中 λᵤ 是此 C,u 的真实弱读数。SignedPencils/Checks/WeakReadingLinear.lean 75、95、119–125 已给线性 λᵤ、在 CQ 上的配对和 ker L 的逐元素刻画。纸面选点避开 dim N_{W′}(u)≥2 的方向集，因而 dim ker L≤1，rank L≥r−1≥2。P03.02.b 的现有切空间叶仍需在该实片证明此避开事实。另由 u 在全右对三次失败集 B 之外，同一 u 的复右核中有一对 z₀,z₁，在 d=2r² 个活动标签 J 上的方块行列式非零。这里必须先固定 u，再取两种见证；两个不同 u 上各有一种见证无从相交。

## 把两个条件写入同一实坐标

1. 令 x=(xνk)∈ℝ^(2r) 参数化 bν(x)=Σₖ xνk eₖ。在多项式环 ℝ[Xνk] 中组矩阵，J 中每个 j 和每行 (a,c,ν) 取
   Mⱼ[a,c,ν]=mⱼ Qₐ(βⱼ,βⱼ) Σₖ Q꜀(eₖ,βⱼ) Xνk。
   定义 p 为整个 d 方块的行列式。若上游子式用未加权活动列，则这里行列式多乘固定非零实数 ∏_{j∈J}mⱼ。实左基可以在取见证前固定；若原见证使用另一复左基，两处左指标按同一个可逆换基分别变换，整个行空间乘以可逆张量块，对同一选列的非零性不变。
2. 要从复见证推出 p≠0，须先证明 eₖ 的复延拓给同一个复右核基，且真实复读数是上述实系数的复双线性延拓。在实 u 的共同坐标中 M(u) 是实矩阵，M(u)(x+iy)=M(u)x+iM(u)y，故所有复核向量都由实核基复线性张成。这一公式需要将源中的实际复 pencil 与该实矩阵的复化对齐。可复用 P02/ComplexifiedGap.lean 26–34 的 complexifyMap_apply，以及 Mathlib/RingTheory/Flat/Equalizer.lean 36、141、152 的 ker_lTensor_eq、tensorKerEquiv 和取值式。双线性读数可用 Mathlib/LinearAlgebra/BilinearForm/TensorProduct.lean 139 的 BilinForm.baseChange_tmul。在固定复对 z 的核基坐标上，以 eval₂Hom (algebraMap ℝ ℂ) z 逐项求值，Mathlib/Algebra/MvPolynomial/Eval.lean 181、185 给常数和变量，Matrix/Determinant/Basic.lean 321 的 RingHom.map_det 给行列式。因此该求值就是真实非零子式，p 若为零将导出矛盾。只需要这个方向，无需预先构造实三次见证。ThirdBatch06/ComplexificationReuse.md 27–55 已区分固定实映射的平坦延拓与识别独立定义的复物理场。
3. rank L≥2 给一对实 b⁰₀,b⁰₁ 使 Lb⁰₀,Lb⁰₁ 独立。在商空间中，把该独立对延成一组基，取对应的两个坐标泛函 ℓ₀,ℓ₁。令 q(x)=det[(ℓᵢL bν(x))ᵢν]，于是 q(x⁰)=1。U={x | q(x)≠0} 是同一整个实核对坐标空间的非空开集。Mathlib/Topology/Algebra/MvPolynomial.lean 28 的 MvPolynomial.continuous_eval 给连续性；在 U 上两列经这个固定二维投影仍独立，所以原商读数独立，原右对亦独立。
4. 直接调用 GlobalEmbedding.Paper.saturation_polynomial_exists_ne_zero_on_open。固定原件 src/Foundations/GlobalEmbedding/Paper/SaturationOpenPolynomial.lean 54–60 要求 [Finite σ]、p : MvPolynomial σ ℝ、p≠0、U : Set (σ→ℝ)、IsOpen U、U.Nonempty，返回 ∃x∈U, eval x p≠0。取 σ=Fin 2 × Fin r。所得同一个 x 同时满足真实活动子式非零与商弱读数独立。然后调用 P03/WeakNormalFamily.lean 29 的 weakReadingFamily_extend 将这一对追加到旧族。这里无须再写实代数稠密定理。

## 以同一个实换基规范化

P03/WeakNormalGram.lean 67、91 对实际法向抬升 eν 要求 ⟪eν,BQ⟫=Q(u,bν) 于所有 Q∈W，由此推出同一全抬升独立及其 Gram 正定。P03/NormalFrameNormalization.lean 22、44 的 reframe 和 exists_normalizing_reframe 按给定实际法向线性读数产生实系数等价 A。若仅已给这两个实际抬升，可在系数空间 ℝ² 上对标准基和线性映射 v↦Σνvνeν 规范化，以所得同一 A 换 b 和 e；真实提升须由原配对及相应唯一性认回。如此归一化的是全物理 Gram。

采用源码的列约定 b′ν=ΣηAην bη。原弱子式矩阵 [ℓᵢLb′ν] 等于 [ℓᵢLbν] A，故 q(x′)=q(x)det A。对 J 的同一三次方块，每个 (a,c) 的两个 ν 行左乘 Aᵗ，p(x′)=(det A)^(r²)p(x)。这直接保留原两张见证子式。Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean 141、206、614 分别给 det_mul、det_transpose、det_blockDiagonal。P03/NormalFrameNormalization.lean 26、36 的 span_reframe、span_reading_reframe 另给原右平面和每个线性读数的张成空间不变。按组使用此同一 A 还保持旧族追加后的联合独立。

## 原负责人需给的输入

源 DAG 中 P01.04.c 负责限制全右对失败集，P03.01.c、P03.02.b–c 负责实际同符号高片上同时避开 A、B、旧左和旧弱坏集，并把复子式与上述实系数坐标相认。此处的已发表开集定理负责已有真实输入后的选择，P03.02.d 的已有定理负责追加与规范化。没有从不同的两个参数见证直接拼成同一对，也无需为这个代数选择再认领公共节点。

本记录所引新增原件均在 primary-sources-proof 下按各自相对路径保存，Mathlib 和 globalEmbedding 各有同名目录前缀。SaturationOpenPolynomial.lean 的 Git 对象为 a7f0237c699e724e6d88b83c388195f71ef68302，WeakReadingLinear.lean 为 45959e1d48f9418bc6d949db23e1d3c029cc710c，NormalFrameNormalization.lean 为 d06ce7d517bb228f9651645316c87b7ef35b00e8。
