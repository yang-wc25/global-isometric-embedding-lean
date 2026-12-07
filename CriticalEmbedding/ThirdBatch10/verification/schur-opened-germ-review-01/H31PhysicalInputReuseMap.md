# H31 接到同一实际装波所需的四个输入

固定 H31 为 `NewBatch06/FixedMaterialDivisorReserve.lean`（`8e3ca2629cd3ee5de2ea1b461309b290dc1a91f9`）。以下行号以本地再读的规范原文为准，项目相邻源取 `c382e4133f47e50e951649c811bef111e44eb7a6`。22 份保留原件已按清单复核 105312 字节，另核读 `MovingMaterialReadings` 与 `ConjugateInertia`。全文检查的是这组指定来源，未检查未发表的私稿或运行 Lean。

**一、右参考二面。** 在同一材料点令 K=ker Bhat、ξ₀ 为已选真实高点，M₀=normedMixedStressPencil j Bhat ξ₀，L₀=Riesz_K⁻¹∘M₀。`Foundations/Phase1/WeightedPhysicalReading.lean` 34–54（`4cc1b2894d95a495adfc2bb0dfd855fe1091189c`）给 M₀ 的实际类型与 `mem_normedMixedStressPencil_ker_iff`；Riesz 逆单射。故只需对 i=0,1 交付 ∀q∈K，mixedStressCovector j ξ₀ (r₀ i) q=0，或从这个实际核中选两向量后直接取其底层 r₀。H31:26、33–37 只给 r₀ 与中央胚。两向量的实线性无关可由 H31:38–65 的正读数推出：若共实直线，则两张复表分别为同一个复标量乘实表，Gram 在任意实列上的实对角为零，矛盾。`ConjugateInertia.lean` 41–42（`e8abf62eb17cc38a776a7bbbfb7e163d4430029e`）给真实定义 physicalRealForm=Re(phaseRowGram) 的矩阵双线性型。高核可比所选二面大；无需声称二者相等。

**二、三个实际左行。** 用 H31:34–35 定义 ℓᵥ=(target.dualBasis.equivFun.symm v)ᶜ∘red，Qᵥ=Riesz_K⁻¹ℓᵥ。`NewBatch06/MixedStressLeftReading.lean` 13–24（`11e511468d21b8ce929d383ec3f74ab3cf31975d`）已给出逐 β 的精确配对及如下等价：ℓᵥ 消 L₀ 的整个像，当且仅当 contractionKernelCovectorEval (j Qᵥ) ξ₀=0。只须在 v=a,c₀,c₁ 交付这三次向量消去。该现成定理的形状目标 N 要求内积；H31 的 N 仅是有限维赋范空间。若物理实例只有后者，改用前条 normedMixedStressPencil_apply 与 K 上的 Riesz 配对、张量对称性得到同一等式。由 `FixedMaterialCentral.lean` 54 起（`33b5bad5f4a12bad065f7395f546d3b1fd1b9144`）和 `PhysicalPairRestriction.lean` 32–47（`95582061c85a68ffdd7bc42492b2d60770e4eae8`）的实际限制公式，H31 的实正性和虚交叉已给三个实际行独立。消去后它们在余核的限制亦独立。若 red 原本就经参考余核投影因子化，消去是投影恒等式；对已指定 red，三次检验已足，无须整个 red 是余核坐标同构。

**三、真实材料一阶导数。** `NewBatch06/MovingMaterialReadings.lean` 18–46（`8c3c6170f2a6428609426477c5e605a0ac6f1933`）在开 O 上输入 m、B:P×V→(S→L N)、Hmetric、ξ,r,Q。m、ξ,r,Q 和度量按声明光滑，B 在 (p,m p) 联合光滑、满射且度量正。其原始 X,F 直接使用 Dₘ(p)=fderiv ℝ (fun x => B(p,x)) (m p)，输出这些表在 O 上光滑。固定实际 p 后可取 H31 的 Bhat=B(p,m p)、Dshape=Dₘ(p)，令等式由取值成立。如果 H31 输入已固定，物理 F 只需在所比较的参数胚内，对每个 i、ν、h 有

`eβ ((Dshape−Dₘ)(e i)(Q_h)) = 0`，其中 `eβ=metricRowCoefficient Hmetric Bhat (mixedStressCovector j ξ β)`，`β=r_ν`。

这是每个参数处有限组有限制的收缩，不能只在中心检验后据以传导导数。`CovectorReading.lean` 26–28、61–70（`6f5d00a3c394b6027aa49473654f7ea372383875`）给 eβ 的定义，并在混合泛函消 K、Bhat 满射及两度量正的情况下给其度量独立性。若物理协向读数以材料应力场的导数定义，`WeightedPhysicalReading.lean` 90–98 已在 B,Q 实际环境可微、B(y)Q(y)=0 成立于邻域、Bhat 满射、正度量与 β 在真核的前提下，将其改写成 eβ(Dₘ(e i)(Q_h))。若物理配方直接取后一个收缩，只须同一 B 与材料偏导。材料偏导保持抽样参数固定。

**四、原标签与 H31 读数。** 在选定正开口曲线上保留同一材料、协向量、Riesz 应力、真右二面、根支与坐标。H31:38–60 已给原始表；68–75 唯一根的局部图将它们组成 U,V；85–98 给 H 的图条件、正定、真有号谱与比值。`PhysicalCompatibilityChart.lean` 22–38（`19fb17a5f292308cfc1b9e41b2c05d693bdc636b`）给实际列组合，`PhysicalGram.lean` 75–81（`3edb960d764b1677df311a55251b1e2071cb6867`）把所选波的 H、U 的加权 Gram 改写为同波 U、V 的 phaseRowGram，条件为 H 对称、HU=V、虚权半正定。故只为谱比及其导数，沿曲线识别两边的同向谱比胚即足；在正实行列式处可核对两个 Gram 标量不变量。若采用可逆实换基且行列式为负，比值取倒数，导数绝对值需另付原比值平方的倒数。要声称是同一波的物理系数，则须原装波定义在这个标签上真用上述列、材料读数与所选支，或给出其真实坐标变换。仅有该处同一核，或中心一点同数值，不给胚同一。

`ThirdBatch08/ACTUAL_SAMPLING_REUSE.md` 20–32、46（`d15f3f76bafc0b49722dfeb8569d4f125203108c`）保留实际装波和源坐标两条识别；原 `SignedPencils/dependencies.json` P04.01.a、P04.03.b（`4fe9af42391069b75c6df61ec550a899a68921a5`）已有物理正规提升及 Schur 子浸没接口，仍将同一两核的实际打开与物理下界交给原所有者。本次已读 Lean 中没有从任意 H31 参数自动得到上述物理代入或某一原标签读数的声明。
