# TB10.N01.C4：同一受限抽样源上的实际谱比律

## 合同与范围

本节点在原 Q02.03 / TB10.N01 子图追加一个匿名消费者，认领 Issue #1 的 7466616542。唯一规范路径是 CriticalEmbedding/ThirdBatch10/SpectralRatioLawCheck.lean，完整无体接口为 interfaces/N01PhysicalLaw.lean.txt。一个 example，零新公共名称，所有辅助步骤只在该证明体内部。

它接收原始两张复列数据表 X,F 的逐项联合可测性，并实际构造全域可测的 raw 谱比。原始谱比沿每条完整闭纵切片的环境导数下界 c>0 是明确的几何输入。H 的对称性、HX=F 和虚部半正定性只须在同一受限积测度 σ 下几乎处处成立。输出为同一 H,X 构造的平方根加权列真实读数 r 的 AEMeasurable r σ，以及原 σ.map r 的 N01 支配界。没有假定这两个结论。

横向 Y 与有限行型使用独立 Type*。Y 无拓扑前提，μ 任意；无需 H 可测、矩阵平方根可微、d>0 或 μ 的 SFinite 实例。导数下界属于 raw 函数，不能从 AE 等式传递导数。若上游给的是实际读数的导数，仍须另付包括闭区间端点在内的同一环境芽。真有号谱支的识别需要上游正行列式；本消费者处理的是已定义的标量函数。

## 复用及公共边界

保留原 REUSE、COORDINATION、DEPENDENCY_GRAPH、claims/与已有本窗 subgraph。现有 lakefile 和 lake-manifest 中的所有固定依赖保持不变；本节点只增加对已固定 Mathlib 模块的显式源码 import，不增加包或变更版本。已有局部临界维、parallelization、globalEmbedding 和 sphere-eversion 等全项目复用盘点沿用原登记，不为此叶重建总账。

两个项目 import 为 B06.PhysicalGram 和已验 N01.SubmersionSlicing。B06 的 GramTransport、GramEigenvaluePair、GramSpectrum、SpectralRatio 均直接复用。Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 的 BorelSpace.Complex 显式提供头参数使用的复可测空间/Borel 实例。这个 726B 模块已完整读回；采用显式 import 是静态设计决定，没有先发生原生报错。

B06 H11 处理正行列式光滑芽，H31 选择并保留同一物理窗。T8-B 与 BC.J1 先给可测标量、原 Q 支配和相应比值识别；T8-E 与新 E.J 处理列变换和 J 三次律。C2 先给可测 u，C3 给单点实际首导数。这些原范围及真实几何窗口、实际抽样、全窗地板、源密度、统一常数保持各自归属。REMAINING_INPUTS 已说明数学路线；这里仅核其一个 literal Gram 消费端，不新建一般公共桥接定理。

## 六个可独立检查的义务

| 节点 | 输入和复用 | 精确输出 |
| --- | --- | --- |
| C4.1 | hX,hF；连续复共轭、有限和、乘减 | 同一 phaseRowGram 的每个复条目联合可测 |
| C4.2 | C4.1；det_fin_two、re/im、sqrt、abs、total div | 原 spectralRatio 定义的全域 raw 代表可测 |
| C4.3 | C4.2、原 hfloor、N01 | 同一 σ 下 raw 代表的推前支配 |
| C4.4 | σ-a.e. hphase、B06 实际 weighted Gram 恒等 | 实际读数 r 与 raw 代表在 σ 下 AE 相等 |
| C4.5 | C4.2/C4.3/C4.4；AEMeasurable.congr、Measure.map_congr | 原头的 AEMeasurable r σ 与 σ.map r 两个结论 |
| C4.6 | C4.5及冻结输入 | 实际 targeted/strict/private full type与公理/default 验收 |

C4.3 与 C4.4 无相互依赖。输出系数准确保留 μ(B) 和 c 的倒数；本头没有 withDensity、图册 Jacobian 或第二次收缩。B07 的 bounded-density 接口可在以后对同一源消费本结论。

## 边界检查与声明强度

全域 raw 读数必须展开 spectralRatio、spectralPlus、spectralMinus。d>0 时成立的平方公式不能用于全域可测性证明：b=1,d=-1 时 total spectralRatio=1，而分母含 sqrt d 的平方式为 0。未受 AE 图约束的外部原始矩阵可以实现这些值。实 total division 可测足以解决这一点，不必假定它全域连续。

空 B、反向或单点 Icc 的受限源为零，包括 μ(B)=∞ 时的 ∞·0=0。单点时原 hfloor 仍是点态真实前件，不能由零测度推得。空行型同样保留；其 raw 读数恒定，所以在非空闭盒上不能满足正导数地板。若 μ(B)=∞，显示的扩展非负实数界仍可排除零体积目标，但未给出有限正体积事件常数。对另一个测度 Q，须另外给 Q 与 σ 的实际关系。

## 阶段门与真实原生状态

本文件与完整头、六叶图、三个角色原始票、固定来源和登记读回先发布 main。root 与原 independent_audit 按最终固定提交各完整读回后，才授权原 proof_development 写唯一匿名体，并授权原 reuse_bridge 构造同一体的私名重演。任何 query 必须可机械逆向恢复规范候选，再剥体恢复此 1271B 头；同时给两个独立 universe 的完整 type、逐参数重应用和实际私名的 #print axioms。

本阶段一初稿形成时原执行器 offline；2026-12-06 23:09 UTC 同一工作区恢复可读。原 35669 终态仍 UNKNOWN：8601B 收据仍为等待双锁、commands=[]，空输入查询返回 Unknown process id。root 与两个原角色实际重读原收据、日志、38 冻结输入、10 个包版本和原锁元数据；当前 PID 命名空间观察不能证明全宿主机无原进程。root 先完整保存 47 件原物，再用新标签 02 和同一原 runner、同两把锁做一次串行重试。02 于 23:22:30 UTC 实际取得双锁；23:22:31 第一条缓存命令真实 exit 255，原始 84B 日志为无法执行 cache 程序，后十条未运行，38 输入前后相同。02 已独立归档 43 件；这个基础设施失败不改变 01 的 UNKNOWN，也不是候选 Lean 证明失败。完整原文和观察时刻在 restoration-observation.json；其 PRE 票为较早 14 文件审核的历史记录。

J6d/J6e/C2 的原候选和 C3 仍须在缺失缓存的来源与恢复方式核清后按既有串行次序验证，不改旧收据或冻结输入。下列 C4 命令仍只是未提交计划，当前 C4 执行次数为零：

1. lake build CriticalEmbedding.ThirdBatch10.SpectralRatioLawCheck
2. lake env lean -j 1 -DwarningAsError=true CriticalEmbedding/ThirdBatch10/SpectralRatioLawCheck.lean
3. 对 notes/audit/SpectralRatioLawNativeVerification.lean 执行相同严格 Lean 验证，打印实际 private 证明的完整类型和公理，并验证冻结类型的独立匿名重应用。
4. lake build。单独注明默认入口只检查 Foundations.Target 命题定义。

每条命令须保存真实完整输出、开始/结束、退出码及输入前后身份。任何非零即停该次验证；不得填造后续成功。严格类型不允许省略，实际公理仅准标准 Lean 公理。当前没有 C4 原生验收，精确 Theorem 1 及其全依赖合龙仍 OPEN。

## 完整冻结接口

```lean
import CriticalEmbedding.NewBatch06.PhysicalGram
import CriticalEmbedding.ThirdBatch10.SubmersionSlicing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

open MeasureTheory Set
open scoped ComplexOrder ENNReal
open CriticalEmbedding.NewBatch06

namespace CriticalEmbedding.ThirdBatch10

example {Y : Type*} {ι : Type*} [MeasurableSpace Y] [Fintype ι] [DecidableEq ι]
    (μ : Measure Y) {B : Set Y} (hB : MeasurableSet B) {lo hi c : ℝ} (hc : 0 < c)
    (X F : Y × ℝ → Matrix ι (Fin 2) ℂ) (H : Y × ℝ → Matrix ι ι ℂ)
    (hX : ∀ i j, Measurable (fun z => X z i j))
    (hF : ∀ i j, Measurable (fun z => F z i j))
    (hfloor : ∀ y ∈ B, ∀ t ∈ Icc lo hi, c ≤ |deriv (fun s : ℝ =>
      let T := phaseRowGram (X (y, s)) (F (y, s))
      spectralRatio (T 0 1).im T.det.re) t|) :
    let σ := (μ.prod volume).restrict (B ×ˢ Icc lo hi)
    let Z := fun z => sqrtWeightedColumns (phaseImaginaryWeight (H z)) (X z)
    let r := fun z => spectralRatio (gramCross (Z z)) (gramDet (Z z))
    (∀ᵐ z ∂σ, (H z).transpose = H z ∧ H z * X z = F z ∧
      (phaseImaginaryWeight (H z)).PosSemidef) →
      AEMeasurable r σ ∧ σ.map r ≤ (μ B * (ENNReal.ofReal c)⁻¹) • volume

end CriticalEmbedding.ThirdBatch10
```
