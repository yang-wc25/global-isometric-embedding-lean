# C4 物理谱比同源推前的定点静审

固定项目提交 `29351dba8920dc806f96f2702897a6ad2dbf48f9`。较早的 `verification/candidate-snapshot-01/sources.json` 有 17 项，未收录 C4。以下源与私验实际取自 `CriticalEmbedding/ThirdBatch10/verification/physical-law-candidate-01/`，接口取自 `CriticalEmbedding/ThirdBatch10/interfaces/N01PhysicalLaw.lean.txt`。

| 原件 | 字节 | Git blob | SHA-256 |
|---|---:|---|---|
| SpectralRatioLawCheck.lean.txt | 3724 | `dd83801e315638f1eada17e645973bd14de6bb3d` | `45509bec406a7df2539663cd487fcabde06facc540cce89c82ae00561b07c6be` |
| N01PhysicalLaw.lean.txt | 1271 | `10f3b129059bd1d619712927b8f4243f34ae67e5` | `f0473bac1ae0380b02c8ccf7b9d322c1641cf3d6447639d3d24d36a74cf45188` |
| SpectralRatioLawNativeVerificationV2.lean.txt | 5965 | `bcdb43bea3641b5af51e109f5c8678f4ddd269ca` | `eb379b728dd86db81f6e031fa4c7b02b8e4889849483cda68bd1975edca99351` |

源字节区间 [1234,3687) 是 2453 B 证明体，剥除后逐字恢复冻结头。该证明体在私验 [1265,3718) 原样出现一次。私验另含两个独立宇宙的完整类型检查、匿名逐参数重应用以及对私名 spectralRatioLawReplay 的公理查询。下列原头包含末 LF。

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

## 分步核点

1. **第 31–40 行，每个 Gram 项。** 两表给的是同一积空间上每个复条目的联合可测性。条目 (AᴴC)ᵢⱼ 为行指标 k 上的有限和，单项是 conj(Aₖᵢ)Cₖⱼ。固定 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` 的 `Data/Matrix/Mul.lean:307–308`、`LinearAlgebra/Matrix/ConjTranspose.lean:140–142`、`Mathlib/Basic/Complex/Basic.lean:500–501`（Git `0bd1c511d5e6483c9819496d644820b6d4b0545a`） 给出这一字面展开。`MeasureTheory/Group/Arithmetic.lean:118,825` 由 to_fun、to_additive 生成所用的点乘、有限和可测性接口。反序两项相减，再于左侧乘 (2i)⁻¹；固定 `PhysicalGram.lean:18–19` 和 Arithmetic 第 98–100 行的常数乘次序一致。
2. **第 41–54 行，全域 raw 代表。** `Matrix.det_fin_two`（`LinearAlgebra/Matrix/Determinant/Basic.lean:809`）给 T₀₀T₁₁−T₀₁T₁₀。取 T₀₁ 的虚部、行列式的实部得 b、d。使用总定义的实平方根、绝对值和除法构造 spectralRatio。第三个直接 import 的 `BorelSpace/Complex.lean:8–9,24–28` 提供复数 Borel 结构，又经 `BorelSpace/Basic.lean:603–615` 将零点外连续的取逆推广为全域可测，并给乘法联合可测；Arithmetic 第 419–423、268–271 行给 measurableDiv₂_of_mul_inv 及 fun_div。这正好支付分母可能为 0 的第 54 行。可取 X=I₂、F=iA(e)，其中 A(e) 的两行是 (1,i)、(−i,1+e)。此时 phaseRowGram=A(e)，b=1、d=e。total spectralRatio(1,0)=0，而 e 从正侧趋于零时谱比渐近 4/e。X=I₂ 会迫使 H=F，而 F₀₁=−1、F₁₀=1，故这种样本若有正 σ 质量便不满足 C4 的 AE 对称假设。该例只说明一般 raw 在全域未必连续，不构成 C4 条件结论或论文的反例。
3. **第 55–56 行，原点态地板。** `SubmersionSlicing.lean:72–80`（Git `3cd89cfff3484a29c8370215d146bf67856eca7f`）取 f=raw 和原盒 B×Icc。其切片导数定义展开与第 16–18 行完全一致。hfloor 已覆盖每个 y 和闭区间中每个 t 的环境导数；此处无需 H 的可测性或切片正则性。
4. **第 57–64 行，同一 σ 下的 Gram 身份。** 固定 `PhysicalGram.lean:77–81`（Git `3edb960d764b1677df311a55251b1e2071cb6867`）仅在 hphase 对应点使用转置对称、HX=F 和半正定三项，得 twoColumnGram(Z z)=T z。原项目 `GramTransport.lean:16–23` 用 CFC.sqrt 左乘 X；`GramSpectrum.lean:21,31,33` 把 cross 和 det 定义为同一 ZᴴZ 的 (0,1) 虚部和行列式实部。按这两个定义改写，因此 heq 的方向是物理 r =ᵐ[σ] raw。整个证明不对矩阵平方根求导，也不把几乎处处身份提升为环境芽。
5. **第 65 行，同源 AEM 和推前界。** `MeasureTheory/Measure/MeasureSpaceDef.lean:423,445` 对已测 raw 使用 heq.symm 得 AEMeasurable r σ；`MeasureTheory/Measure/Map.lean:130` 对 heq 本身给 σ.map r=σ.map raw，然后传 N01 的上界。外部权重、新源测度或真实谱支的正行列式另由使用方支付。

## 严格源码余项

逐项对照了第 35、39、42、52 行的 simp 参数。矩阵乘积、共轭转置、star、矩阵标量作用及差、二阶行列式、函数复合与实范数都在各自目标或 using 项出现；例如 `MeasurableSpace/Defs.lean:523–524` 确实输出 Measurable (g ∘ f)，第 52 行的 Function.comp_def 有具体对象。第 64 行 rw 后两边相同。未见可据源码确定的未用战术、弱化前提或错误方向；本票没有候选改字。

空基集、逆序区间及单点区间均给零限制测度，即使 μ(B)=∞。单点时原头仍保留原始切片导数条件。若行型为空，Gram 恒零且 raw 恒零，因此在非空盒上正地板前件不可满足。μ(B)=∞ 的显示上界仍约束 Lebesgue 零集。以上均为云侧固定源码静审，未运行 Lean；实例推断、严格警告与私验实际公理仍待原生输出。
