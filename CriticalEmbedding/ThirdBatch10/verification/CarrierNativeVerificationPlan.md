# N02 独立原生查询方案

本方案建立在 899 字节的生产者签名和 1,225 字节的两个消费目标签名之上，适用于阶段一提交完成不可变回读且实现已落盘后。当前只给出类型查询和未来核验办法。N02 尚无本方案的原生执行结果。

在已构建 `CriticalEmbedding.ThirdBatch10.IntegerCarrierChecks` 的同一工作树中，将以下查询交给新的 Lean 进程。两个模型类型使用独立的任意宇宙 u 和 v。给定的是整个常量的类型标注，所有输入、归一化的同一真实场和两项结论都由 Lean 核对。

```lean
import CriticalEmbedding.ThirdBatch10.IntegerCarrierChecks

open scoped BigOperators
universe u v

#check (@CriticalEmbedding.ThirdBatch10.normalized_carrier_fderiv_and_jet_bound :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ι →₀ ℤ) (φ : ι → E → ℝ) (wavelength : ι → ℝ)
    {w : ℝ} (_hw : 0 < w) (_hfast : ∀ l ∈ m.support, w ≤ wavelength l)
    (k : ℕ) (x : E) (_hφ : ∀ l ∈ m.support, ContDiffAt ℝ (k + 1 : ℕ) (φ l) x),
    let a : E → ℂ := fun y => Complex.exp (Complex.I *
      ((∑ l ∈ m.support, (m l : ℝ) * φ l y / wavelength l : ℝ) : ℂ))
    let κ : E → (E →L[ℝ] ℂ) := fun y =>
      (-Complex.I * (w : ℂ) * (a y)⁻¹) • fderiv ℝ a y
    κ x = Complex.ofRealCLM.comp
        (∑ l ∈ m.support, ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) x) ∧
      ‖iteratedFDeriv ℝ k κ x‖ ≤
        ∑ l ∈ m.support, |(m l : ℝ)| * (w / wavelength l) *
          ‖iteratedFDeriv ℝ (k + 1) (φ l) x‖)

#print axioms CriticalEmbedding.ThirdBatch10.normalized_carrier_fderiv_and_jet_bound
```

对两个匿名证明做额外核验时，从最终规范消费源码的精确字节生成临时查询，记录源和查询双摘要。保留原有 imports、命名空间、作用域、私有辅助和两个完整的证明体。仅将两个顶层 `example` 声明引导分别改为临时私有定理名 `integerCarrierProductReplay` 和 `integerCarrierFourReplay`，并在对应作用域打印这两个私有名字的公理。新进程读回二者的完整类型，与冻结的乘积函数等式和 4H 条件逐一对应。如果实际文件使用额外作用域或 module 语法，保留源码结构以重演原始 elaboration。在临时查询中复现已完成证明所需的变换限于声明名字及读出命令。

验收时记录显式目标和默认构建的真实返回码、开始与结束时间、源文件和十个依赖的固定版本，以及每个原始日志的 SHA-256。独立查询的日志应实际打印 N02 和两个匿名证明重演的三份传递公理结果，可接受的每份结果为 `{propext, Classical.choice, Quot.sound}` 的子集。记录 Lake 对每个关键模块给出的 Built 或 Replayed 状态。默认入口仍单独记录为目标命题定义。N01 在发布后基线上的已有增量构建只属于 N01。
