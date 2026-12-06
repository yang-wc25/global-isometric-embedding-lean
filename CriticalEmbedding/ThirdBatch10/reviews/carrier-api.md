# N02 阶段一 API 查验

以下声明截自固定 Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 本地源码。保留对应 section 的隐含类型变量；不记录证明项。以下只是定义和声明回读，不是编译结果。

复导数支路采用实基域、复值靶的 HasFDerivAt.cexp；它的 section 假设是 NontriviallyNormedField 𝕜、NormedAlgebra 𝕜 ℂ、NormedSpace 𝕜 E。取 𝕜=ℝ 可用。有限阶在邻域成立可直接作用于有限和的 ContDiffAt，或在原各项上取有限交。

后复合 Complex.ofRealCLM 是实数的等距嵌入，k 阶导数场用 norm_iteratedFDeriv_fderiv 的右侧回到 k+1 阶。函数形式的有限和使用 iteratedFDeriv_fun_sum_apply。乘积消费者 exp_sum、exp_int_mul 位于 Complex namespace，指数为有符号整数，exp_ne_zero 的 x 在其 section 中为显式参数。

**ContDiffAt.eventually** · Analysis/Calculus/ContDiff/Defs.lean，第 1035 行

```lean
protected theorem ContDiffAt.eventually (h : ContDiffAt 𝕜 n f x) (h' : n ≠ ∞) :
    ∀ᶠ y in 𝓝 x, ContDiffAt 𝕜 n f y
```

**ContDiffAt.sum** · Analysis/Calculus/ContDiff/Operations.lean，第 376 行

```lean
theorem ContDiffAt.sum {ι : Type*} {f : ι → E → F} {s : Finset ι} {x : E}
    (h : ∀ i ∈ s, ContDiffAt 𝕜 n (fun x => f i x) x) :
    ContDiffAt 𝕜 n (fun x => ∑ i ∈ s, f i x) x
```

**HasFDerivAt.const_smul** · Analysis/Calculus/FDeriv/Add.lean，第 65 行

```lean
theorem HasFDerivAt.const_smul (h : HasFDerivAt f f' x) (c : R) :
    HasFDerivAt (c • f) (c • f') x
```

**HasFDerivAt.sum** · Analysis/Calculus/FDeriv/Add.lean，第 416 行

```lean
theorem HasFDerivAt.sum (h : ∀ i ∈ u, HasFDerivAt (A i) (A' i) x) :
    HasFDerivAt (∑ i ∈ u, A i) (∑ i ∈ u, A' i) x
```

**fderiv_fun_sum** · Analysis/Calculus/FDeriv/Add.lean，第 450 行

```lean
theorem fderiv_fun_sum (h : ∀ i ∈ u, DifferentiableAt 𝕜 (A i) x) :
    fderiv 𝕜 (fun y => ∑ i ∈ u, A i y) x = ∑ i ∈ u, fderiv 𝕜 (A i) x
```

**HasFDerivAt.cexp** · Analysis/SpecialFunctions/ExpDeriv.lean，第 165 行

```lean
theorem HasFDerivAt.cexp (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun x => Complex.exp (f x)) (Complex.exp (f x) • f') x
```

**Filter.EventuallyEq.iteratedFDeriv** · Analysis/Calculus/ContDiff/FTaylorSeries.lean，第 886 行

```lean
protected theorem Filter.EventuallyEq.iteratedFDeriv
    {f₁ f₂ : E → F} {x : E} (h : f₁ =ᶠ[𝓝 x] f₂) (n : ℕ) :
    iteratedFDeriv 𝕜 n f₁ =ᶠ[𝓝 x] iteratedFDeriv 𝕜 n f₂
```

**norm_iteratedFDeriv_fderiv** · Analysis/Calculus/ContDiff/FTaylorSeries.lean，第 934 行

```lean
theorem norm_iteratedFDeriv_fderiv {n : ℕ} :
    ‖iteratedFDeriv 𝕜 n (fderiv 𝕜 f) x‖ = ‖iteratedFDeriv 𝕜 (n + 1) f x‖
```

**LinearIsometry.norm_iteratedFDeriv_comp_left** · Analysis/Calculus/ContDiff/Basic.lean，第 298 行

```lean
theorem LinearIsometry.norm_iteratedFDeriv_comp_left {f : E → F} (g : F →ₗᵢ[𝕜] G)
    (hf : ContDiffAt 𝕜 n f x) {i : ℕ} (hi : i ≤ n) :
    ‖iteratedFDeriv 𝕜 i (g ∘ f) x‖ = ‖iteratedFDeriv 𝕜 i f x‖
```

**iteratedFDeriv_fun_sum_apply** · Analysis/Calculus/ContDiff/Operations.lean，第 418 行

```lean
theorem iteratedFDeriv_fun_sum_apply {ι : Type*} {f : ι → E → F} {u : Finset ι} {n : ℕ} {x : E}
    (h : ∀ j ∈ u, ContDiffAt 𝕜 n (f j) x) :
    iteratedFDeriv 𝕜 n (fun z ↦ ∑ j ∈ u, f j z) x = ∑ j ∈ u, iteratedFDeriv 𝕜 n (f j) x
```

**iteratedFDeriv_const_smul_apply'** · Analysis/Calculus/ContDiff/Operations.lean，第 675 行

```lean
theorem iteratedFDeriv_const_smul_apply' (hf : ContDiffAt 𝕜 i f x) :
    iteratedFDeriv 𝕜 i (fun x ↦ a • f x) x = a • iteratedFDeriv 𝕜 i f x
```

**ofRealLI** · Analysis/Complex/Basic.lean，第 277 行

```lean
def ofRealLI : ℝ →ₗᵢ[ℝ] ℂ
```

**ofRealCLM** · Analysis/Complex/Basic.lean，第 317 行

```lean
def ofRealCLM : ℝ →L[ℝ] ℂ
```

**exp_sum** · Analysis/Complex/Exponential.lean，第 146 行

```lean
theorem exp_sum {α : Type*} (s : Finset α) (f : α → ℂ) :
    exp (∑ x ∈ s, f x) = ∏ x ∈ s, exp (f x)
```

**exp_int_mul** · Analysis/Complex/Exponential.lean，第 172 行

```lean
theorem exp_int_mul (z : ℂ) (n : ℤ) : Complex.exp (n * z) = Complex.exp z ^ n
```

**exp_ne_zero** · Analysis/Complex/Exponential.lean，第 163 行

```lean
theorem exp_ne_zero : exp x ≠ 0
```

