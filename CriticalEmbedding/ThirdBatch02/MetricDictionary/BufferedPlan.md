# C02-BD：同一缓冲图上的真实原始张量族

固定TeX249–255。认领Issue #1评论7461527620。此完整头与三步图在Lean证明体之前冻结。路径仅 ThirdBatch02/MetricDictionary/Buffered.lean 与 BufferedChecks.lean；原Reference的全流形图册、当前浸入法向对和有限H1保持原owner。

```lean
theorem exists_buffered_primitive_dictionary
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (U : Set V) (hU : IsOpen U) (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ U)
    (K : Set (V →L[ℝ] V →L[ℝ] ℝ)) (hK : IsCompact K)
    (hsymm : ∀ A ∈ K, ∀ v w, A v w = A w v)
    (hpos : ∀ A ∈ K, ∀ v : V, v ≠ 0 → 0 < A v v) :
    ∃ (N : ℕ) (φ : Fin N → V → ℝ),
      (∀ i, ContDiff ℝ ∞ (φ i) ∧ HasCompactSupport (φ i) ∧ tsupport (φ i) ⊆ U) ∧
      ∀ (T : V → V →L[ℝ] V →L[ℝ] ℝ), ContDiffOn ℝ ∞ T U →
        Set.MapsTo T (tsupport χ) K → ∃ a : Fin N → V → ℝ,
          (∀ i, ContDiff ℝ ∞ (a i) ∧ HasCompactSupport (a i) ∧
            tsupport (a i) ⊆ tsupport χ ∧ ∀ x, |a i x| ≤ 2 * |χ x|) ∧
          ∀ x, (∑ i, (a i x)^2 •
            (fderiv ℝ (φ i) x).smulRight (fderiv ℝ (φ i) x)) = (χ x)^2 • T x
```

1. 从 hcχ、hU、hsχ 调用原 Convergence.Smoothing.exists_buffer_cutoff（ChartSmoothing.lean blob30ca4ee65303de9cf1db071320867e4a7b631e77），真正选择β与开平台。DK产N/α/b。先固定φ_i(x)=β(x)α_i(x)，β的compact support支付相位compact support及support⊂U。
2. 任给仅在U光滑且T(tsupportχ)⊂K的实际T，定义a_i(x)=χ(x)b_i(Tx)。在tsupportχ内用链式微分；外部χ有零germ，因此无须U外T连续。振幅全域光滑、compact、support⊂tsupportχ，且|a_i|≤2|χ|。
3. 平台给φ_i与α_i相同局部函数，故实际fderiv φ_i=α_i。支撑内对同一T(x)调用DK并乘χ²，支撑外两个实际张量都零。φ和N在∀T之前；χ可有符号；空K/空U/χ=0/零维均不增加假设。

仅新公开一个真正存在定理，不给所求β、相位或振幅作前提。DK尚在原生队列；此先图不把它或BD记为已证明。原三个直属：reuse桥接实现本文件，proof负责DK，audit负责实际消费者；根串行原生和远端CAS。主定理仍OPEN。
