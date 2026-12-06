# H7 的先后尺度与现有 Lean 入口

固定数学稿 60a95780c6dbbfca98a43b67b6837965cf17ff1d 的 H7 与 2249–2264 行。下文用 τ>0 表示最终指定的误差份额，论文早先选定的 ε 与 J 已经固定。原项目 d168aac7 树中去除日志及验证快照后的 1335 个 Lean 文件均已在本地逐 blob 对齐，其中 Installation 150、Convergence 58、Endpoint 28。另扫本窗 ThirdBatch07 与 globalEmbedding 固定 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b 的 3782 个 Lean 路径。对这些生产源按数学式、量词和原稿位置查重，未发现单一公开入口包含先选 C、后收任意晚价、最后同时压实际旧形状/幅度/宽比的次序。该数值尾步可以作为原 Installation 消费者内的实数算术，无须一个额外公开定理。

## 现成接口能覆盖的环节

- `GlobalEmbedding.Initialization.initialization_error_scale_eventually_small` 在同一固定 A 与 τ 后同时选两个频率下界，适用于 A(K⁻¹+K/T)。单独应用于**已预购**的 K₀ 可以得到第一项：用 (A,ε)=(K₀,τ/2)，K=C≥max(1,K₀′)，T=R₀′C，可得 K₀/C²≤K₀/C≤K₀(C⁻¹+C/T)<τ/2。其量词未允许将该次调用的 A 更新成随所选 C 而变的后价。第二次选择用下面的 min 直接完成。
- `CriticalEmbedding.Installation.UniformMargins.finiteWindowReserve_of_drift` 输入固定的紧 guard 与开 host 中的严格测试，以及已经给定的漂移 Lipschitz 价，产生共同的正储备。结论要求实际 installed 与 guard 的距离界、实际后续 moving 与 installed 的漂移界。它可选严格容许量，应用时必须另外从同一场的 H7 估计导出这些距离。有限个不同正阈值取共同下界，可直接用它的证明和 SlowRadius 已用的 `(Set.finite_range r).isCompact.exists_forall_le'`，或用有限非负价的求和倒数控制显式各项。
- `CriticalEmbedding.Installation.exists_finite_coupled_initial_shape_radius` 在固定同一初始浸入、其有限紧图、正 A、正容差及 J 后，给 rmax，使每个 0<r≤rmax、每个 0<τ′≤1、每个 j≤J 的**实际**初始原生投影 Hessian 在 rτ′ 宽、Aτ′ 幅度下归一后受控。可在选后缀比、A之后以 δ₁P₁² 作容差取得 e₀。后续层的旧形状偏差还须用真实 H6 同史递推传播。
- `CriticalEmbedding.Installation.exists_finite_native_slow_radius` 在**选定**图上的同一光滑 F、真实物理张量 R、紧块、μ、容差及 J 后，以正绝对半径同时压除 μ 的 ≥2 阶位置导数与除 μ² 的 ≥1 阶张量导数。它保留真实全函数和归一化，其绝对半径不改变已经固定的 s/rprev，也不压终端非零频的原生角导。
- `CriticalEmbedding.Installation.ActualMetricHistory.normalized_native_residual_all_jets` 对真实有限映射历史、同一目标 g、物理 slow debit H 和正 slope 给出每阶原生**等式**。其中旧阶段误差以 (slope i/μ)² 计，源自真实相邻两图的 Gram 增量。要用为界还需证明这些同史阶段误差在该函数/邻域的真实预算。所配套的 `normalized_original_residual` 是原物理两槽上的同一望远镜恒等式。
- `CriticalEmbedding.Convergence.exists_block_budget_threshold` 是后续无限修正块的入口配额，固定 C 后压单一 x 的几何级数商。其真实幂与目标量均不同。原 `Installation.RadiusReserve.exists_radius_for_full_row` 对给定 B、a、R、ε 选择单一 C³ 小扰动半径，控制同一场的 full C¹ divided row，不能补高阶全部 H7。同理 `GlobalEmbedding.Offline.exists_hierarchical_good_phase_weights` 控制已选好共变方向的有限加权相位；`Convergence.Scales.operation_scale_margins` 针对 blockExponent 迭代。

## 无额外包装的数值选取

设实际预购的非负价 K₀ 覆盖所有要归入 C⁻² 的项。取 C≥1+2K₀/τ，于是 K₀/C²≤K₀/C<τ/2，K₀=0 同样严格成立。若同时要付 TeX 的左乘子比较 L/C，其 L 也预购，可一并取 C≥1+2(K₀+L)/τ，得到两项和 <τ/2。也可与其他预先给定的 C 下界取 max。到此之后才读入有限的、依赖 C 的非负原始价格。把各个实际余项所需非负常数之和上界记为 A_C，其中也可包含依赖已经固定的 J 和论文 ε 的系数。

取共同正阈值 δ≤min(1, τ/(8(1+A_C)), δ_amp, δ_col, δ_other)，无额外阈值时取 1。若实际 0≤e_old,t,μ≤δ，则 A_C(e_old+t+μ)≤3A_Cδ≤3τ/8，总和 <τ。此计算在有限集为空与所有价格为零时也适用。若一批图有同一模型从而有统一 K₀、A_C，可以全体共选，否则必须先对有限张 valid charts 同价求和或取最大。这里的存在量词是对任意**稍后已付的有限价格**选 δ，价格必须在仍将缩小的幅度/比率和仍要平移的中心之前统一取得。

## 在同一真实 packet 上使用

1. R11 的 private 检查展示了可复用的 public 构造。给定同一 signed table，预购各终端相位 φ 与有限频率、固定紧物理窗口、所有实际慢系数的值价 V、J+1；再取得 R11 的 B_j，固定 B₀=Σ B_j 与 K₀ 的强 Gram 贡献 2^(3J)B₀²。零阶值价必须辅以终端纯角各阶预算，后选 s 不能压纯角导；R11 的固定周期包支付该项。选定 C 后，原 owner 给同一实际 q 的 J+1 原宽正阶 Q_ji(C)、真实旧单位列的 Qcol_j(C)。共同取 δ_amp,col=(1+Σ_jΣ_iQ_ji+Σ_j Qcol_j)⁻¹。在 r_ji≥rprev 情况下 s/rprev≤δ 控制各 s/r_ji，其他可比常数须另取 min。真实 b_j 的有限谐波表达需要在 O 或 S 每点邻域成立。外部不能 import 私有 R11/R12 作公名，复用 `exists_native_periodic_profile_jet_bound`、`NativeCircleJets.previous_width_positiveJets`、`JetBudget.smul`、有限求和及公开 Q2。
2. R9 在同一 pos、same-old、真实 oldMixed 与 fast 上给一项 JetBudget。写 H=2^J、H₁=2^(J+1)，它的晚 t 系数为 H³(3Am Dp+2B₀B₁+B₁²)+ΛW²，晚 μ 系数为 H(2H₁(Am+Dp/2)Lt+Lt²)。把这些有真实材料与列预算作证的数加入 A_C。R10 的匿名消费针对真实 μ²tangent 两序混合项减去同一 fast 两序混合项，已付 C^J 旧一阶与三材料包才可加晚价 H₁₀ A_old ΣMPR 到 t 系数。R9 余下的 old/main、old/strong 以及保留的 fast mean 与 elected table 识别，仍依赖同 old、同 transport、同 phase 及缓冲正交/法性。用 R12 重新界定强 Gram 时须在底层分项重组；不能在 R9 黑盒头的总价上擅自替换被加项又重复计费。
3. 对实际层级取 P_i=∏_{j>i}t_j、μ=μ_iP_i，反向取 0<t_i≤δ₁P_i²（δ₁≤1），再取 e₀≤δ₁P₁²。若 0<A≤1 则 μ_j≤t_j，逐 i 得 P_i⁻²(e₀+Σ_{j≤i}(t_j+μ_j))≤(1+2i)δ₁。在有限层数及真实 H6 传播常数固定后，可使该已传播的实际 e_old 满足所需 δ。选择更小 A 或 r₀ 遵循 2251–2264 行的次序。后缀权是 `ActualMetricHistory` 中 (slope i/μ)² 的物理来源。不能把 e_old 当成一个脱离真实历史的标量任意设为零。
4. 完整 H7 还包括除均值后的整 Gram、真实投影的终端形状及其模型差。需在全 O 的票据上识别同一 old、映射与保留 leading 模型，分别给出它们的预购与随后统一的真实常数。响应半径/原生低阶严格裕度的有限修正算子也须统一于后来 C、r_i、μ_i。这几步不由数值选取或 R9/R10/R11 的条件结论推出。

## 核过的现成头与直接模块依赖

以下为固定源的完整定理头。所有类型、名称空间前置变量及直接 imports 依各文件。文中的 R9/R10/R11/R12 均为已冻结的候选，不提高其原生验收状态。

### src/Initialization/Initialization/Assembly/ParameterThresholds.lean

Git 2af6f78f3f3498b1ebcd917d5696127acb2cca09. Direct module imports Mathlib.Tactic.

L14.

```lean
theorem initialization_error_scale_eventually_small (A ε : ℝ)
    (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ K₀ R₀ : ℝ, 1 ≤ K₀ ∧ 1 ≤ R₀ ∧
      ∀ K T : ℝ, K₀ ≤ K → R₀ * K ≤ T →
        1 ≤ K ∧ K ≤ T ∧ 0 < T ∧ A * (K⁻¹ + K / T) < ε
```


### CriticalEmbedding/Installation/UniformMargins.lean

Git 7d8ee88370eb268351262a23f4637fdd74438130. Direct module imports CriticalEmbedding.Stress.Phase1.TopologyChecks, Mathlib.Topology.MetricSpace.Thickening.

L89.

```lean
theorem finiteWindowReserve_of_drift {ι : Type w} [Finite ι] {X : ι → Type u} {K : ι → Type v}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, TopologicalSpace (K i)]
    [∀ i, CompactSpace (K i)] (windows : ∀ i, Window (X i) (K i))
    (C : ℝ) (hC : 0 < C) :
    ∃ m > 0, ∃ η > 0, ∃ ρ > 0, ρ ≤ 1 ∧ ∀ i, ∀ x ∈ (windows i).guard,
      ∀ installed : X i, dist installed x ≤ η → ∀ moving : X i,
      ∀ size : ℝ, size ≤ ρ → dist moving installed ≤ C * size →
        moving ∈ (windows i).host ∧ ∀ k : K i, m < (windows i).reading (moving, k)
```


### CriticalEmbedding/Installation/InitialShapeScale.lean

Git 893c7eaf82152981a154dbb63793e9bba96dc542. Direct module imports CriticalEmbedding.Installation.InitialShapeRadius.

L45.

```lean
theorem exists_finite_coupled_initial_shape_radius {ι : Type*} [Finite ι]
    (F : M → E N) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E N) F x))
    (e : ι → OpenPartialHomeomorph M (E n))
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (K : ι → Set (E n)) (hK : ∀ i, IsCompact (K i)) (hKe : ∀ i, K i ⊆ (e i).target)
    (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) (J : ℕ) :
    ∃ rmax > (0 : ℝ), ∀ r : ℝ, ∀ hr : 0 < r, r ≤ rmax →
      ∀ τ : ℝ, ∀ hτ : 0 < τ, τ ≤ 1 → ∀ i (c y : E n), c + (r*τ) • y ∈ K i →
      ∀ j ≤ J,
        let s : {v : ℝ // 0 < v} := ⟨r*τ, mul_pos hr hτ⟩
        ‖iteratedFDeriv ℝ j (nativeSecondFormArray
          (nativePosition (F ∘ ((e i).symm : E n → M)) c s)) y‖ / (A*τ) ≤ ε
```


### CriticalEmbedding/Installation/SlowRadius.lean

Git 494d779ee883bc285db9ae3d899c67bb51f74345. Direct module imports CriticalEmbedding.Installation.NativeJets.

L85.

```lean
theorem exists_finite_native_slow_radius {ι : Type*} [Finite ι]
    (F : M → E N) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
    (e : ι → OpenPartialHomeomorph M (E n))
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (R : ι → E n → W) (hR : ∀ i, ContDiffOn ℝ ∞ (R i) (e i).target)
    (K : ι → Set (E n)) (hK : ∀ i, IsCompact (K i)) (hKe : ∀ i, K i ⊆ (e i).target)
    (μ ε : ℝ) (hμ : 0 < μ) (hε : 0 < ε) (J : ℕ) :
    ∃ s₀ > (0 : ℝ), ∀ i, ∀ (s : {a : ℝ // 0 < a}), (s : ℝ) ≤ s₀ →
      ∀ (c y : E n), c + (s : ℝ) • y ∈ K i →
        (∀ k, 2 ≤ k → k ≤ J →
          ‖iteratedFDeriv ℝ k (nativePosition (F ∘ ((e i).symm : E n → M)) c s) y‖ / μ ≤ ε) ∧
        (∀ j, 1 ≤ j → j ≤ J →
          ‖iteratedFDeriv ℝ j (fun z => (μ ^ 2)⁻¹ • R i (c + (s : ℝ) • z)) y‖ ≤ ε)
```


### CriticalEmbedding/Installation/ActualMetricHistory.lean

Git 5574632c331f76a01febb447eae7cb8ef551b2dc. Direct module imports CriticalEmbedding.Installation.NativeResidual, CriticalEmbedding.Installation.NormalStrain, CriticalEmbedding.Foundations.Phase1.TensorInterfaces, CriticalEmbedding.Reference.InterfaceDraft.

L61.

```lean
theorem normalized_original_residual
    (g : Reference.Draft.Metric n M) (F : ℕ → M → E (criticalDim n))
    (H : ℕ → Phase1.CovariantTwoTensorField n M) (slope : ℕ → ℝ)
    (m : ℕ) (μ : ℝ) (hμ : 0 < μ) (hs : ∀ i < m, 0 < slope i)
    (x : M) (v w : TangentSpace 𝓘(ℝ, E n) x) :
    originalResidual g (F m) x v w / μ^2 =
      (originalResidual g (F 0) x v w - ∑ i ∈ Finset.range m, H i x v w) / μ^2 -
        ∑ i ∈ Finset.range m, (slope i / μ)^2 * stageError F H slope i x v w
```

L113.

```lean
theorem normalized_native_residual_all_jets
    (g : Reference.Draft.Metric n M) (F : ℕ → M → E (criticalDim n))
    (H : ℕ → Phase1.CovariantTwoTensorField n M) (slope : ℕ → ℝ)
    (m : ℕ) (μ : ℝ) (hμ : 0 < μ) (hs : ∀ i < m, 0 < slope i)
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (F m))
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (y : E n)
    (hy : c + (s : ℝ) • y ∈ e.target) (v w : E n) (j : ℕ) :
    let D := fun z : E n =>
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) z).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
    let L := fun q : E n =>
      let z := c + (s : ℝ) • q
      let DF := fderiv ℝ (nativePosition (F m ∘ (e.symm : E n → M)) c s) q
      (g.inner (e.symm z) (D z v) (D z w) - inner ℝ (DF v) (DF w)) / μ^2
    let R := fun q : E n =>
      let z := c + (s : ℝ) • q
      (originalResidual g (F 0) (e.symm z) (D z v) (D z w) -
        ∑ i ∈ Finset.range m, H i (e.symm z) (D z v) (D z w)) / μ^2 -
      ∑ i ∈ Finset.range m, (slope i / μ)^2 *
        stageError F H slope i (e.symm z) (D z v) (D z w)
    iteratedFDeriv ℝ j L y = iteratedFDeriv ℝ j R y
```


### CriticalEmbedding/Installation/RadiusReserve.lean

Git 926bdadcb35235fe00c550d66c6708617d876fbd. Direct module imports CriticalEmbedding.Installation.ShapeResponse.

L25.

```lean
theorem exists_radius_for_full_row (m : ℕ) (B a R ε : ℝ)
    (ha : 0 < a) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ r > 0, r ≤ 1 ∧ r ≤ a / 6 ∧
    ∀ (f u : E → F) (Ω : Set E), IsOpen Ω →
      ContDiffOn ℝ 3 f Ω → ContDiffOn ℝ 3 u Ω → ∀ x ∈ Ω,
      fderiv ℝ f x ∈ firstJets B a → ∀ μ : ℝ, 0 < μ → μ ≤ 1 →
      ‖iteratedFDeriv ℝ 2 f x‖ ≤ R → ‖iteratedFDeriv ℝ 3 f x‖ ≤ R →
      ‖fderiv ℝ u x‖ ≤ r → ‖iteratedFDeriv ℝ 2 u x‖ ≤ r → ‖iteratedFDeriv ℝ 3 u x‖ ≤ r →
      ∀ (ν : Fin m → E → F) (A : Fin m → E → ℝ),
      (∀ i, DifferentiableAt ℝ (ν i) x ∧ DifferentiableAt ℝ (A i) x ∧
        (∀ᶠ y in 𝓝 x, ν i y ∈ firstJetNormal (fderiv ℝ f y)) ∧
        ‖ν i x‖ ≤ R ∧ ‖fderiv ℝ (ν i) x‖ ≤ R ∧ ‖A i x‖ ≤ R ∧ ‖fderiv ℝ (A i) x‖ ≤ R) →
      ∀ v w : E, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      let row := fun y => ∑ i, A i y * dividedEntry f u μ (ν i) v w y
      DifferentiableAt ℝ row x ∧ firstNorm row x < ε
```


### CriticalEmbedding/Convergence/BlockSchedule.lean

Git 7bfc1a74f1c1debaf5613f479224df45b0c175c9. Direct module imports CriticalEmbedding.Convergence.Scales, CriticalEmbedding.Convergence.Checks.BlockControl, CriticalEmbedding.Convergence.Checks.BlockBudget, Mathlib.Algebra.BigOperators.Intervals, Mathlib.Analysis.SpecialFunctions.Pow.Continuity, GlobalEmbedding.Offline.FiniteBlockSchedule.

L125.

```lean
theorem exists_block_budget_threshold (C : ℝ) {quota : ℝ} (hq : 0 < quota) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ x : ℝ, 0 < x → x ≤ t →
      C * x ^ (1/3 : ℝ) / (1 - x ^ ((1/3 : ℝ) * (65/32 - 1))) ≤ quota
```

