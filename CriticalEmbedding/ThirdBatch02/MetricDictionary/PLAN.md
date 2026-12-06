# C02-DK — 紧正定类上的一个有限光滑正平方词典

对应固定 TeX 第 241–255 行的矩阵锥部分。下面的协向量只选一次，系数在全部连续双线性型的原生算子范数空间上光滑，从而能与任一取值于此紧类的光滑张量族复合。建议命名空间 `CriticalEmbedding.ThirdBatch02`，打开 `BigOperators ContDiff`。

```lean
theorem exists_smooth_square_dictionary_of_isCompact
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (K : Set (V →L[ℝ] V →L[ℝ] ℝ)) (hK : IsCompact K)
    (hsymm : ∀ A ∈ K, ∀ v w, A v w = A w v)
    (hpos : ∀ A ∈ K, ∀ v : V, v ≠ 0 → 0 < A v v) :
    ∃ (N : ℕ) (α : Fin N → V →L[ℝ] ℝ)
      (b : Fin N → (V →L[ℝ] V →L[ℝ] ℝ) → ℝ),
      (∀ j, α j ≠ 0) ∧
      (∀ j, ContDiff ℝ ∞ (b j)) ∧
      (∀ j A, 0 ≤ b j A ∧ b j A ≤ 2) ∧
      ∀ A ∈ K, (∑ j, (b j A) ^ 2 • (α j).smulRight (α j)) = A
```

1. 逐中心使用 `GlobalEmbedding.Offline.positive_continuous_rank_one_basis`；同一组 ξ、连续线性系数 D 在该中心各分量为 1，且重构任意对称型。用 `coefficient_common_positive_neighborhood`、`dictionary_positive_square_root_amplitudes`，再交上有限个开集 {A | D A i < 2}，得到每个中心的开邻域 U 与同一局部重构。以 `IsCompact.elim_finite_subcover` 取有限中心类型 J。
2. 以 `Option J` 为指标覆盖全部双线性型空间，some j 指定 Uⱼ，none 指定 Kᶜ。对 univ 应用 `SmoothPartitionOfUnity.exists_isSubordinate`。令 S(A) 为全部分量 ρₐ(A)² 之和。每一点都由 `ρ.exists_pos_of_mem` 给出正项。附加片的支撑包含于 Kᶜ，故 K 上 ρ_none=0。
3. 定义 bⱼᵢ(A)=ρ_some(j)(A)√(Dⱼ(A)ᵢ)/√S(A)。在 ρ 的拓扑支撑上局部根函数光滑；`ρ.contMDiff_smul` 给出整个分子的全局光滑性，`contMDiff_iff_contDiff` 转换，分母由 S>0 应用 `ContDiff.sqrt`、`ContDiff.div`。ρⱼ²≤S 及 ρⱼ≥0 给出 ρⱼ/√S≤1；分子非零的点位于 Uⱼ，故 √(Dⱼ(A)ᵢ)≤√2≤2。全部 A 上 b 都在 [0,2]。
4. 固定 A∈K。每个非零权重的块用同一局部重构，零权重的块逐项为零。权重 ρⱼ²/S 之和为 1；`continuousRankOneReconstruct_eq_sum` 与有限和分配律合并。以 `Fintype.equivFin` 将 J × EdgePair(finrank ℝ V+1) 重排为 Fin N。K 为空时可取空覆盖，零维 V 时 EdgePair(1) 自为空。

本叶只产生矩阵锥词典。源流形上的缓冲覆盖、支撑相位、当前浸入的实际法向标架以及 H1 的有限迭代仍由相应原路径连接。

## 认领与执行边界

Issue #1 评论 7461358194；本头及上方四步图在实现前冻结。只在 ThirdBatch02/MetricDictionary/ 新增生产者和消费者，原Reference L44整体、源atlas、support相位、当前浸入法向对和有限H1保持原owner。固定工具链/所有依赖不改，不假设目标有限字典或掩膜先存在；原三个直属，不开新团队/孙代理、定时或分支。当前尚无本叶Lean正文/编译结论。独审已接受617B头与空K/零维/全环境界的数学范围。
