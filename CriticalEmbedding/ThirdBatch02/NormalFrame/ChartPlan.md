# C02-MN: fixed original-chart normal pairs

Phase one only. The exact public statement is frozen before implementation. This extends C02-NP in the existing Reference L44/H1 dependency chain, not the original owner's finite H1 iteration. The production path is NormalFrame/Chart.lean and the anonymous physical H1 consumer path is NormalFrame/ChartChecks.lean, wholly within ThirdBatch02. Existing Reference/Installation modules are read-only inputs.

The first remaining physical interface is the passage from the Euclidean derivative of P composed with the inverse chart to the actual manifold differential of the same P. The chart and its nested balls are fixed by the caller before P. The output explicitly retains b j composed with e, so neither the chart nor the map nor its normal columns can be silently replaced.

# 预定最大图册坐标球上的实际法向二框架

TeX 257–258，紧支撑 H1 单槽的法向输入。建议命名空间 `CriticalEmbedding.ThirdBatch02`，打开 `Set Manifold GlobalEmbedding.Paper` 及 `ContDiff InnerProductSpace`。返回的流形列在结论中逐字为 `b j ∘ e`，使坐标列和物理列保持同一见证。

```lean
theorem exists_smooth_normal_pair_on_fixed_chart_ball
    {E M : Type*} {m : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (c : E) {s r : ℝ} (hs : 0 < s) (hsr : s < r)
    (hball : Metric.ball c r ⊆ e.target)
    (hdim : Module.finrank ℝ E + 2 ≤ m)
    (P : M → EuclideanSpace ℝ (Fin m))
    (hP : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ P)
    (hi : ∀ x, Function.Injective
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) P x)) :
    ∃ b : Fin 2 → E → EuclideanSpace ℝ (Fin m),
      (∀ j, ContDiffOn ℝ ∞ (b j) (Metric.ball c s)) ∧
      (∀ j, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ (b j ∘ e)
        (e.source ∩ e ⁻¹' Metric.ball c s)) ∧
      ∀ x ∈ e.source ∩ e ⁻¹' Metric.ball c s,
        (∀ j, b j (e x) ∈ normalSpace (I := 𝓘(ℝ, E)) P x) ∧
        Orthonormal ℝ (fun j ↦ b j (e x))
```

1. 调用者在 P 之前指定实际 e、c、s、r，只要求外球包含于 e.target。由 `contMDiffOn_symm_of_mem_maximalAtlas he` 得 P∘e.symm 在外球上光滑。已有 `fixed_chart_derivative_injective`（blob `a846fe5f64c2d49e593e20ef4e875db28282a5e8`）和 `normalSpace_eq_fixed_chart_range_orthogonal`（`05bfe95638563821358eb05b92ac1a71d5f8fae7`）的实际头只接受点 y 对应的 extChartAt I y。一般 maximalAtlas e 可为受限或变换后的图，故不能把 e 静默替成某个 extChartAt。
2. 一般 e 共用一条链式等式。由正反图的 `ContMDiffOn.mdifferentiableOn` 取得 e.MDifferentiable；`heDiff.symm.mfderiv_bijective` 给出 z∈e.target 时 D(e.symm)(z) 的双射性。`mvfderiv_comp`、`mvfderiv_eq_fderiv` 给出 D(P∘e.symm)(z)∘fromTangentSpace(z) = mvfderiv(P)(e.symm z)∘mfderiv(e.symm)(z)。两侧的预合成都为双射，故坐标导数与实际 mvfderiv 有同一像，并从 hi 得坐标导数单射。这条等式同时处理两项几何结论；normalSpace 的定义就是上述实际像的正交补。Mathlib `MFDeriv/Atlas.lean` blob `ee96bd21ac23630bf3ff4871463db6b6e61b57c3`，`MFDeriv/NormedSpace.lean` blob `b1ec1dd904929e996fe376f7ebbfcdab40246e57`，固定 `NormalSpace.lean` blob `aff5de2978e28c6242b49dc06f9a9988f9b0a9df`。
3. 以同一 P∘e.symm 调用 C02-NP，取坐标列 b。正向图的 `contMDiffOn_of_mem_maximalAtlas` 与 b 的复合给出物理列在 e.source∩e⁻¹(ball c s) 上的光滑性。对该集合内 x 取 z=e x，以 `e.left_inv` 和上述像等式得到 bⱼ(e x)∈normalSpace P x；正交性直接来自 NP。该集合为开，因而所含紧支撑上的这两个列可逐点交给原 `eventually_primitiveCorrection_of_compact_support`。此节点止于预定原图的法向对。

## Native and reuse boundaries

C02-NP currently has a frozen source candidate in the same existing shared native queue. It is not an accepted theorem yet; MN acceptance depends on its actual successful build. The generic fixed-chart derivative/range statements above are obtained directly from existing Mathlib chain rules and the actual differentiable partial homeomorphism's bijective differential. The older extChartAt-only helpers are recorded as a useful guide, not called at an unsupported arbitrary chart.

The existing original-manifold H1 eventual-frequency theorem is retained in Reference.PrimitiveMetricIdentity (blob 38ab39f6c58e7a02de7342bac4ec3dc55bff11a5). An anonymous downstream consumer will specialize E to the original Euclidean model, pick this same b once, and feed b j composed with e into that theorem for every later independent smooth metric, signed compact amplitude and phase supported in the same prescribed patch. All three physical error estimates must use the same P+Z and the same eventual frequency. No new abstract correction operator, frame input or pre-assumed metric identity is introduced.

No compactness, connectedness, orientation or parallelizability assumption on M is needed for this local chart producer. A supplied chart whose target contains a nonempty ball is a local input, not a replacement for the universal main theorem, including its empty-manifold case. Full atlas construction, global finite-slot iteration, and universal horizontal initial immersion remain with their original owners.

At intake main4cf05a90b5303225678aab59af1731264893980e, all12 root control/pin entries and the original Reference/Installation/Convergence and donor subtrees were unchanged from the previously reviewed snapshot; NewBatch01 advanced independently. The complete Issue sequence through7462258481 contained723 entries and no identical prescribed arbitrary-chart producer. No applicable AGENTS.md or claims folder was added. Refresh main and the ownership guards before publishing with expected_sha and force=false.

Same three original direct agents only. No native worker is added: the current seven-source mainline batch remains frozen; this source will stay outside its captured inputs and will be checked in the next finite batch. No sorry, admit or custom axiom. Actual full types, actual #print axioms and genuine H1 consumption are acceptance requirements; this blueprint is not proof evidence.
