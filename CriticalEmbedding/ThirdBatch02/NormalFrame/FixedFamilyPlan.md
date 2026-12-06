# C02-HF，预定相位菜单的真实 H1 单槽更新

固定稿 TeX 257–288。完整源前导、命名空间和唯一公头见 `FixedFamilyDeclaration.txt`，2730 bytes，SHA256 `c8409906b53811b3b307dbf96a189b19fd6618ce2f0b4594a44a490b3d20a9b1`。结论对已定有限图、角色索引及物理相位成立，材料图包含于所选坐标外球。每次输入当前 P 时在原 K 个窗口上取得实际法向二列，取得一个正的内积下界，再允许任意一组全幅幅度、任意误差。对同次 P 的所有独立单槽更新有共同的频率下限。下次递归如输入不同 P，可在同一菜单重新调用，频率阈值和法向列可变。

## 最小依赖图

| 节点 | 精确本地来源、入口、Git blob | 用途 |
|---|---|---|
| HF1 | `CriticalEmbedding/ThirdBatch02/NormalFrame/Chart.lean`, `exists_smooth_normal_pair_on_fixed_chart_ball`, `c302194a580cef54f7c3abd9e059a6133aae4599` | 每个固定图的两列取 bᵢⱼ∘eᵢ，给实际图上光滑性与真实法空间成员。MN 当前在原生队列；它依赖的 NP 本轮 blob `45a477cbf40b0c03b5ab9b401f7a07c46900538c`。 |
| HF2 | `CriticalEmbedding/Reference/MetricReserve.lean:394`, `Reference.exists_uniform_immersion_gram_lower`, `81ee08351a824f6ddd8560ce6438ad4c61de2ab9` | 原独立 g 与同一输入 P 产生 β>0，所有切向量都有 βg≤γ(P)。它导入的 `CriticalEmbedding/Reference/InterfaceDraft.lean` blob `f87322759b8bb5121523bdc574a8dde7fd214a33` 指定 `Draft.Metric`。 |
| HF3 | `CriticalEmbedding/Reference/PrimitiveMetricIdentity.lean:32,426`, `primitiveCorrection`、`eventually_primitiveCorrection_of_compact_support`, `38ab39f6c58e7a02de7342bac4ec3dc55bff11a5` | 用 HF1 得到的同一列形成实际 Z，再取 HF2 定出的 min(τ,β/2) 作为频率预算，得到 P+Z 光滑及所有位置、切向、度量误差。 |
| HF4 | `GlobalEmbedding/Paper/InducedMetric.lean:40,53`, `inducedMetric`、`inducedMetric_apply`, `e400be1d6a55ae45ca2fcb341842f470d1cb16c5`；`Mathlib/Geometry/Manifold/VectorBundle/Riemannian.lean:245,260`, `ContMDiffRiemannianMetric` 及 `toRiemannianMetric`, `b596c8b880a34cc4ac5d15598cf7ceba22f61b2d` | 用原 g 的纤维范数把单位对角误差推至全纤维；由真 Gram 双线性和同一微分的零核判别取得更新后的浸入性。 |
| HF5 | `Mathlib/Order/Filter/Finite.lean:247`, `Filter.eventually_all`, `082a3c0286ce09cae3fddfa7fd3404a44c1bcdb1` | 对 j:Fin N 同步频率；N=0 时成立。 |

顺序为 HF1 与 HF2 独立，二者进入 HF3，然后 HF4、HF5。三个直接 imports 在声明文件列明。GlobalEmbedding 路径均相对固定包的 `src/Foundations`；Mathlib 路径相对固定包根。其他图和字典只向公头提供普通输入，并非 Lean 编译依赖。PD 的相位与幅度头 `../MetricDictionary/OneChartDeclaration.txt` 在提案中保持独立。

## 数学与 API 核对

1. 取所给图的 `U i=(e i).source ∩ (e i) ⁻¹' ball(cᵢ,sᵢ)`。由图在 source 上连续，Uᵢ 开。各 `tsupport (a j) ⊆ U (slot j)`；`(isClosed_tsupport _).isCompact` 给物理 aⱼ 的紧支撑。列在 Uᵢ 上的 `ContMDiffOn.contMDiffAt` 给旧 H1 所需支撑上值。已有 `NormalFrame/ChartChecks.lean` 示例（`408e717892a60e1dbfcae94c448dbf823f8e4a96`）展示 `orthonormal_iff_ite` 产生三条内积；`Submodule.mem_orthogonal` 对 `⟨w,rfl⟩` 给出 `mvfderiv P` 对两列的正交性。`GlobalEmbedding/Paper/NormalSpace.lean` blob `aff5de2978e28c6242b49dc06f9a9988f9b0a9df`。
2. 固定 β，由 HF2 设 κ=β/2。给定幅度和 τ>0 后令 η=min(τ,κ)>0。在物理单位 u 上设 G(v)=γ(P)(v,v)、H(v)=γ(P+Z)(v,v)、p(v)=aⱼ(x)dφⱼ(v)。旧 H1 的双槽误差在 (u,u) 给 H(u)−G(u)−p(u)²>−η，因而 H(u)≥β−κ=κ。这里 `g.inner x u u = ‖u‖^2` 是 `real_inner_self_eq_norm_sq`，在 MetricReserve:42,167 已使用。源切向范数确由公头所给 g 诱导；不把它替成坐标 Euclidean norm。
3. w≠0 时取 R=‖w‖>0、u=R⁻¹•w。`norm_smul`、`inv_mul_cancel₀` 得 ‖u‖=1，`smul_smul` 给 R•u=w。H、g.inner 双线性，故由 κg(u,u)≤H(u) 乘 R² 得 κg(w,w)≤H(w)。旧 `Installation/H1SignedGramWindow.lean:39` 的 `bilinear_error_bound_from_units`（`9a093b4a55c781851a5162ec54f5f0b45d708a39`）含同一标准归一化；本对角步骤只需 `map_smul`、`LinearMap.smul_apply`、`ContinuousLinearMap.smul_apply`，不用导入额外安装图。w=0 的两侧由双线性为零。
4. 用 `(injective_iff_map_eq_zero _).mpr` 检查实际 `mfderiv Q`。若 w≠0 且它映为零，HF4 的 `inducedMetric_apply` 和 `map_zero` 给 H(w)=0，与 κg(w,w)>0 矛盾；后者直接用 `mul_pos hκ (g.pos x w hw)`。误差 η≤τ，保留原物理张量双槽及位置、切向价格。最后用 HF5 于有限 j。同次 Q 可直接作原 owner 的下一 P，不需要旧正常对或对幅度乘额外小标量。

`Installation.exists_h1_primitive_on_fixed_cover`（`CriticalEmbedding/Installation/H1PrimitiveTransport.lean:129`, blob `8b801fef2a0669fa7569f98ad9ad0fdfc82d3fd4`）量化为 P 后选覆盖并缩小有号幅度。HF4 的全幅、先定菜单和正 Gram 下界是本叶额外产生的几何内容。`Convergence/Smoothing/ChartSmoothing.lean:172`（`30ca4ee65303de9cf1db071320867e4a7b631e77`）和 `NewBatch09/Normal/CompactChartBuffer.lean`（`344eea765b90351f1d6e530955af9a8d0ed05dc0`）的覆盖及已有支撑缓冲由上游复用。完整 L44、源码造盖、平方分割与实际顺序递归均在原 owner；此接口没有同时叠加所有 Z 的结论。

## Scope, source pins and validation

Claim: https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7464682843. Future producer `CriticalEmbedding/ThirdBatch02/NormalFrame/FixedFamily.lean`; independent consumer `FixedFamilyChecks.lean`. Only this namespace and these owned paths are added. GlobalEmbedding is pinned at `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`, Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. MN and NP remain native-pending dependencies. This header adds no initial embedding, finite cover or sequential correction existence premise to the final target.

Both source bodies remain absent until fixed-commit full readback of this phase-one packet. Their later independent consumer must use the same output normal columns and same `primitiveCorrection`, including the positive Gram bound and actual differential injectivity. Compile the full statement and actual consumer, run `#print axioms` on the public result and on any private named copy used to audit the anonymous consumer, then the explicit combined Lake target. Record actual failures without promoting the candidate. The existing finite native request and its frozen inputs stay unchanged.
