# K4 phase-one blueprint — closed exceptions for a section over compact manifold marks

K4 is assigned to prove closedness of the parameters having a singular marked zero or two distinct marked zeros of the same section. The derivative acts on the tangent space of the actual mark and takes values in the actual fiber. The only analytic input is joint ambient $C^1$ regularity at each visited parameter and mark. The root, proof author and independent reviewer have reviewed this exact public head and the five proof obligations. This phase-one packet contains zero new Lean declarations and zero native checks. Implementation starts only after registration, publication and complete readback.

## Proposed declaration

The fragment fixes the imports, scopes, type classes, and sole public statement. The implementation file is `SectionRootExceptions.lean`; it will append its proof after the final set expression. `K4Checks.lean` is reserved for independent anonymous consumers and the complete-type and actual axiom queries. The `let` in the conclusion spells out the expression used in the existing B10 equality. Every zero and both witnesses of a double zero use the same parameter value.

```lean
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import CriticalEmbedding.NewBatch10.SectionZeroDerivative
import CriticalEmbedding.ThirdBatch01.ParametricRootSeparation
import CriticalEmbedding.ThirdBatch05.CompactRootExceptions
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.Bilinear

public section

namespace CriticalEmbedding.ThirdBatch05

open Bundle Manifold
open scoped Topology

theorem isClosed_two_or_singular_section_zero_preimage
    {Q P EB B F : Type*} [TopologicalSpace Q]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) 1 B]
    [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : B → Type*} [∀ z, AddCommMonoid (D z)] [∀ z, Module ℝ (D z)]
    [∀ z, TopologicalSpace (D z)] [TopologicalSpace (TotalSpace F D)]
    [FiberBundle F D] [VectorBundle ℝ F D]
    [ContMDiffVectorBundle 1 F D 𝓘(ℝ, EB)]
    (s : (p : P) → (z : B) → D z) (g : Q → P) (hg : Continuous g)
    (hs : ∀ (q : Q) (z : B),
      ContMDiffAt ((𝓘(ℝ, P)).prod 𝓘(ℝ, EB))
        ((𝓘(ℝ, EB)).prod 𝓘(ℝ, F)) 1
        (fun x : P × B => TotalSpace.mk' F x.2 (s x.1 x.2)) (g q, z)) :
    let V (p : P) (z : B) : TangentSpace 𝓘(ℝ, EB) z →L[ℝ] D z :=
      let e := trivializationAt F D z
      (e.symmL ℝ z).comp
        (mvfderiv 𝓘(ℝ, EB) (fun w => (e (TotalSpace.mk' F w (s p w))).2) z)
    IsClosed {q : Q |
      (∃ z : B, s (g q) z = 0 ∧ ¬ Function.Injective (V (g q) z)) ∨
      ∃ a b : B, a ≠ b ∧ s (g q) a = 0 ∧ s (g q) b = 0}
```

## Five proof steps within this declaration

These are proof obligations, with private helpers permissible. The first four produce the hypotheses for the fifth. They do not add inputs to the theorem.

| Step | Construction from the proposed inputs | Pinned declarations to reuse |
|---|---|---|
| 1. Express the same section in a fixed chart and frame | At a fixed mark $z_0$, take its source chart $c$ and one bundle trivialization $e$. Restrict to their common open domain $O$. For $y$ in $c(O)$ use the single expression $f(p,y)=\operatorname{pr}_2(e(c^{-1}y,s(p,c^{-1}y)))$. On this open chart prove $s(p,z)=0$ iff $f(p,c(z))=0$ by fiberwise linear equivalence. At every visited $(g(q),c(z))$, pull back `hs q z` along $(p,y)↦(p,c^{-1}y)$ to obtain the genuine ambient `ContDiffAt ℝ 1 f`. The inverse-chart argument applies at **every** point of $c(O)$. | `Bundle.Trivialization.contMDiffAt_iff`, `continuousLinearEquivAt_apply'`, `contMDiffWithinAt_extChartAt_symm_target`, `extChartAt_target_mem_nhds'`, `ContMDiffAt.prodMap`, `contMDiffAt_iff_contDiffAt`, `modelWithCornersSelf_prod`. |
| 2. Identify the intrinsic derivative at each zero | Restrict the jointly smooth section to the slice $w↦(g(q),w)$. B10 compares the fixed frame $e$ and the canonical frame at each zero $z∈O$. For the fixed-frame slice $t(w)$ and $k(y)=t(c^{-1}y)$, the identity $t=k∘c$ holds on the chart source. At every $z∈O$, differentiate this local equality to obtain $d t_z = D k_{c(z)} ∘ d c_z$, with $D k_{c(z)}=A(q,z)=D_2f(g(q),c(z))$. The source chart differential and the target frame map are invertible there. Deduce injectivity of $V(g(q),z)$ iff injectivity of $A(q,z)$. This comparison must hold also for zeros near $z_0$. The equality of actual-fiber derivatives uses the zero hypothesis. | `NewBatch10.sectionVerticalDerivativeAtZero_eq`, `Bundle.Trivialization.symm_continuousLinearEquivAt_eq'`, `Filter.EventuallyEq.mfderiv_eq`, `mvfderiv_comp`, `mvfderiv_eq_fderiv`, `isInvertible_mfderiv_extChartAt`, and `hasFDerivAt_prodMk_right` for the Euclidean slice. |
| 3. Establish closedness in the product | Write $R=\{(q,z):s(g(q),z)=0\}$ and $S=\{(q,z)∈R:V(g(q),z) \text{ is noninjective}\}$. In the fixed neighborhood, the value of $f$ and the vertical derivative $A$ are continuous on the visited set after composing with $(q,z)↦(g(q),c(z))$. The zero set is relatively closed since the model fiber $F$ is Hausdorff. The injective operators from $EB$ form an open set, so $S$ is relatively closed in $R$ there by Step 2. Local closedness **within each open neighborhood** gives closedness of both relations in $Q×B$. | `ContDiffAt.continuousAt_fderiv`, `ContinuousLinearMap.isOpen_injective`, `ContinuousLinearMap.inr`, continuity of composition with a fixed continuous linear map. Only the fixed chart representative is differentiated. |
| 4. Produce one rectangle of uniqueness | At a regular zero, apply TB01 C1 to $f$ at $(g(q_0),c(z_0))$ using Steps 1 and 2. Shrink its parameter and mark neighborhoods to opens. Pull the first back by $g$ and transport the second by the same $c$ within $O$. At each common parameter, two zeros in that rectangle have equal readings. The chord lower bound gives equal mark coordinates. Injectivity of $c$ on its source gives equality in $B$. | `ThirdBatch01.exists_uniform_vertical_chord_lower`, `PartialEquiv.injOn` for `extChartAt` (or `OpenPartialHomeomorph.injOn` for `chartAt`), continuity of $g$ and the chart on its source. |
| 5. Project along the actual compact mark | Apply K1 to the two closed relations and the common rectangle of Step 4. K1 compares two elements of $B$ itself, so in a projective application the sign representatives of one line count as a single point. | `ThirdBatch05.isClosed_root_exception_parameters`. |

In Step 3 one can equivalently prove the complements open locally, splitting into a nonzero and a regular zero. This avoids putting a Hausdorff condition on the base or total space. The map which chooses the canonical trivialization separately at every mark needs no continuity. The calculation in a single fixed trivialization supplies all local continuity statements.

## Intended application and scope

At fixed slow parameter, take $B=\mathbb T^p×\mathbb P(E_x^*)$ with its own finite-dimensional smooth atlas, and $D_z=L^*\otimes W_{y,\theta}^*$. The coefficient parameter $Q$ is the product of its actual spheres, with the polynomial parameter added in the enlarged case. One can use their natural continuous inclusion $g$ into the ambient real coefficient and polynomial space $P$. The displayed compression is linear in the ambient coefficients and the polynomial variable for fixed mark. Thus the same expression extends off the coefficient spheres. To instantiate K4, the geometric owner must construct that family in the actual target bundle, establish the displayed joint $C^1$ germs, and identify its zeros and intrinsic vertical derivatives with the manuscript's. The open rank condition and the dimension estimates enter the rest of BadCover separately. [Original section equation](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1496-L1515)

The hypothesis is pointwise along $g(Q)×B$ and concerns ambient germs on $P×B$. It requires a single ambient parametrization and section for the displayed head. An arbitrary parameter manifold $Q$ admits a direct use when it has such an expression. If the equation is given only in local parameter charts, apply the head to each open parameter neighborhood equipped with a smooth ambient germ on that chart, then use local closedness in those opens. When the coordinate expression is defined on an open parameter chart for all marks, set it equal to the zero section outside that coordinate open. At its interior the extension agrees locally with the original expression, exactly as required by `hs`. Proof of joint smoothness for the original section in these charts is part of the geometric application. No derivative of $g$ occurs.

The constant-fiber comparison uses $f:P×B→F$ and the mark derivative `mvfderiv 𝓘(ℝ, EB) (fun z => f (g q, z)) z`. It is the trivial-bundle case of the proposed public statement. A proof restricted to that case would additionally require presenting the equation in a fixed target, for instance through a global trivialization or a smooth fiberwise injection together with B10 zero-derivative naturality. The algebraic projective equivalence and the continuous unit lifts already in P02 supply useful topology, while the paper's actual smooth mark and bundle structure still need to be identified at the geometric call site. [Projective descent review](REUSE.md)

The mark model has no boundary. This ensures that a mark chart has open image in $EB$ and TB01 C1 applies there without extending a one-sided derivative. The parameter space $Q$ may have boundary, be empty, or have no manifold structure. At $B=∅$ the exceptional set is empty. Neither $P$ nor $F$ requires finite dimension or completeness, and $Q,B$ have no additional separation, nonemptiness or countability hypotheses. The finite dimensionality used in Steps 3 and 4 belongs to $EB$.

For a direct check that the mark derivative matters, take one parameter, $B=S^1$ and $f(x,y)=(y,(1-x)^2)$. Its unique zero is $(1,0)$. The tangent derivative sends $(0,t)$ to $(t,0)$ and is injective. The ambient derivative sends $(v_1,v_2)$ to $(v_2,0)$ and kills the radial direction. The K2/K3 ambient exceptional set therefore contains that parameter while the intrinsic exceptional set is empty.

## Source evidence and ownership

B10's sole public declaration at `CriticalEmbedding/NewBatch10/SectionZeroDerivative.lean` is `CriticalEmbedding.NewBatch10.sectionVerticalDerivativeAtZero_eq`, blob `7fb2a520115f6e639464caeda1707d614b0155ca`. The theorem concludes equality of the two expanded `e.symmL ∘L mvfderiv` terms at a zero. The proposed `let V` reuses that expression with the canonical frame. Its sibling `mvfderiv_bundleMap_apply_at_section_zero` covers evaluation by a differentiable fiberwise linear map, blob `dc00dfb06226074bd800fb5e0809fce5a28ac2fe`. [B10 derivative](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b6e73956045684e95eb39f74583c9d17338d6565/CriticalEmbedding/NewBatch10/SectionZeroDerivative.lean#L28-L39) · [B10 sibling](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch10/SectionZeroNaturality.lean)

The B10 release `b6e73956045684e95eb39f74583c9d17338d6565` records successful round-2 dependency build, strict producer, strict checks, and final Lake build (four exits of zero). The published receipt is blob `0800f5c367fce3ed6b270a9cb942ef73faf25a85`. The strict producer log is `5ddda346c685988167c4d1c95d7fc7b24bc1b125`, the strict reader log is `74395fd44081f18a15581021fe3ea071e0527e22`, and the reader source is `2f60717ed122fc122f8ee0038968694e21e47a9c`. The receipt reports unchanged inputs, one anonymous consumer, `propext`, `Classical.choice` and `Quot.sound`, and no nonstandard axioms. Issue 7447077686 records the earlier failed first attempt and seven existing warnings in the final Lake build. The receipt and both strict logs were read back at the published commit for this review. [Receipt](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b6e73956045684e95eb39f74583c9d17338d6565/CriticalEmbedding/NewBatch10/verification/section-zero-derivative-2026-12-05/round-2/receipt.json) · [Producer log](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b6e73956045684e95eb39f74583c9d17338d6565/CriticalEmbedding/NewBatch10/verification/section-zero-derivative-2026-12-05/round-2/SectionZeroDerivative-strict.log) · [Owner's release](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7447077686)

The reviewed dependency versions are Lean `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and `globalEmbedding` `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. Through Issue 1 comment `7462428583` (733 comments), TB01.C owns the Euclidean chord and filter collision results. TB03.C2 concerns an affine parameter derivative of marked first-jet readings. B10 owns the frame-change equality. The original Stress group owns the geometric incidence, its smooth projective bundle model and the complete BadCover. K4 would only derive closedness and common-root rectangles from the joint section hypothesis on the compact manifold mark. It would consume existing K1 and C1 directly.

**Verbatim handoff from TB01 in Issue 1, comment 7461336583.** [Issue comment](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7461336583)

> 【第三批 #1｜原Stress/#5复用提示；无新认领】
> 当前R4首轮native已通过，R5/Checks正在同锁重验（先前legacy-module进口与Module.Free实例缺失均留原日志）；不把排队当通过。首包C1/C2同U1 cce69086仍冻结。
> 对BadCover实际几何接线，本窗root和原proof已完整读固定main568e179f7f6ed3d230f098d23613f4f489bec07c的两既有源：
> - CriticalEmbedding/NewBatch10/SectionZeroDerivative.lean，Git7fb2a520115f6e639464caeda1707d614b0155ca，公名sectionVerticalDerivativeAtZero_eq：零截面处两平凡化的导数经各自symmL返回同一纤维映射。
> - CriticalEmbedding/NewBatch10/SectionZeroNaturality.lean，Gitdc00dfb06226074bd800fb5e0809fce5a28ac2fe，公名mvfderiv_bundleMap_apply_at_section_zero：实际随标记变化的bundleMap在零截面处的评价导数公式。
> 所以不应重造相同的frame乘积法则。原owner余下实际输入是同一s在参数×真实标记开图的联合C¹表达、零集与原压缩消没方程相同、标记导数与上述纤维导数经源/靶坐标同构对应。之后本窗C1付共同参数开矩形唯一性、#5 K1可对真实全局紧标记B消费。#5 K2只是一块紧欧氏K的消费者，不能自动覆盖跨chart/真实projective bundle。
> 特别是以单位向量代表RP时，K1的a≠b必须在商或同一个projective chart内比较；不能在整球面把同一射影根的±代表算成两根。此为接口复用审查，不是新增生产者、几何T已闭或主定理完成宣称。原Stress/S02及NewBatch10归属全部保持，继续本窗已登记R4/R5。


## Frozen ownership and acceptance gates

Only `CriticalEmbedding/ThirdBatch05/SectionRootExceptions.lean`,
`CriticalEmbedding/ThirdBatch05/K4Checks.lean`, and this window's existing
coordination and verification files belong to this increment. The sole public
name is `CriticalEmbedding.ThirdBatch05.isClosed_two_or_singular_section_zero_preimage`.
All coordinate calculations and intermediate relations remain private.
The complete theorem head is also saved verbatim in `k4-declaration.txt`.
The previously published eighteen declarations remain the accepted count;
K2 and K3 retain their separate candidates and native gates.

The existing `dag.json` adds only T05-K4 under BadCover, with the five private
obligations above. The original Stress incidence, smooth projective atlas,
actual section, low-rank set, image covers and normal/Thom constructions stay
with their registered owners. No new global ledger is created.

After exact-head checks, the lead must run the fixed Lean 4.35.0 strict producer
and independently written full-type consumer in a fresh prefix, with the actual
published U1/C1/K1 and B10 sources. An explicit owned-module `lake --wfail build`
and actual `#print axioms` on this theorem must succeed. Full logs, source and
output hashes, source-unchanged checks and failures are retained. The independent
reviewer checks the original inputs and receipts; no queued or static result is
counted as a native success. Existing unchanged entry-point build results may
be cited by their real input hashes, but this theorem has no native result yet.

Remote changes use the latest main as sole parent and `expected_sha`,
`force=false`, followed by full immutable-commit reads and preservation checks
for every unmodified sibling subtree and owned leaf. The same three direct
agents continue; there are no additional agents, branches, timers or wakeups.
The prescribed-metric Theorem 1 remains open.
