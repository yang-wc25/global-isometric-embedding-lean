# Material coordinates of operators between two pulled bundles

## The target in the manuscript

Set $Y=M\times[0,1]$, $Z=Y\times\Theta$ and $\pi((x,d),\theta)=x$, where $\Theta=(\mathbb R/2\pi\mathbb Z)^p$ and $p=\lfloor n/20\rfloor$. The named held map goes from $\pi^*V$ to the trivial $\mathbb R^q$, with $V=\mathrm{Sym}^2(TM)$ and $q=(n-1)(n-2)/2$. Its kernel $W_z$ has rank $w=2n-1$. The residual target is the **material Euclidean bundle $E\to M$ of rank $h=n-1$**. A single smooth horizontal reference immersion $f_{\rm ref}:M\to\mathbb R^{2n-1}$ fixes its normal spaces. The polar identification of the horizontal normals is fiberwise isometric. The $q$ global orthonormal columns belong to the other summand. The splitting $TM\oplus E\simeq M\times\mathbb R^{2n-1}$ implies that $\det E\simeq(\det TM)^*$, so a nonorientable component rules out a global frame for $E$. Its actual inner product at $x$ is the ambient Euclidean pairing restricted to that subspace, fixed across every pulse and angle over $x$. The source uses the specified auxiliary stress metric on $V$. [Reference construction, 161–174](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L161-L174) · [Fixed reference and polar identification, 291–326](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L291-L326) · [Actual Stress inputs, 1479–1493](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1479-L1493) · [Reference L53 and L63–64](../Reference/LEAF_OBLIGATIONS.md#L96)

Choose one **fixed pulse and fixed angle** for $W_{00}\to M$. The manuscript selects a smooth fiberwise surjection $R_x:W_{00,x}\to E_x$ by its rank-stratum codimension $w-h+1=n+1>n$. Given this same $R$, the attained comparison $S_z:W_z\simeq W_{00,x}$ and the orthogonal projection $P_z:V_x\to W_z$, the full extension is $A_z=R_x S_z P_z:V_x\to E_x$. Both $S_z$ and $P_z$ can vary with the angle. In the ninth-package reader the comparison comes before the universal $R$. The formula for $A$ comes before the universal continuous target metric on $\pi^*E$. Smoothness of $R$ and surjectivity of every $R_x$ give joint smoothness of this same $A$, exact restriction to $W_z$, and a positive floor for the restricted adjoint. The paper reads its Fourier integral in the fixed full material space $\operatorname{Hom}(V_x,E_x)$. The four-column slow coefficients in the original Stress algebra are separately typed $A_i(y):\mathbb R^4\to E_x$. [Manuscript, 1538–1548](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1538-L1548) · [Ninth-package quantifiers](ChecksMaterialFloor.lean#L138) · [Stress blueprint](../Stress/Phase1/Interfaces.lean.md) · [Verified algebraic types](../Stress/Phase1/FiberInterface.lean#L15)

## Candidate declaration

Proposed path `CriticalEmbedding/NewBatch05/PullbackHomAtlas.lean`. The sole proposed public name is `CriticalEmbedding.NewBatch05.contMDiff_pullback_bundleHom_iff_material_lift`. This phase-one header displays its supporting private instance context. Its operator may depend on every parameter $y$. The left-hand side uses the Hom atlas of two genuine pullbacks. The last conjunct uses the original material Hom atlas. The models may have corners. The hypotheses on the target fibers follow Mathlib's actual Hom total-space topology and chart criterion. The source fibers require only their topologies and additive group / real module structures. [Pinned Hom topology](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Hom.lean#L167-L212) · [Pinned chart criterion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/Hom.lean#L59-L81)

```lean
noncomputable section

open Bundle Manifold
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch05

variable {EM HM M EX HX X EY HY Y : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [TopologicalSpace M] [ChartedSpace HM M] {IM : ModelWithCorners ℝ EM HM}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  [TopologicalSpace X] [ChartedSpace HX X] {IX : ModelWithCorners ℝ EX HX}
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  [TopologicalSpace Y] [ChartedSpace HY Y]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {V E : M → Type*}
  [∀ m, AddCommGroup (V m)] [∀ m, Module ℝ (V m)] [∀ m, TopologicalSpace (V m)]
  [∀ m, AddCommGroup (E m)] [∀ m, Module ℝ (E m)] [∀ m, TopologicalSpace (E m)]
  [∀ m, IsTopologicalAddGroup (E m)] [∀ m, ContinuousSMul ℝ (E m)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [TopologicalSpace (TotalSpace G E)] [FiberBundle G E] [VectorBundle ℝ G E]

private local instance homAtlasPullGroup {D : M → Type*} [∀ m, AddCommGroup (D m)]
    (u : X → M) (x : X) : AddCommGroup ((u *ᵖ D) x) :=
  inferInstanceAs (AddCommGroup (D (u x)))

private local instance homAtlasPullTargetAdd (u : X → M) (x : X) :
    IsTopologicalAddGroup ((u *ᵖ E) x) :=
  inferInstanceAs (IsTopologicalAddGroup (E (u x)))

private local instance homAtlasPullTargetSMul (u : X → M) (x : X) :
    ContinuousSMul ℝ ((u *ᵖ E) x) :=
  inferInstanceAs (ContinuousSMul ℝ (E (u x)))

variable (J : ModelWithCorners ℝ EY HY) (p : ContMDiffMap IX IM X M ∞)
  (k : Y → X) (L : (y : Y) → V (p (k y)) →L[ℝ] E (p (k y)))

local notation "PV" => (p : X → M) *ᵖ V
local notation "PE" => (p : X → M) *ᵖ E
local notation "FG" => F →L[ℝ] G

private local instance homAtlasSrcFiber : FiberBundle F PV :=
  FiberBundle.pullback (B' := X) (F := F) (E := V) p
private local instance homAtlasSrcVector : VectorBundle ℝ F PV :=
  VectorBundle.pullback (B' := X) (𝕜 := ℝ) (F := F) (E := V) p
private local instance homAtlasTgtFiber : FiberBundle G PE :=
  FiberBundle.pullback (B' := X) (F := G) (E := E) p
private local instance homAtlasTgtVector : VectorBundle ℝ G PE :=
  VectorBundle.pullback (B' := X) (𝕜 := ℝ) (F := G) (E := E) p

theorem contMDiff_pullback_bundleHom_iff_material_lift :
    ContMDiff J (IX.prod 𝓘(ℝ, FG)) ∞
      (fun y => TotalSpace.mk' FG (E := fun x => PV x →L[ℝ] PE x) (k y) (L y)) ↔
      ContMDiff J IX ∞ k ∧
        ContMDiff J (IM.prod 𝓘(ℝ, FG)) ∞
          (fun y => TotalSpace.mk' FG (E := fun m => V m →L[ℝ] E m) (p (k y)) (L y))

end CriticalEmbedding.NewBatch05
```

The pulled fiber structures come from their displayed actual fibers at $p(x)$. None is an additional comparison to be supplied by a caller. The public contract has no finite-rank, completeness, compactness, nonempty-base, metric, smooth-atlas compatibility, or global-frame premise. The smoothness of $k$ is an output in the forward implication. [Original parameter instances](../Foundations/Phase1/BundleMetricProjection.lean#L251) · [Single-endpoint parameter instances](MaterialRowPullback.lean#L26)

## Proof and reuse

1. Fix $i\in Y$, let $e=\mathrm{trivializationAt}(F,V,p(k i))$ and $d=\mathrm{trivializationAt}(G,E,p(k i))$. Write $C_X(i,y)$ for `ContinuousLinearMap.inCoordinates F PV G PE (k i) (k y) (k i) (k y) (L y)`. Write $C_M(i,y)$ with the models $F,V,G,E$ and base arguments $p(k i),p(k y),p(k i),p(k y)$. Wherever $p(k y)\in e.\mathrm{baseSet}\cap d.\mathrm{baseSet}$, both pulled-chart memberships are the original memberships. Expand the two `ContinuousLinearMap.inCoordinates_eq` with their respective source and target memberships. After `ext v`, both sides evaluate the **same** $d$ on `⟨p (k y), L y (...)⟩`. The only differing argument is `(e.pullback p).symm (k y) v` versus `e.symm (p (k y)) v`. The existing `(e.pullback p).symm_apply` and `rfl` finish the pointwise identity. The original two-endpoint proof contains these expansions for $L(y)=B(p(k y))$; its computation uses only the value of the operator at that point. The public theorem there accepts a section $B$ over $M$, which is a stronger factorization requirement. [Original expansion](../Foundations/Phase1/BundleMetricProjection.lean#L294) · [Canonical pulled chart](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/FiberBundle/Constructions.lean#L347-L359)
2. If $k$ is continuous at $i$, the two open base sets give `C_X i =ᶠ[𝓝 i] C_M i` via `(p.contMDiff.continuous.continuousAt.comp hk).preimage_mem_nhds`. In the forward implication recover `hk : ContMDiff J IX ∞ k` from the first component of `contMDiffAt_hom_bundle` at each $i$. At $i$, use `(p.contMDiff.comp hk) i` for the material base, then transport the second chart component with `congr_of_eventuallyEq` and the symmetric eventual identity. In the reverse implication use `hk i` for the pulled base and transport the material coordinate derivative by the original orientation of the eventual identity. These are the two implications already used for the fixed target in `MaterialRowPullback`. [Two implications and their orientations](MaterialRowPullback.lean#L66)
3. For `Mhom m := V m →L[ℝ] E m`, UT11 `contMDiff_into_pullback_iff (F := FG) (E := Mhom) J p` says that the section `y ↦ ⟨k y,L y⟩ : TotalSpace FG ((p : X → M) *ᵖ Mhom)` has exactly this same right-hand side. Its lift has fiber value `L y` by `rfl`. Transitivity supplies the comparison of the two pulled presentations on demand. Only the first displayed declaration needs publication. [Pullback lift criterion](PullbackKernelAtlas.lean#L36)

The finite-source UT25 converts a section over $X$ into its smooth evaluation on the pulled source total space. Applying UT11 then gives a smooth evaluation landing in the material target total space. UT25's converse takes a fiberwise map over the identity of its own base. Recovering a Hom map covering $p\circ k$ from those evaluations requires another paired-chart or local-frame argument. The original `Phase1.contMDiffAt_bundleHom_of_frame_evaluations` also uses the identity base. The proposed bridge records this comparison once, using the actual charts without a finite-source reduction. The existing B10 `contMDiff_normalTotalInclusion` already proves smoothness of the actual reference-normal inclusion into $M\times\mathbb R^{2n-1}$. Mathlib's `LinearIsometry.norm_toContinuousLinearMap_comp` preserves the operator norm after this inclusion. These results provide an ambient alternative for scalar calculations; the paper's intrinsic material Hom follows from the proposed bridge itself. [Finite-source evaluation](HomEvaluation.lean#L33) · [Frame criterion](../Foundations/Phase1/BundleHomOperations.lean#L33) · [Normal inclusion with its native atlas](../NewBatch10/StabilizedNormalColumns.lean#L91) · [Isometric postcomposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Operator/NormedSpace.lean#L53-L64)

## Exact downstream use

Take both the parameter and pulled base of the header to be $Z=((M\times I)\times\Theta)$, take $J=I_Z$, $p=\pi:Z\to M$, $k=\mathrm{id}$, and apply `.mp hA |>.2` to the ninth-package conclusion for its given $R,S,P,A$. The result is smoothness of `z ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x => V x →L[ℝ] E x) z.1.1 (A z)` in the original material Hom. At $t=(y,\theta,\tau)$, compose that smooth map with $t\mapsto (y,\tau)$ and $t\mapsto (y,\theta)$. Both have the common smooth base map $b(t)=y.1$. UT11's reverse implication lifts each to a smooth section of **one** $b^*\operatorname{Hom}(V,E)$, using the identity as its new-base component. Apply Mathlib `ContMDiff.sub_section` there, then UT11 forward to read their difference as a smooth material Hom map over $b$. The order gives $A(y,\tau)-A(y,\theta)$. This operation only needs the vector bundle on the Hom fiber. [Section subtraction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/ContMDiffSection.lean#L95-L112)

Install the two **material** metrics on their original fiber topologies as in `PrescribedMetricFloor`. Compose each preceding Hom map's `.continuous` with UT35 `continuous_hom_bundle_opNorm`. This gives $c(y,\theta)=\|A(y,\theta)\|$ and $e(y,\theta,\tau)=\|A(y,\tau)-A(y,\theta)\|$ as continuous scalars in the prescribed fixed-at-$x$ norm, and $e(y,\theta,\theta)=0$. Subtraction uses the full fixed fiber $V_x\to E_x$. The earlier adjoint floor concerns the actual moving kernel $W_z$, whose domain can change with $\theta$. An independently angle-varying $g_E(z)$ permitted by the ninth reader requires the crossed query-metric reading recorded separately. The material metric of the original paper is fixed over $x$. Election of an actual $R$, compact bounds and an angular radius remain with their owners. [Original norm adapter](PrescribedMetricFloor.lean#L52) · [UT35 contract](OPERATOR_NORM_CONTINUITY_PLAN.md) · [Material and query metrics](PHYSICAL_OPERATOR_NORM_REUSE.md)

The manuscript text audited here has Git blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab` at the linked manuscript commit. Dependency sources were inspected at Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. This record is a source-level proposal under review.
