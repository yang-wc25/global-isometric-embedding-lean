# Continuous operator-norm readings in the prescribed material metrics

For the original pulse order write $K=M\times[0,1]$, $Z=K\times\Theta$, and $b(k)=x$ for $k=(x,d)$. Let $V_x,E_x$ be the material source and residual fibers. The smooth extended operator at $z=(k,\theta)$ is an element of the **full** space $V_x\to E_x$. Its source stays fixed as the angle varies at the same $k$. The source of the preceding epimorphism $T_z:\ker H_z\to E_x$ can vary with the angle. The two readings relevant to approximation, for prescribed material metrics, are
$$
 c(k,\theta)=\|A(k,\theta)\|_{g_V(x)\to g_E(x)},\qquad
 e(k,\theta,\tau)=\|A(k,\tau)-A(k,\theta)\|_{g_V(x)\to g_E(x)} .
$$
Both terms of the difference are in the same real normed space of operators. The diagonal value is zero by `sub_self` and `norm_zero`. This review identifies source interfaces for proving their continuity. It does not establish quantitative bounds or choose an angular radius.

## What the existing material results provide

| Existing declaration | Input and output relevant here |
| --- | --- |
| `CriticalEmbedding.NewBatch05.smooth_metric_kernel_extension` | On a smooth ambient bundle with an independent $g_V$, a smooth onto row $H$ defines the true orthogonal projection $P_z:V_z\to\ker H_z$. A smooth kernel operator $T_z$ gives the smooth full operator $A_z=T_z P_z$, the exact restriction $A_z\circ i_z=T_z$, and orthogonality in the original $g_V$. Its smoothness conclusion uses the Hom bundle of the actual ambient bundles. [Source](MetricKernelExtension.lean#L42) |
| `CriticalEmbedding.NewBatch05.ChecksMaterialFloor.original_material_extension_with_uniform_floor` | With the existing material comparison/dimension hypotheses and a **given** smooth onto reference row $R$, the literal formula is $T_z=R_x\circ S_z$, $A_z=T_z\circ P_z$. It returns joint smoothness of this same full $A$ in `Hom(pZ*V,pZ*E)` at the actual original base $(M\times I)\times\Theta$, plus a positive floor on its restricted adjoint. Here `pZ z = z.1.1`. Its $g_V$ is material; its $g_E$ is allowed to be any continuous Riemannian metric **on the pulled target over $Z$**. A caller must select or identify a slow/material $g_E$ to use the displayed two readings literally. [Source and quantifiers](ChecksMaterialFloor.lean#L138) |
| `CriticalEmbedding.Phase1.pullbackRiemannianMetric` and `pullbackRiemannianMetric_inner` | For a smooth independent metric and a smooth base map, the pullback metric at $z$ has the original inner product at $p(z)$ by `rfl`. The public construction takes a smooth metric. The continuous-class proof in `ElectedLineCancellation.lean` is private and uses a finite-dimensional model. It is not a public arbitrary-continuous pullback constructor. The reading on the original material Hom total space below avoids needing such a constructor for material metrics. [Smooth metric pullback](../Foundations/Phase1/PullbackMetric.lean#L45) · [Continuous-class proof](ElectedLineCancellation.lean#L75) |
| `ContinuousRiemannianMetric.toRiemannianMetric` and the scoped `Bundle` instances | Given fiber topologies, real modules, topological additive groups and continuous constant scalar multiplication, install `RiemannianBundle V := ⟨gV.toRiemannianMetric⟩`, then `Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal` and `Bundle.instInnerProductSpaceReal` on each fiber. Repeat for $E$. The inner products are the given forms and the fiber topologies are the original topologies. The compatibility witnesses use `gV.inner`, `gV.continuous` and its target analogue. The existing proof actually applies the original Hom continuity hypotheses after installing these instances. [Checked independent-metric adapter](PrescribedMetricFloor.lean#L57) · [Pinned constructors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Riemannian.lean#L416) |

In particular, for $v\in V_x$ the installed norm is $\sqrt{g_V(x)(v,v)}$. The induced norm of a full operator is its operator norm for these **two** installed norms. Its numerical value need not equal the norm computed in the former arbitrary fiber norms or in the fixed model-coordinate norms. A real Hom space with its operator norm is generally not an inner product space. Nothing in the argument requires a Riemannian bundle structure on that Hom bundle.

## The generic scalar statement to assemble

The following is an anonymous proposed interface, not an existing Lean declaration. It is enough to prove it once for the original material Hom total space. Source parameterizations, including $K\times\Theta$ and $K\times(\Theta\times\Theta)$, can then be composed with it.

```lean
open Bundle

example {B F G : Type*} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {V E : B → Type*}
    [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
    [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [TopologicalSpace (TotalSpace G E)] [FiberBundle G E] [VectorBundle ℝ G E]
    [IsContinuousRiemannianBundle F V] [IsContinuousRiemannianBundle G E] :
    Continuous (fun t : TotalSpace (F →L[ℝ] G) (fun b => V b →L[ℝ] E b) => ‖t.2‖)
```

Only the ambient source and target bundles carry these Riemannian structures. No compactness, finite dimension, nonempty unit sphere, completeness, charted-manifold hypothesis, global frame or rank inequality enters this scalar argument. Pinned Mathlib provides continuity of the paired fiber **vectors** via `Continuous.inner_bundle`. I found no declaration in the pinned Mathlib, globalEmbedding or synchronized original sources giving exactly this operator-norm-on-the-Hom-total-space statement. A local proof uses the following existing inequalities.

Fix $t_0=(b_0,L_0)$. In the source trivialization at $b_0$, write $s_b:V_b\simeq_L F$ for `continuousLinearEquivAt ℝ b hb`; similarly let $u_b:E_b\simeq_L G$. These equivalences are used on the intersection of their two open base sets. Define
$$
 D_V(b)=s_{b_0}^{-1}s_b:V_b\to V_{b_0},\qquad
 D_E(b)=u_{b_0}^{-1}u_b:E_b\to E_{b_0}.
$$
For every real $r>1$, near $b_0$ all four operator norms of $D_V,D_V^{-1},D_E,D_E^{-1}$ are less than $r$. The exact two pinned source lemmas, each applied to the source and to the target, are

- `eventually_norm_symmL_trivializationAt_self_comp_lt F V b₀ hr` for $s_{b_0}^{-1}s_b$.
- `eventually_norm_symmL_trivializationAt_comp_self_lt F V b₀ hr` for $s_b^{-1}s_{b_0}$. [Pinned Riemannian distortion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Riemannian.lean#L139) · [Reverse direction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Riemannian.lean#L243)

Set $C(t)=u_b L s_b^{-1}\in F\to_L G$. The second conjunct of `continuousAt_hom_bundle` for `id` gives continuity at $t_0$ of the fixed-model map `inCoordinates F V G E b₀ t.1 b₀ t.1 t.2`. The first conjunct gives continuity of its base projection, so the distortion estimates pull back to neighborhoods of $t_0$. On the two chart domains, `ContinuousLinearMap.inCoordinates_eq` identifies this coordinate operator with $C(t)$. Composing at both ends by **fixed** anchor maps gives
$$
 \widehat L(t)=u_{b_0}^{-1}\, C(t)\,s_{b_0}:V_{b_0}\to_L E_{b_0},\qquad
 \widehat L(t_0)=L_0.
$$
Continuity of $\|\widehat L(t)\|$ follows from `ContinuousAt.clm_comp` twice and `ContinuousAt.norm` in this fixed Hom space. On the same neighborhood, $\widehat L=D_E L D_V^{-1}$ and $L=D_E^{-1}\widehat L D_V$. The two applications of `ContinuousLinearMap.opNorm_comp_le` in each direction give
$$
 r^{-2}\|\widehat L\|\leq\|L\|\leq r^2\|\widehat L\|.
$$
Since $r>1$ is arbitrary, for any open interval containing $\|L_0\|$ take $r$ sufficiently close to $1$ and an interval about $\|L_0\|$ for the anchor norm so that both bounds lie in the desired interval. This also works when $L_0=0$, or either fiber is zero. The weaker pinned results `eventually_norm_trivializationAt_lt` and `eventually_norm_symmL_trivializationAt_lt` only give some local constant. Those bounds yield local comparisons, whereas the two near-one factors above recover the numerical limiting norm. [Hom continuity criterion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Hom.lean#L296) · [Coordinate formula](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Basic.lean#L978) · [Continuous composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Operator/BoundedLinearMaps.lean#L459) · [Original use of weaker local bounds](../Stress/BundleKernelEstimates.lean#L61)

## The actual two parameterized Hom maps

Let $q:Z\to M$ be $q(k,\theta)=b(k)$. For the first reading the map into the material Hom total space must be $h_A(z)=\langle q(z), A(z)\rangle$, using exactly the original material vectors on both ends. For the second use $X=K\times(\Theta\times\Theta)$, $i_1(k,\theta,\tau)=(k,\theta)$ and $i_2(k,\theta,\tau)=(k,\tau)$. Both composites $q\circ i_1$ and $q\circ i_2$ are literally $b(k)$. Consequently the actual difference map is $h_\Delta(w)=\langle b(k), A(i_2w)-A(i_1w)\rangle$.

- If $A$ is already presented as a continuous section of $q^*(\operatorname{Hom}(V,E))$, apply `Pullback.continuous_lift` to its total-space map. On a section the result is exactly $h_A$. The pinned formula is `Pullback.lift f (TotalSpace.mk' F x y) = ⟨f x, y⟩`. [Definition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Bundle.lean#L138) · [Continuity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/FiberBundle/Constructions.lean#L283)
- The existing material floor instead returns `ContMDiff … (fun z => ⟨z, A z⟩)` on $\operatorname{Hom}(q^*V,q^*E)$. For two nontrivial endpoint bundles, a short coordinate comparison is still required. Near a fixed $z_0$ take the two original charts at $qz_0$. The pulled charts chosen by `FiberBundle.pullback` are literally the pullbacks of those charts. `ContinuousLinearMap.inCoordinates_eq` at both ends, followed by the pullback formulas on their domains, gives the same operator in $F\to_L G$ for **each arbitrary** $A_z$. Thus `continuousAt_hom_bundle` converts the available joint continuity to continuity of $h_A$. The last part of the actual proof of `Phase1.contMDiff_pullback_bundle_row` contains exactly this pointwise two-chart computation. Its public theorem transports a row of the form $B(qz)$; it cannot be invoked backwards on a genuinely angle-dependent $A_z$. `contMDiff_pullback_row_iff_material_lift` covers an arbitrary parameterized row into a **trivial** target $W$, and is directly applicable to a held row with this target. I found no public reverse comparison for arbitrary rows and two nontrivial endpoint bundles in the searched pins. [Both pulled endpoints](../Foundations/Phase1/BundleMetricProjection.lean#L294) · [Public trivial-target comparison](MaterialRowPullback.lean#L66) · [Actual pulled chart](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/FiberBundle/Constructions.lean#L350)
- Once $h_A$ is continuous, $h_A\circ i_1$ and $h_A\circ i_2$ are continuous over the same base map. In one material Hom chart the coordinate of their difference is the difference of their coordinates: both are conjugated by the *same* pair of chart maps at the same $b(k)$. Use `continuousAt_hom_bundle`, fixed-model `ContinuousAt.sub`, and extensionality of the linear chart formula to obtain continuity of $h_\Delta$. This gives $c$ and $e$ by composing with the scalar norm functional above. It also avoids introducing an inner-product instance on the operator-normed Hom fibers. At the level of pulled **smooth sections** over the same product, Mathlib also provides `ContMDiff.sub_section`. [Hom chart expression](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Basic.lean#L978) · [Smooth section subtraction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/ContMDiffSection.lean#L107)

The same argument treats $\|H(k,\theta)\|$ whenever a full $H:V_x\to W_x$ reading is needed, with its own prescribed target metric. It never forms $T_{k,\tau}-T_{k,\theta}$ on two different kernel domains. No global orthonormal frame, global identification of different $V_x$, or fixed Euclidean matrix norm is used.

## Which metric the bound must measure

For the public ninth-package statement $g_E(z)$ can vary with $\theta$ on the same underlying material vector space. In that greater generality the compact bound on the diagonal values $c(k,\tau)=\|A(k,\tau)\|_{g(k,\tau)}$ alone does not bound those samples in a *query* angle's norm. If the actual physical metric descends to the material or slow base, the first displayed readings are already the correct ones. Otherwise, to use one chosen norm at each query $z=(k,\theta)$, the scalar sample reading must instead be
$$
 c_\times(k,\theta,\tau)=\|A(k,\tau)\|_{g(k,\theta)},\qquad
 e_\times(k,\theta,\tau)=\|A(k,\tau)-A(k,\theta)\|_{g(k,\theta)} .
$$
Here $g(k,\theta)$ denotes the domain/codomain metric pair at the query and every operator is viewed in the same underlying full material Hom fiber. One then needs continuity of the sample operator as a Hom map over the first angular projection's metric bundle (the same pulled chart comparison above), or separately established uniform metric comparison constants. The UT33 witness is universal in the target normed space, so after fixing a query its weighted sum may be tested in that single chosen norm. A single $E_k$ with a varying angular norm is not literally the fixed normed-space instance in the earlier dependent-family consumer. The compact scalar argument handles the corresponding actual readings once their continuity and diagonal identities are supplied. Both alternatives leave actual $M,\delta$ selection to the existing workflow. [Sampling quantifiers](TorusSamplingWeights.lean) · [Ninth target-metric quantifier](ChecksMaterialFloor.lean#L151)

Finally, a lower floor for $(A_z\circ i_z)^*$ concerns the held kernel $\ker H_z$. Continuity of a full operator norm neither computes a minimum lift nor identifies held and ambient minimum lifts. For the special prescribed extension $A=T P$ the additional physical orthogonal-projection identity can identify those minimizers; the general-row hypotheses do not supply this identity. [Held versus ambient minimum](MINIMUM_LIFT_REUSE_REVIEW.md) · [Projection orthogonality](MetricKernelExtension.lean#L45)

This is a source-level reuse inventory at Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The generic operator-norm continuity and the two-nontrivial-endpoint parameterized chart comparison are proposed proof interfaces. No Lean elaboration, new producer or claim is part of this note.
