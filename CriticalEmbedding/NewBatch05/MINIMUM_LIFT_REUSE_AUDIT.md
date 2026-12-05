# Independent review of the prescribed minimum lift

This note audits `MINIMUM_LIFT_REUSE_REVIEW.md` at SHA-256 `4776e63d4321b2e347fafa10fe97f55e71c5a0fc9007ceb5690c84736718415f`. It compares the reported construction with the pinned source interfaces. No new minimum-lift declaration was implemented, compiled or registered for this review.

## Adjoint and right inverse in the prescribed metrics

Let $U_z=\ker H_z$, let $i_z:U_z\hookrightarrow V_z$ denote its actual inclusion, and set $C_z=A_z\circ i_z$. The UT30 pairing holds for all $y\in E_z,w\in U_z$. Installing the two `RiemannianBundle` structures as in UT28 gives real Hilbert norms with $\|x\|_g=\sqrt{g(x,x)}$. The official `toNormedAddCommGroupOfTopology` uses the original topology. In each abstract family the additive group, real module, and old continuous linear maps retain their meanings. The kernel takes the induced inner product, and the finite-dimensional fiber and submodule instances give the needed completeness. Two separately supplied scalar metrics can therefore give genuinely different numerical norms even when the underlying fiber families coincide.

With these instances, `(ContinuousLinearMap.eq_adjoint_iff (D z) (C z)).2` applied to the physical pairing proves $D_z=C_z^*$. The direction matters: $D_z$ maps the residual fiber into the held kernel, and $D_z^*=C_z$. This identifies the actual UT30 witness without introducing another adjoint.

Under the global continuity and surjectivity hypotheses, fix UT30's $\kappa>0$. The operator $D_z$ is in `FirstJetClass.firstJets ‖D z‖ κ`, since the lower inequality is the prescribed-metric floor. Injectivity follows. The existing `GlobalEmbedding.Paper.freeGramRightInverse D_z` gives $J_z:E_z\to U_z$; its `freeGramRightInverse_spec` theorem yields $C_zJ_z=1$. Taking $\xi=(\mathrm{toDual}\;\mathbb R\;E_z)y$ in `Installation.norm_dualTangentLift_le` gives
\[
\sqrt{g_{V,z}(i_z J_z y,i_z J_z y)}
\ \leq\ \kappa^{-1}\sqrt{g_{E,z}(y,y)}.
\]
The upper bound in the first-jet class is allowed to vary with $z$. The same $\kappa$ works throughout the parameter product. Its reciprocal is the guaranteed factor from this particular lower bound. UT30 does not assert that it chooses the largest possible lower bound, or that equality is attained in every fiber. For example, with the identity and ordinary real metrics a valid floor $\kappa=1/2$ gives factor 2, while the right inverse has norm 1.

The zero residual target is permitted: its only datum and minimum lift are zero. If $U_z=0$ and $C_z$ is onto, the residual fiber is also zero. There is no unit-vector or positive-rank step in the cited norm estimate.

## Held and ambient minimum

The range membership `Installation.dualTangentLift_mem_range` gives $J_z y=D_z t$ for some $t$. For a second held solution $C_z w=y$, the difference $w-J_z y$ belongs to $\ker C_z$. The adjoint pairing makes it orthogonal to $J_z y$ in the source metric. The real Pythagorean identity gives
\[
\|w\|_{g_V}^2=\|J_z y\|_{g_V}^2+\|w-J_z y\|_{g_V}^2 .
\]
Thus $J_z y$ is the unique minimum among the held solutions.

An arbitrary ambient $A$ in UT30 allows a smaller ambient solution. For example, on the ordinary Euclidean plane use $H(s,t)=s$ and $A(s,t)=s+t$. For target $1$, the only held solution is $(0,1)$, of norm 1. The ambient solution $(1/2,1/2)$ has norm $1/\sqrt 2$. This distinguishes two different minimization problems.

For the particular ninth-packet extension $A_z=C_zP_z$, the specified $P_z$ is the $g_V$-orthogonal projection to $U_z$. Indeed its residual is orthogonal to every held vector by UT29, and it restricts to the identity. If $A_zv=y$, then $P_zv$ is a held solution. Orthogonality gives $\|P_zv\|_{g_V}\le\|v\|_{g_V}$, with equality exactly when $v=i_zP_zv$. Combining this with the held minimum proves that $i_zJ_z y$ is the unique ambient minimum for this extension. Equivalently $A_z^*=i_zD_z$ follows from the adjoint-of-composition and adjoint-of-orthogonal-projection identities.

## Smoothness on the actual pulse

UT30 supplies pointwise adjoints and a uniform floor under its displayed hypotheses. It does not supply a differentiable family. On the ninth packet's genuine pulse $d\in[0,1]$, take material and angular bases to be points, let $q=0$, take the source and residual fibers to be the ordinary real line, and use the unique held row into the zero-dimensional space. The strict dimension inequality becomes $0<1$. Choose the identity kernel comparison and reference row, the source metric $uv$ and
\[
g_{E,d}(u,v)=(1+|2d-1|)uv .
\]
Then $A=C=\mathrm{id}$, $D_d=(1+|2d-1|)\mathrm{id}$, and $J_d=\mathrm{id}$. The coefficient of $D_d$ is continuous and fails to be differentiable at the interior point $d=1/2$. Using $|d|$ without translating the coordinate would give $d$ throughout the original pulse and would miss the intended obstruction. This example concerns smoothness of the adjoint in the presence of a continuous target metric. Establishing any smooth reverse native Hom statement requires an additional argument with the actual varying bundle charts. The reviewed text presents that argument as a research direction.

The fixed-space Gram and tangent-lift definitions, their right-inverse and norm theorems, and UT29's prescribed projection supply the ingredients above. A physical angular approximation with one spectrum and a construction of the manuscript's reference epimorphism are separate requirements.

## Source interfaces checked

- The physical fiber instances and readout into the two given bilinear forms are in [PrescribedMetricFloor.lean](PrescribedMetricFloor.lean). The order of the adjoint and uniform-floor quantifiers is in [CompactMetricFloor.lean](CompactMetricFloor.lean).
- The actual kernel projection, its restriction and orthogonality are in [MetricKernelExtension.lean](MetricKernelExtension.lean). The original-base expression $A=(R\circ S)\circ P$ and its physical pairing are in [ChecksMaterialFloor.lean](ChecksMaterialFloor.lean).
- The fixed-space Gram operator and its specification are in [FreeGramRightInverse.lean](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/FreeGramRightInverse.lean). The numerical first-jet class and the range, pairing and sharp norm estimate are in [FirstJetClass.lean](../Installation/FirstJetClass.lean) and [TangentLift.lean](../Installation/TangentLift.lean).
- The pertinent pinned Mathlib declarations are `ContinuousLinearMap.eq_adjoint_iff`, `ContinuousLinearMap.adjoint_adjoint`, `Submodule.adjoint_orthogonalProjectionOnto` and `norm_add_sq_eq_norm_sq_add_norm_sq_real`. [Adjoint.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/Adjoint.lean) · [Basic.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/Basic.lean)
