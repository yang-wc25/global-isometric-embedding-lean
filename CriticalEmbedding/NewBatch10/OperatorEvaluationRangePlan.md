# Range of the differential of an operator family evaluated on its fiber

Fix a real operator family $A_y:W\to V$ parameterizing a moving kernel, and a family $L_y:V\to Z$ that annihilates $A_y$ near $x$. The full evaluation map $G(y,u)=A_yu$ varies the base point and the fiber parameter. The second map $S(y)=L_y(A_xw)$ varies the constraint while holding the incident vector $A_xw$ fixed. This plan proposes one public identity identifying the image of $DG_{(x,w)}$ as the inverse image of the image of $DS_x$ under $L_x$. The result can serve two applications with different geometric data in Reference L11–L12 and L15. At this phase-one checkpoint the proposed producer and observer are absent, no T18 claim has been made, and this proposal has no compilation result. [Reference obligations](../Reference/LEAF_OBLIGATIONS.md#L38-L48)

## The single public theorem

The proposed producer is `CriticalEmbedding/NewBatch10/OperatorEvaluationRange.lean`, namespace `CriticalEmbedding.NewBatch10`, with `open Filter` and `open scoped Topology`. Its complete header is

```lean
theorem range_fderiv_clm_apply_eq_comap {X W V Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : X → W →L[ℝ] V) (L : X → V →L[ℝ] Z) (x : X) (w : W)
    (hA : DifferentiableAt ℝ A x) (hL : DifferentiableAt ℝ L x)
    (hann : ∀ᶠ y in 𝓝 x, (L y).comp (A y) = 0)
    (hker : (L x).toLinearMap.ker ≤ (A x).toLinearMap.range) :
    (fderiv ℝ (fun p : X × W ↦ A p.1 p.2) (x, w)).toLinearMap.range =
      ((fderiv ℝ (fun y : X ↦ L y (A x w)) x).toLinearMap.range).comap (L x).toLinearMap
```

Both derivatives are Fréchet derivatives of the displayed functions. The two sides are algebraic submodules of the same $V$, with no range closure taken. The four spaces can have arbitrary dimension. The statement uses only their real normed-vector-space structures. In particular it needs neither an inner product nor completeness. At $x$, `hann.self_of_nhds` gives $L_xA_x=0$, so `hker` supplies exactly the reverse inclusion needed to fill the kernel.

## Proof graph and pinned reuse

1. **Differentiate the two actual maps.** By `HasFDerivAt.clm_apply` with `hA.hasFDerivAt.comp (x,w) hasFDerivAt_fst` and `hasFDerivAt_snd`, the full product derivative sends $(h,k)$ to $A_x k+(DA_x h)w$. Apply the same evaluation rule to `hL.hasFDerivAt` and the constant function with value $A_xw$ to get $DS_x(h)=(DL_x h)(A_x w)$. Taking $h=0$ in the first formula gives $DG(0,k)=A_x k$. Thus $\ker L_x\le\operatorname{range}A_x\le\operatorname{range}DG$. [Evaluation derivatives][eval] · [First and second projections][prod]
2. **Use the published differential constraint directly.** `GlobalEmbedding.Upgrade.fderiv_normal_tangent_constraint L A x hL hA hann h` already gives $(DL_x h)\circ A_x=-L_x\circ(DA_x h)$. Evaluate that equality at the same $w$ with `DFunLike.congr_fun`. Together with $L_x A_x k=0$, this gives $L_x(DG(h,k))=-DS_x(h)$. The sign comes from differentiating the annihilation identity. The second slot in $S$ stays equal to $A_xw$ throughout. [Existing real operator theorem][gauge]
3. **Recover the two ranges.** First show $(\operatorname{range}DG).\mathrm{map}(L_x)=\operatorname{range}DS_x$. In one direction take $(h,k)$ and use the product identity with $-h$ as witness for the range of $DS_x$. In the other direction an element $DS_x(h)$ is $L_x(DG(-h,0))$. Equivalently use `LinearMap.range_comp` and `LinearMap.range_neg` after identifying $L_x\circ DG=-DS_x\circ\mathrm{fst}$. Pull back this range equality along $L_x$. `Submodule.comap_map_eq_self`, applied to the containment from step 1, identifies the pullback of the left side with $\operatorname{range}DG$. This last use of the vertical derivative is what recovers the full subspace in $V$. [Range of a composition and negation][range] · [Kernel-saturated pullback][comap]

The fixed dependency `globalEmbedding` is `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`, Mathlib is `56a005855ea17e0b0958f73ec801ae140b0a1679`, and Lean is 4.35.0. Import the existing `Round2.GaugeProduct` for step 2. Its source has Git blob `567216f4e30beb6db13329e18d0c7a59ab14e106`. The direct Mathlib sources used by the argument include `Mathlib.Analysis.Calculus.FDeriv.CompCLM`, `Mathlib.Analysis.Calculus.FDeriv.Prod`, `Mathlib.Algebra.Module.Submodule.Range` and `Mathlib.LinearAlgebra.Span.Basic`. [Pins](../../lake-manifest.json)

Read-only inspection of the actual rooted import graph for `Round2.GaugeProduct` found 28 upstream project modules, including the entry. All 28 source files were present. In the current checkout's dependency build directory 19 had an `.olean` and 9 lacked one. The nine are `GlobalEmbedding.Paper.SupportedLocusLocalEquations`, `GlobalEmbedding.Paper.SymmetricSquareLinearMapEquality`, `GlobalEmbedding.Paper.SymmetricSquareMapInverse`, `Round2.GaugeOrbit`, `Round2.GaugeProduct`, `Upgrade.RankQSchur`, `Upgrade.RankQSchurDifferential`, `Upgrade.RankQSchurRank` and `Upgrade.SupportedCoordinateTransport`. This inventory concerns the pinned upstream project modules. A real targeted Lake build is still required to establish dependency availability for a run.

## One anonymous surjectivity consumer

`CriticalEmbedding/NewBatch10/OperatorEvaluationRangeChecks.lean` should import the producer, print the full type and native axiom closure of `CriticalEmbedding.NewBatch10.range_fderiv_clm_apply_eq_comap`, and check one anonymous equivalence:

```lean
example {X W V Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : X → W →L[ℝ] V) (L : X → V →L[ℝ] Z) (x : X) (w : W)
    (hA : DifferentiableAt ℝ A x) (hL : DifferentiableAt ℝ L x)
    (hann : ∀ᶠ y in 𝓝 x, (L y).comp (A y) = 0)
    (hker : (L x).toLinearMap.ker ≤ (A x).toLinearMap.range)
    (hsurj : Function.Surjective (L x)) :
    Function.Surjective (fderiv ℝ (fun p : X × W ↦ A p.1 p.2) (x, w)) ↔
      Function.Surjective (fderiv ℝ (fun y : X ↦ L y (A x w)) x)
```

Rewrite surjectivity as range equal to top with `LinearMap.range_eq_top`. The producer and `LinearMap.range_le_iff_comap` identify the left side with $\operatorname{range}L_x\le\operatorname{range}DS_x$. Use `hsurj` to set $\operatorname{range}L_x=\top$. Surjectivity of $L_x$ appears only in this observer. [Range and surjectivity][range]

Three scalar examples separate the hypotheses. They are paper checks, with $X=W=V=Z=\mathbb R$, $x=0$, $w=1$ in each.

| Change to the hypotheses | Result |
| --- | --- |
| Replace germ annihilation by $L_0A_0=0$. Take $A_yu=yu$ and $L_y=\mathrm{id}$. | The kernel containment holds. $DG(h,k)=h$ while $DS=0$ and $L_0$ is the identity. The proposed range identity fails. |
| Omit the kernel containment. Take $A_y=L_y=0$. | Both derivatives vanish, but the pullback of the zero subspace under $L_0=0$ is all of $V$. |
| Omit surjectivity of $L_0$ from the observer. Take $A_y=\mathrm{id}$ and $L_y=0$. | All producer hypotheses hold. $DG(h,k)=k$ is onto and $DS=0$ misses every nonzero value in $Z$. |

## Applications retained by Reference

- **L10/L11 → L12.** In a source-chart pair with nonzero secant $z(y)$ and nonvanishing pivot $z_j(y)$, let $V$ be the space of all projection matrices and $W$ the free non-pivot columns. Set $L_y(P)=Pz(y)$. The local pivot formula fills the missing column, defining $A_y:W\to V$ with image $\ker L_y$. At the incident matrix $P=A_xw$, $S(y)=Pz(y)$ is the actual fixed-matrix secant readout. The pivot supplies surjectivity of $L_x$. The observer then identifies surjectivity of the differential of the incidence projection with that of the material secant derivative. L10/L11 must construct these maps on the actual domain, prove their smoothness and range, and justify the dimension and determinant statements. L12 retains the critical-set, Sard and countable-chart arguments and the choice of one immersive parameter. [Original blueprint L10–L12][leaves] · [Manuscript lines 81–93][paper-L12]
- **L14 → L15.** In a fixed immersion chart write $A_y$ for the coordinate derivative of the original immersion into $V$. At the chosen $x$ take $Z=\nu_x$ as a fixed vector space and $L_y=\pi_{\nu_x}\circ P_{\nu_y}$, where $P_{\nu_y}:V\to V$ is ambient orthogonal projection and $\pi_{\nu_x}:V\to\nu_x$ is the subspace-valued projection. Then $L_yA_y=0$, $L_x$ is onto, and $\ker L_x=\operatorname{range}A_x$. For fixed $v=A_xw$, $S(y)=\pi_{\nu_x}(P_{\nu_y}v)$ represents the derivative test for the actual projected-constant normal section at its zero $x$. This is an available route for L15. It requires the original smooth normal projection, differentiable local operator fields, identification of the section derivative at its zero with the fixed normal-coordinate derivative, and a valid regular-value choice for all zeros. Establishing these geometric inputs, the global transverse section, and any resulting index belongs to Reference. Its existing plan also allows finite compactly supported local frame perturbations. [Normal bundle](../Foundations/Phase1/NormalBundle.lean#L137-L156) · [Original L14–L15][leaves] · [Manuscript lines 95–109][paper-L15]

## Prior art, ownership and future verification

The review covered 506 Issue #1 comments through `7448117500` at main `840273db0a38a5a8555462d01ed97ef893b70495`. The root will refresh that inventory before a registration decision. The specific algebraic-image identity above was not found as a project or pinned-library declaration or a previously claimed leaf. `GaugeProduct` provides the exact differential relation in step 2. The later theorem in that file assumes an explicit splitting and a target-orbit annihilation hypothesis to simplify a Hessian readout. `Stress.surjective_prod_iff_held_kernel` concerns a pair of fixed linear maps. `SignedPencils.P03.bilinear_kernel_chart_tangent` differentiates a scalar annihilation equation. `Coefficients.Continuation.finrank_pullback_of_tangentFiberCodimension` and the pinned `finrank_joint_range_ge_tangent_add_projected_parameter` give finite-dimensional rank bounds. The pinned `supportedKernelRadicalEquation_fderiv_projection_factor` factors a particular equation for a supported kernel. None of these statements outputs the displayed exact image of the two-variable evaluation map. [Gauge cancellation][gauge] · [Fixed stacked map](../Stress/KernelSurjectivity.lean#L23-L40) · [Scalar chart tangent](../SignedPencils/P03/KernelStratumTangent.lean#L35-L49) · [Vertical rank bound](../Coefficients/Continuation/VerticalFiberCodimension.lean#L33-L43) · [Offline rank estimate][offline-rank] · [Supported-kernel equation][supported] · [Latest reviewed comment][issue]

After separate registration and authorization, proposed gates are a targeted Lake build of the pinned dependencies, strict `-j 1 -DwarningAsError=true` elaboration of the producer, the same strict elaboration of the observer, and a final Lake build of the observer and the root `CriticalEmbedding` target. Retain raw exits, source snapshots, pre/post input hashes, the one full type, the one named native axiom closure and the one anonymous application. The expected axiom allowance is `propext`, `Classical.choice`, `Quot.sound`. No formalization of the critical-dimension Theorem 1 is claimed by this proposed leaf.

[gauge]: https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Upgrade/Round2/GaugeProduct.lean#L28-L78
[eval]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/FDeriv/CompCLM.lean#L110-L145
[prod]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/FDeriv/Prod.lean#L138-L232
[range]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Module/Submodule/Range.lean#L82-L115
[comap]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Span/Basic.lean#L549-L566
[leaves]: ../Reference/LEAF_OBLIGATIONS.md#L38-L48
[paper-L12]: https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L81-L93
[paper-L15]: https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L95-L109
[offline-rank]: https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Offline/CoincidenceDifferentialRank.lean#L32-L61
[supported]: https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/SupportedKernelLocalGeometry.lean#L372-L390
[issue]: https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7448117500

## Registration checkpoint

Issue comment 7448254876 at 2026-12-06T00:18:22Z registered this unchanged 13,267-byte plan before either candidate Lean file existed. Root and all three original reviewers approved the same plan Git blob 9bdc3bc36fc62f65b464faec58915ee16920e359. The fixed main was d52b9da6b0cb18e1cc7b33037e49c04adf385997, tree cb8ee7723f1fa0f72da4b056b24d83184451ed83, with 2122 exact published external source/control files and 50 independently matched pinned source entries. The original phase-one snapshot contains 508 reviewed comments; the final check read the additional B05 material-operator-difference comment 7448228707, giving 509. That late claim is separate from this operator-evaluation image identity. The full registration comment was read back exactly. This authorizes only the stated producer and anonymous observer. No T18 compilation result or original Reference geometric construction is asserted.
