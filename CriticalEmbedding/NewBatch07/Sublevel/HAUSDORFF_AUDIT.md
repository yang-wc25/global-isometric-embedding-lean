# Independent audit of the intrinsic measure on an immersed chart

The HD1–HD3 graph was registered in Issue 1 comment `7443250143`. Let $E$ be the finite-dimensional source model, $d=\dim_{\mathbb R}E$, and $\mu$ its given additive Haar measure. Write $H_E^d,H_F^d$ for $d$-dimensional Hausdorff measure computed with the respective metrics. The target measure in the proposed result is $H_F^d$ restricted to the image of the **actual guard**. This initial audit checks the blueprint and the pinned Mathlib interfaces. The new Lean declarations require their own source and kernel checks.

## Two independent constants and one image

Haar uniqueness on $E$ gives positive finite constants $a,b$ with $\mu=aH_E^d$ and $H_E^d=b\mu$. These choices precede all maps, Lipschitz constants and guards. For $S=f(K)$, set $P=f_*(\mu|_K)$ and $M=H_F^d|_S$. If $f$ is $L_f$-Lipschitz on $K$ and a left inverse $g$ is $L_g$-Lipschitz on $S$, then

\[
       P\le a L_g^d\,M,\qquad M\le b L_f^d\,P.
\]

To verify the directions, take any measurable target test $T$ and let $A=T\cap S$, $B=f^{-1}(T)\cap K$. One has $f(B)=A$. The guarded identity $g(f(x))=x$ gives $g(A)=B$. Consequently $P(T)=\mu(B)$ and $M(T)=H_F^d(A)$. Apply the Hausdorff image inequality to $g$ on $A$ for the first estimate and to $f$ on $B$ for the second. As a numerical check, for $E=F=\mathbb R$, $\mu=N\,dx$ and $f(x)=\lambda x$, $\lambda\ne0$, the exact comparison is $P=(N/|\lambda|) M$. This checks both the inverse power and the source normalization.

* **Set-level assumptions.** The fixed Mathlib theorem `LipschitzOnWith.hausdorffMeasure_image_le` accepts arbitrary subsets, even when their images are nonmeasurable. The forward set inequality requires no injectivity. Its reverse needs the inverse identity on the very set whose mass is compared. At this level and for the explicit-Lipschitz pushforward bound, $F$ only needs an extended metric and its Borel structure. There is no target Haar normalization or finite-dimensional target premise.
* **Pushforward measurability.** On a measurable $K$, Lipschitz continuity of $f|_K$ supplies `AEMeasurable f (μ.restrict K)`. For measurable $T$, `Measure.restrict_apply'` on the source uses measurability of $K$. On the target `Measure.restrict_apply` uses measurability of $T$, even when $f(K)$ has no separately given measurability proof. `Measure.le_iff` then yields the inequalities of measures, hence also the outer-measure inequalities for arbitrary tests. The pushforward evaluation formula was needed only for measurable $T$.
* **Compact charts.** In the smooth result $F$ is a real normed space, possibly infinite dimensional. Genuine forward $C^1$ germs on $K$ give a forward Lipschitz bound on $K$ by compactness. Continuity there makes the same $S$ compact. Actual inverse $C^1$ germs on $S$ give an inverse Lipschitz bound on $S$. No right inverse on any ambient open neighborhood is required. The restricted Hausdorff measure is finite here by the forward inequality and the finite Haar mass of compact $K$. The unrestricted ambient $H_F^d$ need not be locally finite or sigma-finite.

## Dimension, restriction and multiplicity

| Situation | Consequence for the statement |
|---|---|
| $K=\varnothing$ | Both restricted measures are zero and positive finite upper constants are available. |
| $d=0$, $K\ne\varnothing$ | $E$ has one point, and $H_F^0$ has mass one on its image singleton. The source Haar mass can be any positive finite scalar. The natural powers $L_f^0,L_g^0$ equal one even at zero. |
| $d>0$ and $L_f=0$ or $L_g=0$ | The guarded left inverse forces $K$ to contain at most one point. Both measures vanish. Positive existential coefficients can be obtained by adding one to the precise nonnegative bounds. |
| A $d$-dimensional image in a higher-dimensional ambient space | Its intrinsic $H_F^d$ can be positive while top-dimensional ambient Haar measure is zero. A unit line segment in the plane gives this case. Omitting the restriction to the actual image also fails: another disjoint unit segment has positive one-dimensional Hausdorff measure and zero pushforward mass. |
| Two distinct guarded source points give the same target point | A single guarded left inverse cannot exist. Multiple parameter sheets with positive overlap contribute multiplicity to the pushforward; Hausdorff measure counts the common image once. Isolated null crossings can allow a separate measure comparison, but still fail this pointwise left-inverse hypothesis. |

## Density on the same guard

Let $P_\rho=f_*((\mu|_K).\mathrm{withDensity}(\rho))$. An almost-everywhere upper bound $\rho\le D$ on the restricted source gives $P_\rho\le D P\le DaL_g^d M$. A continuous nonnegative density has such a finite bound on a compact guard, including a density identically zero. The proposed weighted HD3 conclusion is this upper bound.

To deduce the reverse comparison by density transport, one needs an actual lower bound $\rho\ge\delta>0$ almost everywhere on the guard, or separate evidence for the reverse inequality. With that floor, $M\le bL_f^dP\le (bL_f^d/\delta)P_\rho$. Pointwise positivity of a continuous density on a nonempty compact guard supplies such a uniform floor. Almost-everywhere positivity alone does not: on $K=[0,1]$ with $f$ the identity and $\rho(x)=x$, the image interval $[0,t]$ has intrinsic measure $t$ and weighted mass $t^2/2$. Their ratio $2/t$ diverges.

The geometric caller still has to identify its actual chart, guard and intrinsic area measure, construct the real inverse on that guard, and prove the regularity and density assumptions. Applying the result to a family would also require common bounds across that family. A two-sided comparison for one fixed chart supplies neither a normalized probability law nor the paper's physical chart construction.

## Source inspection before compilation

The three implementations contain five public declarations. Their inspected statements and proof dependencies match the two directions above.

| File and SHA-256 at inspection | What the source actually establishes, subject to compilation |
|---|---|
| `HausdorffEmbedding.lean` · `519e58d0934bcfca5dae82e472522a7bfbe965294e3b2bea8212168c52d5160c` | Two separate set-level statements normalize only the source Haar measure. The reverse one uses the guarded left inverse and the identical double image. Both give the target only `EMetricSpace` and `BorelSpace` structure with its measurable space. |
| `HausdorffPushforward.lean` · `b02182e9b995cc17f6b8005448eea21899ab5742dbfee98d3249f14383a3d516` | One statement returns both inequalities with the target restricted to `f '' K`. The proof tests each on the identical image `f '' ((f ⁻¹' A) ∩ K)` and derives restricted forward measurability from the supplied Lipschitz bound. |
| `CompactImmersedMeasure.lean` · `f964f5e08af9cee7e0d12d5723531259a8e9aaa072c902049671fc99678c6e90` | The unweighted statement applies a private compact-germ helper separately on $K$ and $f(K)$ to produce the two genuine bounds, and enlarges each coefficient by one. The weighted statement applies the existing one-sided density transfer to exactly the same pushforward and image restriction. |

The source inspection did not run Lean. Build and axiom receipts for these files must be identified separately from the frozen 111-declaration result.

### First strict attempt

`HausdorffEmbedding` and `HausdorffPushforward` both exited zero with the source hashes shown above. `CompactImmersedMeasure` exited 1 after Lean could not determine the ordered type needed for a coefficient enlargement. Its raw error log has SHA-256 `a4582e1eccfd4191559430cc880bee2441346dd97d25568edb0f33c939414a65`. The dependent `ChecksHausdorff` was skipped. This run establishes the first two modules' strict compilation and leaves the compact consumer and five-declaration axiom check pending.

### Subsequent strict and Lake verification

The corrected compact consumer with SHA-256 `f2e8baf81ab64a123035737fa33282bfd0e80c53d80b1f44cfda8e85ceb2246b` passed. The raw strict check of all five declarations has SHA-256 `d3f834fb94d1a627648c95323079b9982c697c41cb181a8568a9e113de7ee8bf`. Independent parsing found every manifest root, each with exactly `Classical.choice`, `Quot.sound` and `propext`. The following eight-root Lake/strict gate passed all 14 commands, and its 119-root cumulative dependency report inspected every local proof body. This verifies the generic compact-image and weighted comparisons with the previously stated domains and measures.
