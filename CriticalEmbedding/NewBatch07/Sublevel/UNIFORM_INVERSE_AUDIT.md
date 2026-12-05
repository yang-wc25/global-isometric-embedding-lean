# Independent audit of uniform inverse estimates

The proposed CH4–CH5 graph fixes one compact parameter set $Q$, one compact source guard $K$, one forward family $f:P\times E\to F$ and one candidate inverse $G:P\times F\to E$. The initial audit concerns the signatures in `UNIFORM_INVERSE_BLUEPRINT.md`, registered under Issue 1 comment `7443125081`. At this stage the new declarations have no compilation or axiom receipt.

## Where a single constant is obtained

1. Form $\Gamma=\{(p,f(p,x)):p\in Q,\ x\in K\}$. It is the continuous image of the compact product $Q\times K$. At **each point of this same set**, the assumed joint $C^1$ germ of $G$ on $P\times F$ yields a neighborhood on which $G$ is Lipschitz. The compact local-to-global theorem yields **one** $L$ on $\Gamma$. For fixed $p\in Q$ the two points $(p,y_1),(p,y_2)$ belong to $\Gamma$ whenever $y_1,y_2\in f_p(K)$, and their product distance equals $d(y_1,y_2)$. Hence the same $L$ works on every $f_p(K)$. This function-level result applies to any real normed parameter space, including infinite-dimensional spaces. It uses no probability measure on $P$ and no convexity of either compact set. It does not require an inverse identity to estimate $G$.
2. For the measure estimate one additionally needs $G(p,f(p,x))=x$ for **all** $p\in Q$ and $x\in K$. Fix the Haar normalization $\kappa>0$ for the reverse map between the two given equal-dimensional intrinsic spaces, and put $d=\dim_{\mathbb R}E$. For each tested $p$, $f_p$ is continuous on $K$ by restriction of the one forward family, so it is measurable for $\mu|_K$ in the almost-everywhere sense required for the pushforward. The fixed choices give $C=1+\kappa L^d>0$ **before** quantifying over $p$, and $(f_p)_*(\mu|_K)\le C\nu$ for every $p\in Q$.
3. For the weighted statement, compactness of $Q\times K$ supplies one finite $D$ bounding the actual continuous nonnegative density $\rho(p,x)$. The source measure for parameter $p$ is $(\mu|_K).\mathrm{withDensity}(x\mapsto\rho(p,x))$, and its pushforward is taken by that same $f_p$. A common positive coefficient is $1+DC$. No value or measurability of $f_p$ or $\rho(p,\cdot)$ outside $K$ enters the conclusion. $C$ and $D$ may depend on the fixed data. A sequence of changing guards, measures or families would require a further common-control argument.

The parameter is fixed when taking the pushforward. No conclusion about a joint law on $P\times F$ or a random chart follows from these fiberwise inequalities. The same-dimensional Haar hypothesis concerns $E$ and $F$; the sampling model on a given manuscript host still needs an intrinsic realization.

## Smooth slices and joint continuity can fail to give a uniform measure bound

Take $P=E=F=\mathbb R$, $Q=[0,1/4]$, $K=[-1,1]$, and Lebesgue measure on source and target. Define $G_0(y)=y$ and, for $p>0$,

\[
 G_p(y)=y+p\arctan(y/p^2),\qquad f_p=G_p^{-1}.
\]

Use $G_{|p|}$ and its inverse to extend the families to negative parameters. Each $G_p$ is a smooth increasing diffeomorphism: its derivative for $p>0$ is $1+1/[p(1+(y/p^2)^2)]$, and the perturbation of $y$ is bounded. Each $f_p$ is also smooth. At $p=0$ the two families are the identity. For positive $p$ joint continuity of $f_p$ follows from the inverse function theorem applied with the parameter fixed as a coordinate. At zero the uniform bounds $|G_p(y)-y|\le\pi p/2$ and $|f_p(x)-x|\le\pi p/2$ give joint continuity of both families. All guarded inverse identities therefore hold even at the limit parameter.

For $0<p\le1/4$ take $T_p=[0,p^2]$. Its full inverse image under $f_p$ is $G_p(T_p)=[0,p^2+\pi p/4]\subset K$. Thus

\[
 \frac{(f_p)_*(\mu|_K)(T_p)}{\nu(T_p)}
   =\frac{p^2+\pi p/4}{p^2}=1+\frac{\pi}{4p}\longrightarrow\infty.
\]

The same ratio tests the Lipschitz quotient of $G$ on the two points $(p,0),(p,p^2)$ of $\Gamma$, both converging to $(0,0)$. There is no common inverse Lipschitz constant even in a neighborhood of that point. This identifies precisely the missing premise: the joint $C^1$ germ of $G$ there. Replacing it with joint continuity and pointwise-in-$p$ smooth slices would invalidate the proposed conclusion.

## Boundary cases

* If $Q$ is empty, the universal assertion about $p$ is vacuous. If $K$ is empty, the graph and every restricted source measure are empty. Either case admits positive measure coefficients.
* If $d=0$, the natural power is $L^0=1$ even when $L=0$. The two one-point spaces may still carry different positive Haar masses. If $d>0$ and $L=0$, the left inverse forces each tested guard to have at most one point whenever $Q$ is nonempty. Such a guard has zero Haar mass.
* A density that vanishes identically gives zero weighted mass. The expression $1+DC$ remains strictly positive when $D=0$. The regularity hypotheses permit arbitrary behavior outside the guarded source product and outside the neighborhoods of the inverse graph used in CH4.

## Examination of the source declarations

The actual `exists_uniform_inverse_lipschitz_on_compact_images` declaration has no measurable structure or finite-dimensional hypothesis on any of its three spaces. Its proof forms the stated compact graph and obtains $L$ there before introducing the parameter. `LipschitzWith.prodMk_left` then specializes the bound to the same parameter slice with multiplicative factor one. The initial reviewed `UniformInverseLipschitz.lean` SHA-256 was `3713dddcf75c95912bcc691e3ac1f339938853665e1c7b9d1a1e73f349f1fd04`.

The actual `exists_uniform_inverse_family_measure_bound` calls the Haar comparison and CH4 before it introduces $p$. It supplies the same $G_p,f_p,K$ to the left inverse and measure comparison. `exists_uniform_inverse_family_weighted_measure_bound` first instantiates the raw result with the same $Q,K,f,G,\mu,\nu$, then bounds the one density on $Q\times K$, and only then introduces $p$. These two declarations add finite-dimensional and Borel hypotheses to $E,F$ alone. The initial reviewed `UniformInverseMeasure.lean` SHA-256 was `adeaa5ac00be1fc434d0ab3dbe994cfe2b11dead2209f4abf7566fc31dc2c4af`. These hashes identify the source review phase. The separate strict runs will determine the kernel status for the final sources.

### First strict attempt

`UniformInverseLipschitz` exited 1 at the final specialization by `LipschitzOnWith.comp`. Lean displayed two different inherited pseudometric structures in the source and expected types of the same fixed-parameter bound. The raw error log has SHA-256 `c408dcd434df05a2a82d5c7ce21751d770b2d7f56b449bf7bcd587d60df6b31d`. The dependent `UniformInverseMeasure` and `ChecksFifth` commands were skipped. This attempt verified zero new declarations. The separate successful 111-root workspace refresh concerns the earlier packets.

### Subsequent strict verification

The revised CH4 proof specializes the compact-graph bound pointwise and simplifies the extended distance of two products with the same first coordinate. Both uniform-inverse modules and `ChecksFifth` subsequently exited zero with warnings treated as errors. The recomputed CH4 and CH5 source hashes were `29e212be86cb39e0e5b3c0adf846ce8cbfe3daf347af87be97ba0bb63558befb` and `adeaa5ac00be1fc434d0ab3dbe994cfe2b11dead2209f4abf7566fc31dc2c4af`. Each matched its unchanged successful receipt. Independent parsing of the raw `ChecksFifth` output found all three and only the three manifest declarations. Each reported exactly `Classical.choice`, `Quot.sound` and `propext`. The raw output has SHA-256 `2934e8aed83a4a8ccc647372191c0e82a51a356443a215cb675795a923767d86`.

The subsequent eight-root gate passed all 14 Lake and strict commands, including the two uniform-inverse sources. The cumulative strict output contained all 119 roots and had SHA-256 `13f7264a56cfb6d880f3dcaf6f9e37a3faae2a751513e0bc70201498154bfd22`. Its kernel dependency graph identifies the raw measure theorem and the guarded density transfer as direct dependencies of the weighted family theorem.
