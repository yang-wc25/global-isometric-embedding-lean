# Independent review of finite normal coefficients and absolute shape rows

## Normalization and the finite position

Write $Q_F(v,w)$ for the actual normal projection of $D^2F(v,w)$ at
the observation point. For each of the given ambient columns $U_i$, the
absolute row is the entire bilinear operator
$S_i(v,w)=\mu^{-1}\langle U_i,Q_F(v,w)\rangle$. The donor definition
`dividedRowError` subtracts a modeled term. With its model coefficient
zero, it gives exactly $S_i(v,w)$ for arbitrary $v,w$. No comparison
with a previous installation enters this specialization. If $U_i$ is
normal throughout the observed window, self-adjointness of the normal
projection permits using the raw Hessian in this contraction. Its
regularity then follows from $F\in C^{k+2}$ and $U_i\in C^k$ even when
the uncontracted projector is discontinuous at a change of rank.
[Donor definition](../Installation/DonorJets.lean) ·
[Projected-array audit](PROJECTED_NORMAL_AUDIT.md).

For the actual displacement $N=\sum_{i\in s} c_iU_i$, both ordered
terms of the differential Gram give

$$
  \mu^{-1}\operatorname{normalMixedTensor}(F,N)
       =-2\sum_{i\in s} c_iS_i.
$$

For the manuscript's $\mu>0$ the physical update is $F+\mu N$. Its
metric difference divided by $\mu^2$ is the expression on the left plus
the full self-Gram of $DN$. Each absolute row already includes one inverse
$\mu$. The displayed identity between the linear terms also admits
$\mu=0$ in Lean, where the inverse and both sides vanish. The empty
family gives zero even as
a literal mixed tensor, for an arbitrary comparison map.
[Independent checks](Normal/FrameChecks.lean).

Normality on the open window and differentiability of the actual
constituents permit differentiation of the orthogonality constraint.
For jets up to a specified order $k$, the coefficient is
$C^{\max(1,k)}$. With the actual rows already $C^k$, their derivatives
include the effects of the moving columns. The norm bound is the sum of
$2{k\choose d}\|D^dc_i\|\|D^{k-d}S_i\|$ over $i,d$. When both
factors have budgets $C_i,R_i$ at the same positive width $\delta$ and
grade $J$, the whole-window output has budget
$2^{J+1}\sum_{i\in s} C_iR_i$. This uses the exact equality
$\delta^k=\delta^d\delta^{k-d}$, valid for $d\le k$. The weighted
product estimate does not need $\delta\le1$ when the shape row itself
has already been paid at that width. At $k=0$ only the coefficient
and row values enter the price, while differentiability on the window
still underlies the identity.

For $F(t)=(t,t^2/2)$, $U(t)=(-t,1)$, $\mu=1$ and $c(t)=t$, the
absolute row on the unit direction equals one on the whole real line.
The true mixed strain of $cU$ equals $-2t$, with derivative $-2$ at
zero. A difference of the shape of $F$ and that of the unchanged $F$
would give zero even though this first jet is nonzero. The previously
defined `ShapeOperator.actualRow` represents a transported new-minus-old
shape, and each `NativeCircleRowJets.pairedRow` evaluates a chosen pair
of tangent vectors. [Shape difference](../Installation/ShapeOperator.lean) ·
[Circle rows](../Installation/NativeCircleRowJets.lean).

## Strength, adjoints and the image equation

With $U_i=EAe_i$, the $i$th coordinate of the row is the $i$th
coordinate of $A^*E^*Q_F/\mu$. Only a self-adjoint strength $A$ permits
replacing $A^*$ by $A$. For example, in the standard Euclidean plane
let $Ee_i=e_i$, let $A e_1=0$, $A e_2=e_1$, and test against $e_1$.
The second column pairing is one. Computing with $A e_1$ gives zero
instead. This explains the separate general and self-adjoint formulas.

The pinned manuscript identifies the rows of the attained strengthened
frame at lines 2521–2526 and 2575–2593. Lines 3057–3058 obtain the
strain $-w_0$ from $e_0=(\mathcal B^t)^+w_0/2$. Genuine membership
$w_0\in\operatorname{im}(\mathcal B^t)$ and injectivity determine the
half-coefficient uniquely there. The finite coefficient identity
computes the strain of the given columns and coefficients. The image
equation and the existence and compatibility of chart frames still need
geometric input. The higher source corrections at lines 3060–3079 retain
the spatial derivatives of the installed normal in the quadratic Gram.

The operator norm of the full bilinear form is used in the jet estimates.
Already for symmetric $2$-by-$2$ forms $A=\operatorname{diag}(1,0)$
and $B=\operatorname{diag}(0,1)$, the four operator norms of $A,B,A+B,A-B$
are all one. These values fail the Hilbert parallelogram identity.
On the actual image, injectivity permits recovering the unique
coefficient using a faithful finite Hilbert-coordinate reading. For
off-image projection and cross-chart quantitative estimates, the
manuscript uses its chosen tensor metric and the associated coordinate
norm comparison. [Earlier inverse audit](../Correction/Phase1/REUSE_AUDIT.md).

## Build evidence

The first Lake run compiled the four producer modules. In the empty-family
regression the simplifier timed out while synthesizing the additive structure
of the nested bilinear operator. The process exited one after 56.04 seconds.
Its error-recovery output for that regression includes `sorryAx`, so the
failed output supplies no successful check of the regression. The revised
proof fixes the normed instances, evaluates both operator slots and checks
the two derivatives of the zero displacement. All five original sources
and the runner were preserved. The failed raw log has SHA-256
`c2d7381557af3ca529ce67b6bdfb775fdf9057f5ae55bb4a3c875aff9582f220`.
[First receipt](Logs/frame-first/receipts.json) · [First Lake log](Logs/frame-first/lake.log).

The second Lake build finished all 3,770 jobs with exit zero in 7.32
seconds. Five separate strict Lean processes then compiled the five
frozen sources with warnings treated as errors. Their exit codes were
zero, in 13.07, 3.30, 12.15, 4.93 and 3.04 seconds. The source and
runner digests match the receipt, as do the SHA-256 values independently
computed from all six raw outputs.
[Second receipt](Logs/frame-second/receipts.json) · [Second Lake log](Logs/frame-second/lake.log).

The independent consumer issued thirteen distinct axiom queries. All
ten new producers, the empty-family regression and the two reused
results are present. Each query matches its original source line in the
Lake output and its declaration in the fresh strict output. Every
result lists precisely `propext`, `Classical.choice` and `Quot.sound`.
The final receipt digest is
`d308c2e67dc4f8049cacfb8c1e0baf49c4e5cc4f28671102ca2158679402dc4a`.
The raw Lake and consumer digests are
`ed71ec58c512a6b1b60b5d7dbbf8fc65b0b100cc140912289a46fa93f259b675`
and `efc74101ace96ecf7ff40fff5b3c0e9d95c54e0eb87bd2b031d029ecf4a2c08c`.
[Fresh strict checks](Logs/frame-second/strict-FrameChecks.log) ·
[Independent receipt](Logs/frame-audit.json) ·
[Per-declaration source scan](Logs/frame-source-scan.json) ·
[Recheck script](Verification/validate_frame_normal.py).
