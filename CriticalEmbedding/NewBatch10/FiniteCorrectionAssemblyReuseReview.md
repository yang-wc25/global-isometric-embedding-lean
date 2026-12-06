# Finite correction assembly: parameters, placement and exact consumers

This is a source and mathematical handoff for the remaining actual Q04 construction. Original Correction #8 retains Q04.04–05 and its pure, mixed, mean and global-position producers. B01, B08 and the endpoint owners retain their existing interfaces. No new implementation node or Lean declaration is claimed. Theorem 1 remains OPEN.

The project source reference is `22fcd03a065211a384c9747eb23875d787b5e384`; the paper is fixed at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`. The configured globalEmbedding and Mathlib revisions remain `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` and `56a005855ea17e0b0958f73ec801ae140b0a1679`. Existing source declarations and mathematical consequences are distinguished below from the actual geometric inputs they require. This review adds no native compilation or axiom query.

## 1. The two norm estimates concern one actual position

For \(h=t^2\), take the same real fields
\[
 F_1=X,\qquad F_2=Y+P,\qquad F_3=Z+R,\qquad F_4=U,
\]
and
\[
 V=tF_1+t^2F_2+t^3F_3+t^4F_4.
 \tag{1}
\]
The desired conclusion contains both
\[
 \|V\|_\infty+\|dV\|_{v,k+2}\le C h^{2/5}
\]
and the full comparison-tensor estimate
\[
 \|h\bar D-\mathcal L_{\bar F}V-G(dV,dV)\|_{v,k}
 \le C h^{2+1/8}.
 \tag{2}
\]
The chosen sample, finite parameters, cutoffs, normal reconstructions and four positions must be the same throughout. The output grade \(k\) is fixed and finite before the operation. These statements do not supply one common smallness threshold or one choice of fields simultaneously for every natural grade. [Paper's actual estimate](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2597) · [Same realized operation in the iteration](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3360)

The existing `NativeVelocityTable` includes finite regularity of a position \(F\), but its numerical grade-zero bound is on \(DF\). Its higher entries concern \(D^j(DF)\). It contains no value bound for \(F\). Adding an arbitrary constant vector, or a locally constant vector on disconnected components, preserves all velocities and metric expressions while changing the height. This is an interface countercheck. The paper controls its explicitly constructed positions and does not make this arbitrary replacement.

| Existing original #8 declaration | What it already consumes or supplies |
|---|---|
| `norm_quarticPosition_le` | At each point, the value of the same (1) is bounded by \(\sum_{j=1}^4|t|^j\|F_j(x)\|\). It does not need a topology on the domain. |
| `weighted_quarticPosition_velocity_jet_le` | At any specified grade \(r\), the derivative of the same sum is controlled by the four corresponding velocity-table prices. Apply it at every \(0\le r\le k+2\) for the full finite table. |
| `materialQuarticLowDefect_bound_of_four` | The four actual full-tensor coefficient errors, their finite regularity and their material component bounds give the low-degree error. |
| `materialQuartic_return_bound_of_four` | For the same four smooth global fields, a material chart and four velocity tables through \(k+2\), it adds the low error to the explicit weights-five-through-eight tail and bounds the same comparison residual. |

The last conclusion is expressed for the material component evaluated on \(u,v\), with the explicit factor \(\|u\|\|v\|\) in the tail. A full tensor-norm estimate must supply the corresponding uniform estimates for all tangent arguments, or a justified finite-basis norm comparison. One fixed pair of arguments is insufficient. The existing `CriticalEmbedding.Convergence.Smoothing.weighted_bilinear_jet_norm_le` is a direct consumer: for the same smooth continuous-bilinear-valued field \(f\), positive weight \(v\), nonnegative \(C\), and all slot vectors \(u_1,u_2\),
\[
 v^r\|D^r(f(\cdot)(u_1,u_2))\|
 \le C\|u_1\|\|u_2\|
 \quad\Longrightarrow\quad
 v^r\|D^rf\|\le C.
\]
Identify the material components with the same field's genuine chart readings first. `chartTensorField_apply` records the exact scalar reading; the actual chart and its inverse differential must match the material expression. The full tensor field needs its stated smoothness, and on an open chart buffer one may use the ordinary derivatives corresponding to the within derivatives. No global tangent frame or dimension-dependent replacement family is required. [Full tensor jet consumer](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Convergence/Smoothing/TensorJetEvaluation.lean#L79) · [Same chart tensor readings](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Convergence/Smoothing/TensorSectionCoordinates.lean#L41) [Exact position sum](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Correction/Phase1/QuarticCorrection.lean#L63) · [Native velocity table and sum](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Correction/Phase1/NativeFiniteReturnBounds.lean#L19) · [Four actual tensor errors and combined consumer](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Correction/Phase1/QuarticLowDefectBounds.lean#L69)

## 2. Absolute placement comes from the actual construction

The paper's normalized position associated to a covector \(c\) and normal coefficient \(e\) is
\[
 V=\mu Jc+EAe.
 \tag{3}
\]
Its increment in normalized material coordinates is \(\mu V\). Value estimates for (3) use the actual reconstruction operators and their common bounds. They are not obtained by integrating a bound on \(dV\). [Actual position and strain](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2575)

The following are conditional prices for the same constructed packets on their prescribed guards. \(F_0\) denotes an incoming forcing-envelope price; \(d=\sqrt w\); \(\Delta\) is the mixed-symbol gap. Finite depth, grade shifts, reconstruction bounds and already selected window constants enter the constants.

| Actual constituent | Absolute placement input |
|---|---|
| Unit primary | Its covector carries \(w^2\), its carrier differentiation produces order \(w\), and reconstruction from that same covector gives a position of order \(w\). Its velocity is of order one before the reserved losses. |
| Pure response | After the final covector cutoff and reconstruction with the original forcing, the covector costs \(O(F_0d h^{-\eta})\) and the physical normalized normal placement costs \(O(F_0d^{-1}h^{-\eta})\). The corresponding true divided velocity costs \(O(F_0d^{-3}h^{-\eta})\). |
| Mixed response | The actual covector is \(w\mathsf a c_0\) and the actual normal coefficient is \(\mathsf a e_0\), with \(|\mathsf a|=1\). Pointwise, the position is bounded by \(\mu w\|J\|\|c_0\|+\|EA\|\|e_0\|\). The same inverse-gap and reconstruction bounds supply its placement price; the velocity costs \(O(F_0/(w\Delta))\). |
| Old slow normal | Its actual coefficient has the bounded-value table from the mean construction; its velocity pays the slow derivative scale \(b^{-1}\). |
| Fine primary and slow normal | Restore \(P=\sqrt{A_0}P_{\rm unit}\) and \(N_{\rm fine}=A_0N_{\rm unit}\), with \(A_0=w_1^{-3}h^{-e_*}\). Their position prices are \(O(w_2\sqrt{A_0})\) and \(O(A_0)\); the fine normal velocity costs \(O(A_0/d_1)\). |

The pure and mixed rows concern the actual compactly supported or extended positions. For mixed returns the forcing is compactly supported inside the pretested open inverse guard before zero extension and finite iteration. For pure returns the covector, reconstructed physical normal and residual travel together across charts. [Pure placement and cutoff](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2720) · [Primary covector and cutoff](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2752) · [Mixed actual position](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2931) · [Fine scale restoration](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3167)

Cutting a covector and reconstructing its normal from the original forcing is not the same as multiplying an already reconstructed position by a cutoff. B08's `projectedCovectorCoefficient_cutoff_of_forcing_support` identifies the difference when the cutoff is one on the topological support of the original forcing. Its norm theorem prices the difference by the actual row inverse, contraction, \(D\chi\), and \(c\). A bound on this difference must be added to the value bound of the original reconstruction; it is not an absolute bound on that reconstruction by itself. [Exact cutoff commutator and price](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch08/ForcingSupportedCutoff.lean#L24)

## 3. A supplied profile is not yet the actual packet

B08's `centeredProfile_jet_le` can be used at derivative order zero for the actual supplied Schwartz profile. Its `centeredPosition` is defined as \(d\,f((x-p)/d)\). The theorem `observationMultiplier_position_jet_le` at \(j=J=0\), on its open observation domain with \(0<d\le\ell\), gives
\[
 W(x,p)^K\|a(x)d f((x-p)/d)\|
 \le d A\,\operatorname{schwartzPacketPrice}(K,0,f)
 \tag{4}
\]
from the stated value table for \(a\).

That defined factor \(d\) cannot be silently changed to the paper's primary factor \(w=d^2\). Applying (4) requires an identity for the same actual position or a direct bound on that position by the same controlled envelope. Defining an arbitrary profile by dividing a position by \(d\) does not prove a uniform Schwartz-price bound for that profile. At value level the unit-modulus complex exponential of the real phase can be stripped when estimating the complex envelope. For the actual real wave, use \(\|\operatorname{Re}(e^{i\phi/w}U)\|\le\|U\|\) in its actual complexified ambient model. Velocity estimates must instead differentiate the actual phase, frame, reconstruction and cutoff and pay their real tables. [Actual centered profile](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch08/SchwartzPacketJets.lean#L51) · [Observation multiplier definition and theorem](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch08/ObservationMultiplierJets.lean#L25)

The sampled coefficient is also already defined:
\[
 c_{zj}=\sqrt m\,\sqrt{u_z\omega_{zj}},\qquad
 m=(a_{\rm grid}/d)^n=h^{n\delta}.
 \tag{5}
\]
Here \(u_z\) is the nonnegative intensity at the fixed site, and the same \(u_z\) is used for every angular stratum of that window. The fixed coefficient commutes with centered placement and multiplies the actual profile price. Its square is \(m u_z\omega_{zj}\). [Named sampled coefficient and actual homogeneity](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch08/SampledPacketPrices.lean#L25)

For the following absolute linear sum, fix one native coordinate chart, one window, one width \(d>0\), and one translated lattice with origin \(o\) and spacing \(0<a_{\rm grid}\le d\). The sites form a finite subset of that lattice, with its actual coordinate packet weight \(W\). Take an integer \(K\in\mathbb N\) with \(K>n\). Suppose each site has at most \(J\) angular nodes, with nonnegative weights of total at most \(\Omega\), and \(0\le u_z\le U_0\). Cauchy–Schwarz gives
\[
 \sum_j\sqrt{\omega_{zj}}\le\sqrt{J\Omega}.
\]
The paper's mass-augmented probability cubature has \(\Omega=1\). \(J=J(P)\) is finite and fixed after the angular moment order \(P\) is selected; it need not be independent of \(P\).

Suppose the same actual unit positions obey the common pointwise envelope bound
\[
 \|P_{zj}(x)\|\le A_{\rm pos}W(x,z)^{-K}
\]
for all retained sites and angular nodes. The existing native grid estimate, for \(K>n\), gives
\[
 m\sum_z W(x,z)^{-K}\le2\cdot5^n.
\]
Consequently
\[
 \left\|\sum_{z,j}c_{zj}P_{zj}(x)\right\|
 \le2\cdot5^n A_{\rm pos}\sqrt{J\Omega U_0}\,m^{-1/2}.
 \tag{6}
\]
This is that single lattice sum's \(h^{-n\delta/2}\) loss. For different charts, windows, lattices or repeated site records, first apply the estimate to each actual lattice and then pay the chart/window multiplicity or a proved common local-overlap bound. The constant \(2\cdot5^n\) cannot be copied unchanged to a union with arbitrary repetitions. It is not the neutral self-pair's mass-weighted estimate. Cross-site and cross-stratum terms retain both actual square-root coefficients. Their counts must be paid for the full tree or pairing. The proof may use the paper's coarser \(N_{\rm loc}\) bound instead, provided the same loss budget includes it. Finite sums of actual position values use `norm_sum_le`; B08 also has `weighted_finset_sum_jet_le` for the corresponding finite-jet sum. [Actual mass-weighted lattice estimate](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch08/NativeGridCounting.lean#L138) · [Finite packet-family sums](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch08/PacketFamilyJets.lean#L21) · [Probability law, strata and mass constraint](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2801)

## 4. Both widths fit the four coefficient prices

Keep the positive scales
\[
 0<v=w_2\le w_1\le1,\qquad
 d_2=\sqrt v\le d_1=\sqrt{w_1}\le b\le1.
 \tag{7}
\]
The last inequality \(d_1\le b\) follows from \(d_1/b=h^\gamma\), \(0<h<1\), and \(\gamma>0\). These comparisons justify the following bounds before the separately recorded inverse, amplitude and local-sum losses.

| Same field in (1) | Wavelength price and reason |
|---|---|
| \(X\) | Unit old-primary velocity has price \(1\), and its position has the extra \(w_1\). |
| \(Y+P\) | The old forced response has price \(w_1^{-3/2}\le v^{-3/2}\). The old normal's \(b^{-1}\le d_1^{-1}\) is smaller. The fine primary's amplitude is \(w_1^{-3/2}h^{-e_*/2}\); retain its small-exponent loss separately. |
| \(Z+R\) | The old third-order price is \(w_1^{-3}\). The fine response has price at most \(v^{-3/2}w_1^{-3/2}\). Both fit \(v^{-3}\). |
| \(U\) | Each forcing in \(Y^2+XZ\), \(YP+XR\), and \(P^2\) has price at most \(v^{-3}\); a unit response costs at most \(v^{-3/2}\). The fine slow normal has velocity \(A_0/d_1=w_1^{-7/2}h^{-e_*}\le v^{-9/2}h^{-e_*}\). Its position \(A_0\) is smaller in wavelength price. |

For a surviving wavelength \(w\ge v\), the pure position and velocity prices are bounded by the same coarser \(v^{-3/2}\) per forcing after the inverse factor is displayed. The mixed velocity factor \(w^{-1}\) is also at most \(v^{-3/2}\); its inverse gap is retained in the separate loss. The actual construction thus aims to give both the absolute position values and weighted velocities the four base prices
\[
 1,\quad v^{-3/2},\quad v^{-3},\quad v^{-9/2}.
 \tag{8}
\]
This comparison does not eliminate \(h^{-e_*}\), determinant-gap or grid-count factors. It separates them for the common tree and pairing budget below. [Paper's same four prices and placements](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3252)

## 5. Global gluing and physical height use exact values and germs

The existing `GlobalEmbedding.Paper.native_chart_gluing` works with an actual open chart cover \(e_i:M\rightharpoonup N\) and local values \(f_i:N\to V_{\rm amb}\) in one fixed real normed target. It assumes smoothness of the charts on their sources, smoothness of the local values on their targets, and
\[
 f_i(e_i x)=f_j(e_j x)
 \quad\text{for }x\in\operatorname{source}(e_i)
                  \cap\operatorname{source}(e_j).
 \tag{9}
\]
The two chart coordinates need not be equal. Both values must already be in the same ambient space. If local expressions represent different summands, form their prescribed smooth zero extensions and actual sum before comparing readings of that total field on overlapping charts. Distinct packets are not required to be equal to one another. The gluing theorem itself needs neither a finite chart index type nor compactness. [Exact chart gluing](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/NativeChartGluing.lean#L24)

After the same global continuous position has a uniform pointwise bound \(C\ge0\), Mathlib's `ContinuousMap.norm_le` converts it to the sup norm on a compact domain. Its version with the explicit nonnegative \(C\) covers an empty manifold too. No connectedness, orientability, path integral or diameter estimate is used. [Compact-domain norm](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/ContinuousMap/Compact.lean#L193)

Returning an actual normalized increment to the physical atlas is a further existing consumer. `native_germ_value_and_derivative` requires, for \(s>0,\mu\ge0\), the same neighborhood identity
\[
 \operatorname{actual}(y)
  =(s\mu)\operatorname{native}
       \bigl(s^{-1}(\operatorname{transition}(y)-c)\bigr)
 \quad\text{near }z.
 \tag{10}
\]
Put \(w_0=s^{-1}(\operatorname{transition}(z)-c)\). Assume that the transition is differentiable at \(z\) and the native representative is differentiable at \(w_0\). If the native value and derivative at \(w_0\) are bounded by \(A\tau\) and \(B\tau\), and the transition derivative at \(z\) by \(T\), it proves the actual value bound \(A(s\mu)\tau\) and derivative bound \(BT\mu\tau\). Equality only at \(z\) would not justify the derivative statement. The scalar \(\tau\) here is the input price, such as \(h^{2/5}\); it must not be confused with the quartic polynomial parameter \(t=\sqrt h\).

The global `intrinsic_budget_of_native_germs` also assumes \(s(p)>0,\ \mu(p)\ge0\) for every parameter \(p\), and \(\tau(p,j)\ge0\) for every parameter and step. Its quantifier order is
\[
 \forall x\;\exists\,O,A,B,T\;
 \forall p:P\;\forall j:\mathbb N\;\forall z\in O\;
 \exists\,(\text{material chart},\text{native representative},c).
 \tag{11}
\]
The open preferred window contains the preferred coordinate of \(x\). Only the observation coordinate (z) ranges over (O). The constants precede the parameter \(p\), step \(j\), and point \(z\). The actual material chart belongs to the maximal smooth atlas, the overlap source contains \(z\), and the same physical increment satisfies (10), native differentiability at the indicated point, the two native bounds, and the transition bound. Atlas membership and the overlap condition provide differentiability of the actual transition. Compactness and the fixed auxiliary metric then yield one global nonnegative constant for the actual value and tangent-operator norms. There is no compactness assumption on the parameter type \(p\). [Same physical germ and ordered global budget](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Endpoint/NativeHeightBudget.lean#L22)

Uniformity over the prescribed low comparison class is an input to the actual packet construction and its finite tables. Compactness for each separately fixed incoming comparison does not automatically produce a common threshold over all comparisons. The constants may depend on the finite normalized input ceilings purchased before the operation; they cannot absorb subsequently varying \(h\), a shrinking \(b\), or uncontrolled unscaled high derivatives. B01's existing physical-input review records the fixed physical atlas, buffered local counts and this uniformity distinction. [Existing atlas and local-count review](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch01/StressChartTransport/Logs/physical-input-review-01/sampling-lll.md) · [Existing common-threshold review](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch01/StressChartTransport/Logs/physical-input-review-01/uniform-h0.md)

## 6. The order of finite choices is feasible

This numerical check consumes the actual loss estimates; it does not construct the response operators or their common geometric class. Work with
\[
 0<a\le2^{-15},\quad n\ge1,\quad
 g_0=\frac{2a}{625},\quad e_*=\frac a{32},\quad \gamma\ge g_0.
\]
The \(n\ge1\) case is the one used by the large-dimension application. The sublevel exponent \(c_*\) is positive and the angular/radial dimension \(d_v\) is nonnegative.

First choose finite primary and forced depths \(S,L\) with \(Sg_0,Lg_0>4\). For exactly these displayed strict inequalities the least integers are
\[
 S_{\min}=L_{\min}
  =\left\lfloor\frac{1250}{a}\right\rfloor+1.
 \tag{12}
\]
For example, at \(a=2^{-15}\) this is \(40960001\). This illustrates finiteness, not a claim of an efficient implementation or an absolute depth uniform as \(a\downarrow0\).

After these depths, count the actual finite trees and their pairings. A weight-at-most-four tree has at most four leaves and three binary products. Each forced node uses at most \(L\) applications, and a pairing has at most eight leaves. Choose finite integers \(C_1,C_2\ge1\) dominating the actual inverse and index counts. The desired bound before the separately displayed fine amplitude is
\[
 C_1(\eta+2n\beta)+C_2n(\beta+\delta+\nu).
 \tag{13}
\]
The maximum is over whole trees and pairings. It is not a bound obtained by multiplying already coarsened final estimates.

The fact that the count is independent of the requested derivative grade needs the earlier actual operator estimates. The frozen pure response pays one \(h^{-\eta}\) per application and raises the required input seminorm. The weighted mixed inverse pays one unpaired \(\Delta^{-1}\) per application; the additional inverse factors in high derivatives are accompanied by the small weighted derivative ratios. B10's existing inverse-scope and constant-symbol-normalization handoffs already distinguish these statements. An unweighted derivative of the mixed inverse does not have the single-gap estimate. Taking further material or angular derivatives at fixed primary depth differentiates the same finite-degree operator family, whose positive finite spectral floor was fixed after \(S\). Increasing the construction depth \(S\) itself can introduce new divisors up to the new cutoff and require a new common floor and a smaller window \(r_S\). [Existing inverse scope](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch10/InverseDerivativeScopeAudit.md) · [Existing normalized inverse reuse](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch10/NormalizedInverseReuse.md)

Choose
\[
 0<\eta<
 \min\left(\frac{g_0}{8},\frac{e_*}{8C_1}\right).
\]
Next set \(\beta=\delta=\nu=\sigma=\alpha\), with \(0<\alpha\) strictly less than all six bounds
\[
 \frac a{8192},\quad
 \frac{g_0/4-\eta}{2n},\quad
 \frac{g_0-\eta}{2n+2},\quad
 \frac{\eta}{36n+1},\quad
 \frac{c_*\eta}{36n+2d_v},\quad
 \frac{e_*/2-C_1\eta}{2nC_1+3nC_2}.
 \tag{14}
\]
Every numerator and denominator is positive under the stated choices. The six bounds respectively ensure
\[
\begin{gathered}
 2\beta<a/4096,\qquad \eta+2n\beta<g_0/4,\\
 \gamma-\nu-\sigma>2n\beta+\eta,\\
 \eta-\sigma>12n(\beta+\delta+\nu),\qquad
 c_*\eta-2d_v\sigma>12n(\beta+\delta+\nu),\\
 C_1(\eta+2n\beta)+C_2n(\beta+\delta+\nu)<e_*/2.
\end{gathered}
\]
Thus the pure and mixed \(L\)-step gains are strictly greater than three powers of \(h\). For example \(L(\gamma-2n\beta-\eta)>(3/4)Lg_0>3\).

If rational choices are desired, no rationality of \(a\) or \(c_*\) is necessary: for any positive upper bound \(U\), the number
\[
 \frac1{1+\lceil U^{-1}\rceil}
\]
is a positive rational strictly less than \(U\). Apply it to the positive minima at each stage. This is an explicit mathematical choice, not a newly compiled Lean witness. [Actual count and strict parameter requirements](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3195)

## 7. Late orders and input reserves come after the exponents

The old and fine mean errors have different prefactors:
\[
 h,\qquad h^2A_0=h^{2-3a-e_*}.
\]
Accordingly set
\[
 T_o=\frac98,\qquad T_f=\frac18+3a+e_*=\frac18+\frac{97a}{32}.
\]
The displayed paper requirements are
\[
 (Q+1)g_0,\ (P+1)\sigma,\ N\delta>T_o
\]
at old width, and
\[
 (Q+1)\beta,\ (P+1)\sigma,\ N\delta>T_f
\]
at fine width, where each of the three listed quantities must exceed its threshold.

For the chosen exponents, the exact least nonnegative integers satisfying just these displayed strict power requirements are:

| Order | Old width | Fine width |
|---|---|---|
| \(Q\) | \(\lfloor T_o/g_0\rfloor\) | \(\lfloor T_f/\beta\rfloor\) |
| \(P\) | \(\lfloor T_o/\sigma\rfloor\) | \(\lfloor T_f/\sigma\rfloor\) |
| \(N\) | \(\lfloor T_o/\delta\rfloor+1\) | \(\lfloor T_f/\delta\rfloor+1\) |

Here \(T_f<T_o\) because \(a\le2^{-15}\), while
\[
 \frac{T_f}{\beta}>\frac{1024}{a}
   >\frac{5625}{16a}=\frac{T_o}{g_0}.
\]
Thus if the two widths share \(Q,P,N\), fine width controls \(Q\), and old width controls \(P,N\). The least common choices for those particular power tests are
\[
 Q=\left\lfloor T_f/\beta\right\rfloor,\quad
 P=\left\lfloor T_o/\sigma\right\rfloor,\quad
 N=\left\lfloor T_o/\delta\right\rfloor+1.
 \tag{15}
\]
The \(Q,P\) formulas have no extra \(+1\) because their exponents already contain \(Q+1,P+1\). If further construction requirements impose a larger order, take the maximum. No global optimality over all parameter choices is asserted.

A cutoff order \(N'\) can be chosen as \(\lfloor B_{\rm tail}/\nu\rfloor+1\) once the actual finite family of tail requirements has provided a common nonnegative exponent \(B_{\rm tail}\). The paper does not list a single absolute minimal \(B_{\rm tail}\), \(N'\), or Schwartz input grade. Those numbers depend on the selected finite derivative orders, products and inversion seminorms.

For the actual mean recurrence, B01 already records the combined reserve: if spatial quadrature needs \(M=N+n+1\) derivatives and the output observation grade is \(l\), set
\[
 R_0=Q+\max(M,l+1),\qquad R_j=R_0-j.
 \tag{16}
\]
Each coefficient \(d^jt_j\) is expanded only to \(Q-j\); the identity \(R_j+r=R_{j-r}\) pays the source derivatives in its recurrence. The actual primary, reconstruction and geometric inputs may require further finite reserves. Increasing \(P\) changes a finite number of angular strata and its constants, which are fixed before choosing \(h\). It does not increase the number of leaves in the allowed response trees. After all finite orders and input ceilings have been selected, shrink \(h\) to absorb their constants in the already strict margins. [Paper's late choices](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3239) · [Existing combined coefficient reserve](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch01/StressChartTransport/Logs/poisson-mean-review-03/HANDOFF.md#L157)

## 8. Preserve the budget for a complete pairing before coarsening

The fine amplitude is restored outside the normalized intensity construction. Through the fourth-order position each term has at most one factor \(A_0\) (two fine primary factors each contribute \(\sqrt{A_0}\)); the quadratic metric tail therefore has at most \(A_0^2\). Its wavelength factor \(w_1^{-6}\) is already included in the four-group wavelength accounting. Its extra small-exponent cost is at most \(2e_*\).

Together with the whole-tree and whole-pairing loss \(<e_*/2\) from (13), the additional small-exponent loss is strictly less than
\[
 \frac52e_*=\frac{5a}{64}
 \le\frac5{2097152}<\frac1{40}.
 \tag{17}
\]
In particular, do not first replace each of two velocity factors by a bound with loss \(1/40\), multiply, and then describe the resulting pair as having loss \(1/40\). That operation only gives \(1/20\). The finer counts and fine-amplitude factors must be retained until the pair has been priced, and only then enlarged to the paper's common \(1/40\).

For the packaged scalar-price consumer, denote the four still uncoarsened velocity prices by \(\rho_1,\rho_2,\rho_3,\rho_4\), in the same order as \(F_1,F_2,F_3,F_4\). The exact named expression is
\[
\begin{aligned}
 \operatorname{quarticTailPrice}(t,\rho_1,\rho_2,\rho_3,\rho_4)
 ={}&|t|^5(2\rho_1\rho_4+2\rho_2\rho_3)\\
 &+|t|^6(2\rho_2\rho_4+\rho_3^2)
   +|t|^7(2\rho_3\rho_4)+|t|^8\rho_4^2.
\end{aligned}
\]
The four actual velocity tables imply \(\rho_j\ge0\) by their grade-zero entries. The price function alone accepts arbitrary real arguments and does not impose that property. If \(\rho_j\) has loss exponent \(\lambda_j\), the six scalar products used here need
\[
 \lambda_1+\lambda_4,\ \lambda_2+\lambda_3,\
 \lambda_2+\lambda_4,\ 2\lambda_3,\
 \lambda_3+\lambda_4,\ 2\lambda_4\le1/40.
\]
A direct joint estimate for a pair, using relations between its two factors, does not automatically bound the product of independently chosen scalar prices. In that situation use the exact actual quartic expansion and estimate its pairs before summing. Both routes retain the same positions. In the packaged route the multiplier \(2^k\) applies to this high-order tail, while the low coefficient-error price is separately \(\sum_{i:\mathrm{Fin}\,4}|t|^{i+1}e_i\). [Named tail-price polynomial](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Correction/Phase1/NativeFiniteReturnBounds.lean#L73) · [Actual ordered pairings and tail bound](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Correction/Phase1/NativeQuarticTail.lean#L19)

Once those actual prices have been obtained, the final arithmetic is already formalized. With \(\theta=a+2\beta\) and \(v=h^\theta\), the existing `quartic_velocity_power_bound` handles
\[
 h^{j/2-1/40}v^{-3(j-1)/2}\le h^{2/5}
 \quad(j\ge1),
\]
while `quartic_metric_power_bound` handles
\[
 h^{j/2-1/40}v^{-3(j-2)/2}\le h^{2+1/8}
 \quad(j\ge5).
 \tag{18}
\]
Their hypotheses are \(0<h\le1\), \(a\le1/32768\), and \(2\beta<a/4096\). They do not select the exponents or construct the actual fields.

For an independent arithmetic check, the conditions give \(\theta<1/30000\). The successive exponent increment is \(1/2-3\theta/2>9999/20000\). The minimum velocity exponent is \(19/40\), exceeding \(2/5\) by \(3/40\). The minimum tail exponent is
\[
 \frac{99}{40}-\frac92\theta
 >\frac{49497}{20000}
 =\frac{17}{8}+\frac{6997}{20000}.
\]
These are margins for the displayed coarse bounds; they do not pay any missing inverse or overlap input. [Already proved final powers](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Correction/Phase1/QuarticExponents.lean#L21)

For example, if the same actual four positions have pointwise bounds
\[
 \|F_j(x)\|\le K_j h^{-1/40}v^{-3(j-1)/2},
 \quad K_j\ge0,
\]
then `norm_quarticPosition_le` with \(t=\sqrt h\), followed by (18), gives
\[
 \|V(x)\|\le(K_1+K_2+K_3+K_4)h^{2/5}.
\]
The same conclusion for every weighted velocity grade follows from the corresponding existing sum theorem and its four actual tables. The low residual is the sum of the four actual coefficient tensors with weights \(t^{i+1}\); its norm price is \(\sum_{i:\mathrm{Fin}\,4}|t|^{i+1}e_i\). Each prepriced whole high-order pairing is handled by the second inequality in (18); the existing complete quartic expansion retains all of them through weight eight. Finite Leibniz factors may depend on the fixed grade and are part of the already chosen constants.

## 9. Remaining actual inputs and verification status

The remaining obligations are the actual primary, pure and mixed placements and their uniform input-output estimates on the prescribed comparison class; the full signed physical mean and same-sample discrete comparison; the finite tree and pairing counts; the same geometric chart and transport data; and the complete four coefficient-error tables. Their role is to produce (1) and all the inputs of the already named consumers simultaneously, with the paper's order of choices. Pointwise inverse existence, a profile name, or a conditional norm consumer does not supply these inputs.

No new B10 wrapper, global frame, connectedness assumption, orientability assumption, arbitrary height normalization, or replacement wave family is proposed. Original Correction #8 and the existing supporting owners retain these nodes. This handoff continues the preceding mean and finite Gaussian reviews. It records exact reuse and interfaces for the next actual assembly work. [Reviewed mean construction and scale restoration](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch10/MeanCorrectionReuseReview.md)

B10's accepted total remains 106 names (89 theorem declarations and 17 definitions). This review has not executed Lean, Lake, a type query or an axiom query. Historical R3/R4 remain UNKNOWN, and original full-main R5 remains UNEXECUTED. The original Lean working copy, toolchain and shared compilation lock have not been restored; this packet's dated recovery record distinguishes the reachable execution service from those missing native assets. Read-only recovery diagnostics do not count as Lean validation. Theorem 1 is still OPEN; work on its actual dependency chain continues.
