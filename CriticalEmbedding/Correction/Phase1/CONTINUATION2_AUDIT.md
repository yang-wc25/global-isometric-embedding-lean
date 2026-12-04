# Independent review of the second correction checkpoint

The source is the prescribed-metric manuscript at commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`. The four modules below prove identities or estimates for the indicated operands. The global existence of a displacement satisfying both estimates at TeX 2597–2614 remains open.

## The polynomial curl

`GaussianPolynomialRows.lean` uses complex-linear operators on actual multivariate polynomials. For positive carrier $m$, the two factors `Real.sqrt (2*m)` multiply to $2m$. Applying the first derivative to the second forcing and subtracting the reverse order gives $D_bD_a^*-D_aD_b^*$ on the unknown. Its normal-ordered coefficients are $2m(b_i\overline{a_j}-a_i\overline{b_j})=imZ_{ij}$, including the diagonal trace. The corrected-row theorem uses the same polynomial $D$ and the original two forcings.

`HermiteFiniteCurlInverse.lean` constructs one complex-linear inverse on the actual total-degree subspace in coordinates where $Z$ is diagonal. Nonresonance is required for every occupation of total degree at most the cutoff. No higher occupation enters the proof. The finite tensor span includes a constant in dimension zero. In that dimension the sum of the eigenvalues is zero and the nonresonance hypothesis fails. Extending to a general complex unitary eigenbasis requires a map on the occupation representation which intertwines creation and annihilation. Direct substitution of complex coordinates into the real physical variable does not establish that map. Gaussian orthogonality, completeness and the physical Schwartz seminorm comparison at TeX 2661–2679 are additional obligations.

## The displacement and its derivative orders

`materialQuartic_velocity_and_comparison_bound` and `materialQuartic_return_bound_of_four` place the **same** `W := quarticPosition t A B C D` in the velocity and the comparison residual. The four velocity tables run through order $k+2$; each requires ordinary position regularity through $k+3$ on the open buffer. The proof restricts those tables to $k$ for the metric products. The estimates evaluate at one point and fixed coordinate vectors $u,v$. Uniform input prices across the entire chosen family, every required lower order, and the position supremum remain necessary for the manuscript's norm estimate.

At $h=t^2$, `quarticDefectCoefficient` is a family of four entire bilinear forms containing the true strains, induced metrics and symmetric cross terms. Its component bounds are supplied as hypotheses. The proof sums those four weighted errors and independently bounds all products of weights five through eight. There is no premise bounding the desired full updated residual. TeX 3235–3275 reserves a **total** loss of $1/40$ for each final term, including its factors. Charging $1/40$ independently to two velocity factors would use $1/20$ in their product. The numerical exponent lemmas consume the stated total budget. Establishing that budget requires the packet, mean and forced-return estimates.

## The true physical update

`PhysicalDefectBounds.lean` uses the original position $F$, the comparison position $\bar F$, their actual difference $F-\bar F=\mu W_{\rm err}$, and the same $V$ at $P=sF+s\mu V$. Both slots of each physical form are evaluated on the same chart differential and scaled by $s^{-2}$. The comparison residual uses $s\bar F,sV$. The history term is the negative symmetric cross of $sW_{\rm err},sV$, giving the factor $2$ at TeX 3278–3288. The current-defect equality is an input on the buffer. The new-defect estimate adds the smoothing and comparison prices to a derived history price $2\,2^k ab\lVert u\rVert\lVert v\rVert$. Uniform estimates for the original smoothing history and the identification of every material-chart input are still required.

## Kernel checks

The final successful runs in `validation/gaussian-polynomial-rows-direct-02.log`, `validation/native-finite-return-bounds.log`, `validation/quartic-low-defect-bounds.log` and `validation/physical-defect-bounds.log` end with `PROCESS_EXIT=0`. Their 5, 3, 3 and 3 public theorem checks respectively print only `propext`, `Classical.choice` and `Quot.sound`. The finite curl inverse's four checks have the same outcome in `validation/hermite-finite-curl-direct-02.log`. Definitions and earlier failed attempts contribute no theorem count.
