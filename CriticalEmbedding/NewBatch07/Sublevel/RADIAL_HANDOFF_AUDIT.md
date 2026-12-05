# From a mixed polynomial coefficient to radial area

The fixed manuscript is `60a95780c6dbbfca98a43b67b6837965cf17ff1d`. This audit concerns TeX lines 2885–2894. Lines 2885–2889 use two one-dimensional interpolation estimates. Line 2890 gives the radial area exponent. Lines 2890–2894 then integrate over angles and use the laws of two sampled strata. The second stage requires additional hypotheses on the actual sampling law.

**Status at initial review.** The current `BivariateCoefficientSublevel.lean` source proposes generic bounds for a given nested polynomial. The first strict attempt for C3 was skipped when two prerequisite modules returned errors. The corrected C3 source was queued for compilation. The calculations below establish the mathematical substitution and record the inputs needed from the manuscript. Kernel results for the queued source must be read from its own subsequent receipts.

## The coefficient that the determinant construction must supply

Fix the reference point, chart, labels, other sampled data, and the two angular variables. In the same radial coordinates used by the measure, produce a single `B : Polynomial (Polynomial ℝ)` with horizontal variable $\alpha$ and outer, vertical variable $\alpha'$. Its actual evaluation must agree with

\[
 B(\alpha,\alpha')=p_z(k_0+c_1\alpha u+c_2\alpha' u').
\]

For the manuscript index take $n\ge2$, $j=2$ and $i=n-2$. The generic C3 input is `B.natDegree ≤ n` together with `(B.coeff 2).natDegree ≤ n`. The actual determinant construction must also identify the coefficient

\[
 (B.\mathrm{coeff}\ 2).\mathrm{coeff}\ (n-2)
   =\tfrac12 c_1^{n-2}c_2^2 D^2p_z(u)[u',u'].
\]

This identity uses the degree-$n$ part of the polynomial after the affine substitution. The monomial has total degree $n$, so $k_0$ cannot contribute a term to it. For a homogeneous degree-$n$ polynomial the coefficient of $s^2$ in $p_z(u+s u')$ is its second directional derivative at $u$ divided by $2!$. Evaluation of the inner coefficients at a fixed horizontal radius then gives the exact vertical coefficient `(B.coeff 2).eval α`. A degree bound on the outer polynomial alone controls only the vertical power. All signs and the factor $1/2$ belong in the actual coefficient identity.

The asymmetric homogeneous cubic $p(X,Y)=XY^2+3X^2Y$ checks the orientation. For arbitrary $A,B_0,a,b$, the coefficient of $xy^2$ in $p(A+ax,B_0+by)$ is $ab^2$ and that of $x^2y$ is $3a^2b$. Its second derivative along $e_2$ at $e_1$ equals $2$. The choice $a=-2$, $b=3$ gives $-18$ and $36$, respectively. These identities follow by direct polynomial expansion and were also checked in symbolic arithmetic. They concern this cubic example.

## The two thresholds and the exponent at line 2890

Assume $0<h\le1$, $\eta>0$ and $\varrho=h^{2\beta}>0$. Write $H=D^2p_z(u)[u',u']$ and set the angular threshold $\tau=h^{\eta/2}$. On the good angular set one needs the pointwise inequality $|H|\ge\tau$. Together with $|c_1|,|c_2|\ge\varrho$ the displayed coefficient identity gives the positive floor

\[
 m=\tfrac12\varrho^n h^{\eta/2}.
\]

The radial sublevel threshold in C3 is $T=C_0\varrho^n h^\eta$ with $C_0>0$. The actual measurable radial event must lie inside $[-R_x,R_x]\times[-R_y,R_y]$ and satisfy $|B(\alpha,\alpha')|\le T$ there. The fixed radii $R_x,R_y>0$ bound absolute coordinates with respect to the monomial origin. Write $\ell$ for the two-dimensional Lebesgue measure of this event and $D=\texttt{bivariateCoefficientLengthConstant}(n,R_x,R_y)$. For $\ell>0$, the C3 source statement `area_pow_mul_abs_bivariate_coeff_le`, applied at the actual area, gives

\[
 \ell^{2n}m\le DT,
 \qquad \ell^{2n}\le 2DC_0 h^{\eta/2},
 \qquad \ell\le(2DC_0)^{1/(2n)}h^{\eta/(4n)}.
\]

Zero area satisfies the same upper bound directly. The positive factor $\varrho^n$ cancels before taking the $2n$th root. If a fixed normalization gives $|H|\ge\kappa\tau$ on the good set, $\kappa>0$ enters the final prefactor as $(2DC_0/\kappa)^{1/(2n)}$. The generic bound applies to a measurable subset of the rectangular sublevel. For the whole rectangular polynomial sublevel, C3 obtains measurability from polynomial continuity. Each application uses one polynomial throughout both interpolation steps. Constants for the manuscript conclusion require common bounds for $n,R_x,R_y,C_0$ and the normalization over every allowed chart, label, angle, frozen sample and small $h$. The displayed power of $h$ uses the fixed degree $n$.

## Additional inputs for lines 2890–2894

1. The geometric construction must produce a uniformly positive norm for the actual Hessian quadratic in the chosen frames or a normalization with uniformly controlled factors. The angular finite-type estimate must apply to that quadratic and the actual broad angular measure. The bound required for the bad angles is $C_{\mathrm{ang}}\tau^s$ for a fixed $s>0$, uniformly over the frozen data at the chosen thresholds. A norm lower bound for the quadratic alone allows individual angular evaluations to vanish. Choose the small-$h$ range so $\tau$ lies in the established angular estimate's threshold range.
2. Establish the joint measurability of the event, the coordinate maps and the relevant sections. The good angles have the radial area above. The bad angles have at most the full bounded radial rectangle area, bounded by $4R_xR_y$. Finite broad angular mass and the common chart bounds allow integration of these two estimates. The resulting joint reference-measure bound is $C(h^{s\eta/2}+h^{\eta/(4n)})$.
3. Provide the actual joint law of the two surviving sampled strata, with the remaining data frozen as in the argument. Independence of the two stratum draws and a density upper bound $D_j h^{-d_v\sigma}$ for each **whole stratum** give a joint bound $D_1D_2 h^{-2d_v\sigma}$ against the reference measure. Equivalently an established joint domination of this strength suffices. Any coordinate changes and finite chart summations must have uniformly controlled factors. Deterministic radial sections can depend on both angles. The integration uses the joint density on each full angular–radial chart.
4. With $c_*=\min(s/2,1/(4n),1)$, each term of the reference estimate is at most $h^{c_*\eta}$ for $0<h\le1$. Multiplication by the density bound gives $C_P h^{c_*\eta-2d_v\sigma}$. Decay as $h\downarrow0$ additionally requires the scale inequality $2d_v\sigma<c_*\eta$.

The determinant identity, its frame-uniform Hessian estimate, the actual angular sublevel claim, the full stratum sampling law and the scale choices remain manuscript-specific proof obligations. The general coefficient and area declarations have no inputs describing sampled labels or a probability law for the mixed event.

## Subsequent strict verification

The corrected `BivariateCoefficientSublevel.lean` with SHA-256 `fe97c18512305964da24709d1063b822b941400043ff84d52a3abec225f46435` passed strict Lean compilation with warnings treated as errors. Independently recomputed source hashes matched the unchanged successful records for all four coefficient and fiber modules. The `ChecksThird` raw output reported exactly `Classical.choice`, `Quot.sound` and `propext` for every one of the 16 manifest declarations. Its SHA-256 is `5c3096efc43b6d1ff685d86750e3e1c0f9edf7d50b70703a84721b4cee0823fb`. The 104-root aggregate reported the same closure at every root. These records establish the generic C3 area result used in the substitution above. Instantiation at the manuscript determinant and the subsequent probability estimate still require the listed inputs.
