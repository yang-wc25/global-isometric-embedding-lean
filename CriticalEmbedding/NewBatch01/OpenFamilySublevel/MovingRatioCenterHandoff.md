# A moving irrational-ratio center inside one fixed angular guard

The manuscript fixes a positive quadratic irrational `α` on an elected ratio branch. Two retained endpoints bracket it, with a uniform transverse derivative bound between them. It continues the center where the ratio equals `α` as the material varies, and narrows the angular window when the finite transport depth increases. The infinite divisor condition is tested later at sampled sites. This note spells out the finite-window estimate needed to use one fixed angular Haar measure in AH41. [Pinned TeX, lines 2428–2441](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2428-L2441) · [Finite transport, lines 2739–2750](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2739-L2750)

**One arithmetic constant works for every numerator.** Take an irreducible integer quadratic with leading coefficient `A` and roots `α,α′`. For every integer `j ≠ 0` and every integer `k`, evaluating at `k/j` and multiplying by `j²` gives a nonzero integer. If `|k/j−α| ≤ 1`, factoring the polynomial gives

\[
 |j\alpha-k|\ \ge\ \frac{1}{|A|(1+|\alpha-\alpha'|)|j|}.
\]

If `|k/j−α| > 1`, then `|jα−k| > |j| ≥ 1/|j|`. Thus one may take `c = min(1, 1/(|A|(1+|α−α′|))) > 0`, independent of the material, `j,k` and the truncation.

**One geometric reserve precedes the finite depth.** For a label whose angular host is also used in the two-label test, work in the actual coordinates of that host. Write `R(p,z)` for the physical spectral ratio and `z_c(p)` for the continued center. The application needs `R(p,z_c(p)) = α` on the same elected branch, continuity of `z_c` at the reference material, and `z_c(p₀) ∈ int K` for the angular guard already chosen with the host. Use a common `L > 0` for the Lipschitz estimate in the coordinates being varied throughout the buffered branch. Fix the chart's angular Haar measure `μ` and take the material neighborhood returned for that measure. Choose `r > 0` so that the closed ball of radius `3r` about `z_c(p₀)` stays in the interior of that guard and in the chart where the estimate holds. By continuity and the common branch bounds, shrink the material neighborhood once so that `dist(z_c(p),z_c(p₀)) < r` there. The radius-`r` ball about every such center stays inside the same guard. If the ratio is expressed in joint angle/radius coordinates, require the corresponding product buffer and that its angular projection stays in this `K`.

For an integer `J ≥ 1` dominating the required finite denominators, take `r_J = min(r, c/(2LJ²))`. For every admitted `p`, every `z` within `r_J` of its center in these coordinates, **all integers `1 ≤ |j| ≤ J` and all `k ∈ ℤ`** satisfy

\[
 |jR(p,z)-k|\ \ge\ c/|j|-|j|Lr_J
 \ \ge\ c/|j|-c|j|/(2J^2)\ \ge\ c/(2|j|).
\]

On the same branch, `λ₊>0>λ₋` and `R(p,z)=λ₊/|λ₋|`. Thus `|jλ₊+kλ₋|=|λ₋| |jR(p,z)−k|`. To obtain a uniform lower bound `a₋ c/(2|j|)` for this unnormalized expression, one also needs a single `a₋>0` with `a₋≤|λ₋(p,z)|` throughout the admitted material and angular domain. For a bracket eigenvalue use `j=p_occ+1` and `k=q_occ+1` in the stated finite range. [Physical bracket and ratio, lines 2687–2696](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2687-L2696)

The paper samples by pushing a fixed smooth density in normalized ball variables into broad coordinates at the moving center, with scale `r_S h^σ`. For the paper’s fixed `σ>0` (line 3226) and `0<h≤1`, one has `h^σ≤1`. For a normalized ball of radius `R>0`, choose `R r_S≤r_J`, so its image has radius `R r_S h^σ≤r_J`. For a unit ball this requires `r_S≤r_J`. The sampling laws can then move while the AH41 reference `μ`, guard `K`, and already restricted material neighborhood stay fixed. The displayed divisor bound concerns that one label. AH41 supplies the separate quadratic sublevel bound on the fixed broad host. Passing to the sampled event still requires the joint density comparison, including its scale factor. [Pinned TeX, lines 2801–2829](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2801-L2829)

The positive radius returned by AH38 alone does not locate an externally specified ratio center inside its chart. Signed pencils (#6) must identify the branch and its physical ratio, installation (#7) must put the actual comparison records in the common buffered domain, and correction (#8) must identify the draws and their laws there. This is an application of the existing fixed-measure estimate. It introduces no claim, Lean interface or native result.
