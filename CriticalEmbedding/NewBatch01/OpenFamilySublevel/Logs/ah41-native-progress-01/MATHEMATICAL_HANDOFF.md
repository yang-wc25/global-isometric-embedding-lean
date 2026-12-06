# AH40–AH41 mathematical handoff

## Verified objects and quantifiers

AH41 fixes the geometric family, the compact angular set `K`, the same Gram normalization `ν`, and one Haar measure `μ` before choosing an open material neighborhood `U` containing `p₀` and positive `C₀, ε, N`. It also returns `U × K ⊆ O`. The material space `D` is an arbitrary real normed space: the statement adds neither finite dimensionality nor completeness nor local compactness. The returned neighborhood can be smaller than the preceding AH17 neighborhood, and the new integer `N` need not equal a previously chosen exponent denominator.

The proof invokes AH17's estimate on compact material subsets. For each natural index `k`, its candidate window is the old neighborhood intersected with the ball of radius `1/(k+1)`; its candidate numerical triple is `(k+1, 1/(k+1), k+1)`. If every such window failed, choose only a material parameter `pₖ` where its universal unit-quadratic estimate fails. These parameters converge to `p₀`. The set consisting of their range and the limit is compact and remains in the old neighborhood. AH17 gives this one compact set, with the same fixed `μ`, constants `B, ε*, A`. For sufficiently large `k`, the candidate coefficient is at least `B`, its threshold is below both `ε*` and `1`, and `A ≤ k+1`. On this threshold range, the real-power comparison gives
`B * t^(1/A) ≤ (k+1) * t^(1/(k+1))`.
Thus the supposedly failing universal estimate holds. Only the convergent sequence and its limit are asserted compact; no closed-ball compactness is used.

## From an actual physical witness to the second-host estimate

AH40 fixes the second coordinate equivalence `e` and its continuous linear coordinate map `L`. For positive `b, M`, define
`m = b / (((1 + ‖L‖) * M)^2)` and `s = (N : ℝ)⁻¹`.
If the original physical quadratic form `Q` has an actual witness `v` with `‖v‖ ≤ M` and `b ≤ |Q v|`, the outer-product coordinate bound and the operator-norm inequality imply
`m ≤ homogeneousCoefficientNorm (Q.comp e.toLinearMap)`.
In particular this coefficient norm `λ` is strictly positive.

The actual Lean proof normalizes to `λ⁻¹ • Q` and uses the set inclusion
`{z ∈ K | |Q (ν (p,z))| ≤ t} ⊆ {z ∈ K | |(λ⁻¹ • Q) (ν (p,z))| ≤ t/m}`.
It applies the unit estimate at threshold `t/m`. If `0 < t < m*ε`, that threshold lies in `(0,ε)`; real-power algebra gives the bound
`μ {z ∈ K | |Q (ν (p,z))| ≤ t} ≤ ofReal ((C₀*m^(-s))*t^s)`.
The theorem retains the same `ν, μ, T, K, N`. The witness can vary with the tested parameters and quadratic form; no continuous or measurable choice is assumed.

AH41's anonymous SecondHostConsumer first retains all of `U,C₀,ε,N` and the unit estimate, and then calls AH40 with `T=U` for each positive `b,M`. Neither `U` nor its closure is required compact.

## Admission of the actual comparison records

The geometric application must place all tested records in this same returned `U`. A trajectory converging to `p₀` is a sufficient special case, by openness, but the paper's fixed small comparison radius does not imply that every allowed comparison converges to the original record as the scale decreases. The direct obligation is uniform admission into `U`, with one scale/radius choice for every simultaneously tested position and comparison.

The existing finite-window reserve in `Installation/UniformMargins.lean` can transport a genuine reference guard contained in `U` to installed and moving records once the actual drift and size bounds are supplied. Membership in AH17's older, larger neighborhood alone is insufficient. A fixed-radius comparison family must choose its reference guard and reserve inside the new `U`. No new wrapper theorem for a convergent trajectory is needed.

Original owner #6 still supplies the actual full determinant Hessian, physical directions/frames, and uniform positive witness lower and upper bounds. Original owner #7 supplies the real comparison records, the required common guard, and the estimates admitting all those records. Original owner #8/B07 supplies the actual sampling law, density and normalization factors, and the two-label event and threshold conversion. None of those geometric or probabilistic producers is assumed completed by AH40 or AH41.

## Evidence status of this handoff

At the preparation of this document, AH40's strict author producer, All, and fresh public-query gates have completed; AH41's strict author producer, anonymous consumer, All, and Checks have completed. Both public theorem queries list only `propext`, `Classical.choice`, and `Quot.sound`. The separate independent batch is still queued. AH40's NativeConsumer and Checks have not yet run: their published AH38 prerequisite hit an external 240-second limit in attempt04, with no Lean diagnostic and no successful artifact. The actual records, including that failure, remain unchanged. Lake preflight and build scripts are prepared but not executed. This handoff does not assert publication of the canonical new Lean sources or completion of Theorem 1.
