# Independent review of the smooth physical hitting time

## The selection on an open parameter set

The scalar theorem assumes a complete real normed parameter space P. On an open set O, each parameter p has a time u in (L,R) at which f(p,u)=α, with a common inverse estimate on [L,R]. Smoothness of f and a nonzero time derivative are required at the hit. The estimate itself gives uniqueness on the closed interval. Choosing this hitting time on O and extending the function by zero elsewhere defines a single function τ on P.

To prove continuity at p, use the fixed time τ(p) in the inverse estimate for each nearby v in O. This yields |τ(v)−τ(p)|≤|f(v,τ(p))−α|/μ. The right side tends to zero by continuity of f at (p,τ(p)) and the equation there. The vertical Fréchet derivative of f−α is multiplication by the nonzero derivative in the real time coordinate. It is invertible. The original implicit-function theorem now applies to the same τ, which is already continuous and satisfies its equation near p. The conclusion gives C∞ regularity on O. The value of its extension outside O has no regularity condition.

## The selected physical time

The physical theorem uses the same hypotheses on the central physical data and time interval as the reserve theorem, with the explicit typeclass assumption that P is complete for the published implicit-function result. One use of the reserve theorem gives g,H, the target q+√2, interval [L,R], endpoint margin η, spectral bounds c,C and a positive parameter radius ρ. The scalar selection theorem then applies to the corresponding actual weighted spectral ratio on the open ball of radius ρ. These are the same ratio, root and Hessian throughout.

At p₀, t₀ lies strictly between the same endpoints and gives the target ratio. Uniqueness yields τ(p₀)=t₀. On the closed parameter ball of radius ρ/2, every point is strictly inside the open ball where τ is smooth. The conclusion therefore gives ordinary ambient C∞ regularity at each point of this closed ball, including at its boundary. It retains the original endpoints, target, endpoint margin, spectral bounds, root-data conditions and inverse estimate. The selected time τ(p) is the unique hit in the common interval for each of these parameters.

## Individual compilation

The scalar theorem's second strict run exited 0 in 2.323 seconds for source `26de4ba9937ecede2657b15070f18ca32f46f02c1c89ee9b5f78e91783735128`. Its first unsuccessful elaboration remains in the attempt logs. The physical theorem's first strict run exited 0 in 3.503 seconds for source `5fcc95a1295dd30ac3fe9fb61e5a34440e25dab95f469e88f22f3e91996f3c92`. Both start and end digests agree with the corresponding source bytes. [Scalar compile](logs/attempts/20261205T200214.143232Z-SmoothBracketTime.log) · [Physical compile](logs/attempts/20261205T201043.529543Z-PhysicalRootTime.log)

## Full verification

The version check, explicit Lake build, default Lake build and fresh strict Lean check all exited 0. The respective elapsed times were 0.064, 9.412, 2.034 and 2.074 seconds. The independent readback reproduced every source digest before and after verification.

| Source | SHA-256 |
|---|---|
| SmoothBracketTime.lean | `26de4ba9937ecede2657b15070f18ca32f46f02c1c89ee9b5f78e91783735128` |
| PhysicalRootTime.lean | `5fcc95a1295dd30ac3fe9fb61e5a34440e25dab95f469e88f22f3e91996f3c92` |
| PhysicalRootTimeChecks.lean | `45877036569be96c1e209e378d2547e9871e4eb1bebdc2a9b71c44ae2ff2fa75` |

The fresh log printed exactly two signatures and two axiom reports. Each declaration used exactly `propext`, `Classical.choice` and `Quot.sound`.

- `CriticalEmbedding.NewBatch06.exists_contDiffOn_bracket_time_of_residual`
- `CriticalEmbedding.NewBatch06.exists_smooth_continued_physical_spectral_time`

The report SHA-256 is `f02707625aaebe48d41ec52045e98fa88e938154d5208bf75999446894344ad9`. The fresh strict log SHA-256 is `a92ffcffa6a614aaa1a2cb1b6abecdc2f8be4711dc5e4f9c3ff62bcb9b6de264`. [Verification report](logs/20261205T202829.643133Z-physical-root-time-prepublication/result.json) · [Fresh signatures and axioms](logs/20261205T202829.643133Z-physical-root-time-prepublication/strict-axioms.log)
