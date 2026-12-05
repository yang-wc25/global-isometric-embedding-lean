# Uniform radial estimates in the prescribed cotangent geometry

`exists_reference_family_tangent_cometric_radial_sublevel_guard` consumes
the metric on the tangent bundle, a smooth material marking map and the
reference implicit-function data. It retains the prescribed inverse-metric
reading and the unique implicit solution in the selected neighborhood.

| Dependency | Mathematical role |
| --- | --- |
| AH25 `exists_reference_family_tangent_cometric_sublevel_guard` | Selects one family `ψ`, neighborhoods `U,W,X,V₀` and a closed angular guard `K`. Its angular estimate holds for every original normalized quadratic, uniformly in each compact `T ⊆ V₀`. |
| AH23 `tangentChart_cometric_posDef_and_contDiffOn_coefficients` | Recovers smooth coefficients from that same metric in the tangent chart at `x p₀`, using the same homogeneous coordinates. Pulling the coefficients back by the first projection gives the input on `V₀ ×ˢ W`. |
| AH28 `mixedStress_gram_family_radial_model_and_image_sublevel_bound` | Transfers the angular bound through `χ p (ρ,z) = ρ • ν (p,z)` on `I ×ˢ K`, for each compact positive-radius set `I`. Its guarded product is exactly `T ×ˢ K`. |

For compact `T` and each angular Haar measure `μ`, the original angular
estimate supplies `C₀,ε,N`. Each compact positive-radius set receives a
floor `mRad` for its squared radii. For a joint Haar measure `η`, the
result supplies constants `B₁,b` that work for all `p ∈ T` and all
normalized original `Q`. The common radial threshold is
`0 < t < mRad * ε`. Both estimates keep the angular exponent `1 / N`.
The model constant is `B₁`. The image constant is `(b : ℝ) * B₁` for
the restriction of Hausdorff measure of dimension `finrank ℝ (ℝ × Z)`
to the actual image of `I ×ˢ K` on each material slice.

The chart center, positive guard radius, physical unit/kernel identities,
reference germs and angular guard are exactly the witnesses produced by AH25.
