# Independent release review of the physical material divisor reserve

The new aggregate theorem starts from one prescribed left frame and ordered pair of actual reference right covectors. The material point is fixed. At time zero the given germs describe smoothness of the angular covector and lifted frames and their actual central values. The four crossing conditions apply to reference matrices computed in the stated material and Schur bases. When the geometric caller obtains these data from the crossing certificate, it must use the original chosen right sign and frame. The coefficient vectors `Pi.single ν 1` recover the two ordered readings in the local table bundle.

## The three applications

1. `fixedMaterial_spectral_input_germs` is called once at time zero. It builds the two smoothness inputs and the simultaneous central table identification for these very position and covector maps.
2. `exists_spectral_inputs_of_physical_crossing` is called once on those maps, the supplied four crossing conditions and δ>0. It produces a single q, l, t₀, r and μ with 0<l<t₀<r<δ, μ>0 and all the required germs and spectral conditions at t₀.
3. `exists_uniform_physical_shifted_divisor_reserve` is called once on those same witnesses. Its complete conclusion supplies one continuation g, positive Gaussian Hessian H, closed parameter ball and smooth time τ, the actual weighted signed spectrum on the time interval, the target ratio at the hits, inverse estimates and the shifted divisor bound at τ(p). One positive ε applies to every parameter in the ball and both occupations.

The 6,478-byte declaration matches the frozen aggregate plan verbatim, with SHA-256 `b01bffad0ff2e0d05240dd25c30e0df31dc7956d57ed853e9d36765f05a69e79`. The entire conclusion beginning with the quantifier for g matches the earlier divisor theorem after whitespace normalization. The proof retains that theorem's complete real normed parameter-space assumption. Supplying the four crossing fields and the two source germs for a given geometry still requires a common transverse opening, physical right frame, left rows and reference coordinates for the actual material family. [Aggregate contract](FIXED_MATERIAL_DIVISOR_PLAN.md) · [Divisor theorem](PhysicalRootDivisors.lean)

## Prior evidence

The first strict compile of the aggregate theorem exited 0 in 4.832 seconds with source SHA-256 `dd64b06081d2e3be7c84b8484569569e2b6a19bd9165a595f5bfdde3b1892b43`. The preceding independent three-result build used four sources and printed exactly three full names with only the three standard axioms. Its report SHA-256 is `c1dc2ef84c9bc2fe977d2dacb9147791290c7b4f94bb884696edd024303c5cc5`. The new joint check imports that earlier check module and the aggregate module and requests fresh signatures and axioms for all four public declarations. [Aggregate strict run](logs/attempts/20261205T211331.878209Z-FixedMaterialDivisorReserve.log) · [Three-result audit](PHYSICAL_INPUTS_AUDIT.md)

The earlier Riesz source failed to parse the plan's unquoted identifier `λ₀`. Its compiled declaration uses `«λ₀»` at all four occurrences. The intermediate storage failure produced no Lean result. For the crossing theorem the first strict attempt failed on the type of the product neighborhood. Replacing one use of `prodMk` with `prodMk_nhds` gave the successful source and retained its declaration byte for byte. These original attempts and the independent three-result check remain archived separately.

## Joint verification

The version check, explicit Lake build, default Lake build and fresh strict Lean check exited 0 in 0.064, 8.551, 2.078 and 2.221 seconds. The six file digests matched the before and after records and the independent readback. All four files in the preceding three-result check also matched their original digests.

| Source | SHA-256 |
|---|---|
| MixedStressLeftReading.lean | `d49179025584782a34049eaa767f41c23bd43629dc372227a55ac87feda15e9d` |
| FixedMaterialSpectralInputs.lean | `6211c4637fa698f9a74d987e4b7ddf98460eadb1863e83903475b53df654829f` |
| CrossingSpectralInputs.lean | `b07e531d6d0f9acd1227f7f018bbfb7bc2ec00c1e2b915bf4325b6039c611ee5` |
| PhysicalInputChecks.lean | `f38a5a4d69d4fe33ed7356a99db3090c7e4c0326751624ff6e75169ab9b32820` |
| FixedMaterialDivisorReserve.lean | `dd64b06081d2e3be7c84b8484569569e2b6a19bd9165a595f5bfdde3b1892b43` |
| PhysicalMaterialChecks.lean | `87e2ded9f9ef8134e2b4774a1eec50934fb974bbf0b05c99c734f21fccb17ded` |

The fresh log printed one complete signature and one axiom report for each of the following four declarations. Every axiom report contained exactly `propext`, `Classical.choice` and `Quot.sound`.

- `CriticalEmbedding.NewBatch06.mixedStressRiesz_left_reading`
- `CriticalEmbedding.NewBatch06.fixedMaterial_spectral_input_germs`
- `CriticalEmbedding.NewBatch06.exists_spectral_inputs_of_physical_crossing`
- `CriticalEmbedding.NewBatch06.exists_fixedMaterial_physical_shifted_divisor_reserve`

The joint report SHA-256 is `8a1c84ce5d28a78ac3c1987524c25d57843fa82e9a80b788314f0609efa46c51`. The fresh strict log SHA-256 is `174c03d0bd47ce1f9f3ed1c87694b31e3d3900b931a2e4bcd4c8a060784236f6`. [Joint verification report](logs/20261205T211853.538464Z-physical-material-prepublication/result.json) · [Fresh signatures and axioms](logs/20261205T211853.538464Z-physical-material-prepublication/strict-axioms.log)
