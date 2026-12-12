# Independent audit of the two physical-torus approximation consumers

The first strict run of `ChecksTorusApproximation.lean` exited 0 in 18.964632207 seconds. The registered public types of both consumers match the corresponding complete Lean headers in the plan byte for byte. Three direct production imports and two consumer theorems account for the five native queries. The plan SHA-256 is `2400383ae3c71ddf871cf27b9ef8636d75384e0be4d7fb2781c4cd1aa0260a36`. [Registered contract](TORUS_APPROXIMATION_PACKET_PLAN.md) · [Issue registration and readback](verification/torus-approximation-packet-registration-01.json) · [Checked source](ChecksTorusApproximation.lean)

## Mathematical scope

**One finite spectrum for all observations.** For every member `j` of an arbitrary finite family of continuous real observations, UT32 selects one original pair of cosine and sine coefficient tables `p j` at the same strict tolerance `ε`. The consumer takes the finite union `S` of both supports over all `j`. The proof extends each sum separately to `S` by adding zero contributions. At each unit-torus point `t`, UT31 identifies the Fourier character with the physical integer character at exactly the same period-one to radian homeomorphism `angle t`. For the same tables and frequencies, the real part of `(a − ib) χ` equals `a cos φ + b sin φ`. This gives an exact equality on `S` alongside the original pointwise strict error of those same tables. The imaginary component's minus sign is required by the original positive sine term. An empty observation family gives an empty union. An empty coordinate type leaves the singleton torus and frequency zero. [Physical polynomial](../Installation/TerminalHaar.lean#L74) · [Character conversion](FourierAngleBridge.lean) · [Scalar density](TorusPolynomialDensity.lean)

**One choice of weights for every target fiber and query.** The second proof calls UT33 once, obtains `m, τ, p`, and forms `S` from both supports of these very tables. All four witnesses precede the arbitrary parameter type `Y`, the family `E y`, the normed group and real normed space instances, the readings `F`, and the query `y, θ`. At frequency `k` the two vector coefficients in `E y` are the finite sums of the samples `F y (τ j)` scaled by `(p j).1 k` and `(p j).2 k`. Distributing the scalar action and interchanging the finite frequency and sample sums proves that the resulting `Q y θ` equals the original UT33 sampled sum for every reading. This equality requires neither sample estimate. For the inequality, the proof instantiates that same UT33 witness at `E y` with the same samples and reference `F y θ`, and obtains `‖Q y θ − F y θ‖ < ε` from the two stated estimates. Every subtraction and norm in this step is in the chosen fiber at `y`. The type permits an empty parameter type, zero fibers, `M = 0` and incomplete normed spaces. [Sampling theorem](TorusSamplingWeights.lean) · [Independent coefficient rearrangement](ChecksTorusApproximation.lean)

For an application to the physical operator, the caller must establish a common `M` bounding sampled readings and a scale `δ` controlling variation by `ε/2` in that same chosen norm. Smoothness of the slow coefficient sections requires hypotheses on the actual sample sections and a regularity proof in the relevant bundle atlas. The two consumers give the algebraic coefficients and conditional strict approximation. Construction of the physical operator, its modulus and preserved adjoint floor, the endpoint, and an inhabitant of the paper's main theorem remain separate. [Physical handoff](../CompactParametrix/FIXED_ENERGY_FOURIER_HANDOFF.md)

## Native axiom output

The following five distinct fully qualified names and closures were parsed from the complete combined output of the independent Lean process. The standard closure in each row contains exactly the three axioms shown. [Native output](verification/checks-torus-approximation-independent-01.log)

| Fully qualified declaration | Axiom closure |
| --- | --- |
| `CriticalEmbedding.NewBatch05.mFourier_eq_physical_integer_character` | `propext`, `Classical.choice`, `Quot.sound` |
| `CriticalEmbedding.NewBatch05.exists_torusPolynomial_uniform_approximation` | `propext`, `Classical.choice`, `Quot.sound` |
| `CriticalEmbedding.NewBatch05.exists_torusPolynomial_sampling` | `propext`, `Classical.choice`, `Quot.sound` |
| `CriticalEmbedding.NewBatch05.ChecksTorusApproximation.common_spectrum_fourier_readings` | `propext`, `Classical.choice`, `Quot.sound` |
| `CriticalEmbedding.NewBatch05.ChecksTorusApproximation.sampled_family_frequency_coefficients` | `propext`, `Classical.choice`, `Quot.sound` |

## Source, objects and verification artifacts

The independent process ran `lean -j1 -DwarningAsError=true` under the shared exclusive build lock. The receipt records both complete SHA-256 maps. All seven entries match across the run. The three `.olean` entries below describe the actual imported native objects at this run. [Strict receipt](verification/checks-torus-approximation-independent-01.json)

| Input under `CriticalEmbedding/NewBatch05` | SHA-256 before and after |
| --- | --- |
| `ChecksTorusApproximation.lean` | `fa641a8f27c5b6f4f0d48796594a815243962337926e36cd2f37df41f07b9d0c` |
| `FourierAngleBridge.lean` | `41e556c7acdceb415cc01acd64c2069342355ad3b97d81828b8d9a23b6da8fdd` |
| `FourierAngleBridge.olean` | `61915df152f878bca89605d71c7ed4ae00d3fa22456e2adc738f32b1e2a6c3e7` |
| `TorusPolynomialDensity.lean` | `9d8aaa67d34f67cab87d757b50bc1f13bd360204335cc333498544834981af66` |
| `TorusPolynomialDensity.olean` | `8af84a0611e4c1239b90a820098efe908ab3e67b1feec513f0d31d3ef1848670` |
| `TorusSamplingWeights.lean` | `41b32f25759d6f023ad5bc2d43e3adcd4e937b377baa12e0429116f51b39cc3b` |
| `TorusSamplingWeights.olean` | `cccfc82af41336063667e928574473f618c048e4d61f9277c37d2857bee6fadf` |

| First and only compiler attempt | SHA-256 |
| --- | --- |
| [Exact attempt source](verification/attempt-sources/ChecksTorusApproximation-01.lean.snapshot) | `fa641a8f27c5b6f4f0d48796594a815243962337926e36cd2f37df41f07b9d0c` |
| [Complete raw output](verification/checks-torus-approximation-independent-01.log) | `a57d27e216fb56e698f0ef04a244f111cb5a6ff4b207167a9022c2fb814a726e` |
| [Compiler receipt](verification/checks-torus-approximation-independent-01.json) | `4041022597e2012cdf899a214407624f8657c0d9753cf5a774d3b1ec92d6983f` |
| Produced independent reader `.olean` | `7b358cfabff3b9fd673a559da37426b2a068398fd46011eaf2e7727f32286889` |

This audit records one successful native compilation and zero failed attempts. Together with the 177 prior local queries these five give 182 independently checked local queries. The packet's multi-target Lake build, publication and post-publication verification have their own receipts.
