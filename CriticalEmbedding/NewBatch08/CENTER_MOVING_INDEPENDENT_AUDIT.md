# Independent audit of the center integrals and moving cutoff row

The three production files define five theorems and one relative stress-chart operator. Three separate check files query the same six distinct declarations and elaborate five anonymous mathematical examples. All twelve transitive axiom reports contain exactly `propext`, `Classical.choice` and `Quot.sound`. The compiler was Lean 4.35.0 with `-j1 -DwarningAsError=true`.

## Exact names

The namespace is `CriticalEmbedding.NewBatch08`. Each check source issues an explicit `#check @` for every production name. Long rendered types can contain a pretty-printer ellipsis. The source preserves the exact binder list.

- Normalized spatial envelope — `packetWeight_normalized_center_integral`, `normalized_center_integral_norm_le`.
- Moving row and stress coordinates — `relativeStressChart`, `contractionKernelCovectorOperator_relativeStressChart`, `projectedCovectorCoefficient_cutoff_jetBudget_of_forcing_support`.
- Spatial integral of a cutoff jet — `halfHermitianKernel_centerIntegral_cutoff_jet_le`.

## Current-source strict receipts

The compiler-start and compiler-exit hashes agree with the current source, the gate plan and the corresponding source inventory. I recomputed the raw log digests below and checked the process status at the end of each log. The UTC receipt prefixes identify the commands in `Validation/attempts/`.

| Module | UTC prefix | Seconds | Source SHA-256 | Raw log SHA-256 |
|---|---|---:|---|---|
| `ContinuousCenterEnvelope` | `20261205T200059.407699Z` | 2.486 | `fd103ec1b45c50425d3f351c080216c161724236d415418f9cc394f710b99b41` | `2404cd48ecc8f0164c1358534c8d0db3a72de93d43b979b412adea696bdaed06` |
| `ContinuousCenterEnvelopeChecks` | `20261205T200957.945881Z` | 2.707 | `fff871cb6e73b76c2c78379180b9924bc7eff574a8db7b6fea844677c7a45dd4` | `77a41e04136a8359fb8537a62a4eeea196cb660a630228f30892922e0a6fda86` |
| `ForcingSupportedCutoffJets` | `20261205T194933.199689Z` | 5.283 | `87fd435348d9023f90fbea5f65dca9850dc641d2056e46dcdf6df62273259850` | `4cacc34d91474f0e0b59cbd21c90016634cbc07720408f1c877b7dcec23e1178` |
| `ForcingSupportedCutoffJetsChecks` | `20261205T201010.481964Z` | 3.799 | `1fdc5ad209aa9830bd829c818cd4998ad475f150eeba16b2f1da1958a34a2da0` | `930cc5d300e76926855b3f0c192f8fe1d5577c94b69e617866b1da16a8587672` |
| `HermitianCenterIntegral` | `20261205T200935.803643Z` | 3.943 | `d56478284c5164dd2316e9284e0b930467e33cebfc304ab29b1170573cc88cf8` | `b51db93b3b794735624642ea6a95bee850b969e39bbd97741fc20a25fbf706d6` |
| `HermitianCenterIntegralChecks` | `20261205T202555.342479Z` | 3.575 | `77883c8d4f41a4b84cc2ffd97fb56f841fbcc5290345ded4a6496941946e212e` | `a232fa6728b31cede7cf5c95b5abd426a23b21073c26a0491fdf8bb5384f02a2` |

## What the consumers establish

1. In the zero-dimensional Euclidean space, the normalized integral is the real Haar mass of the singleton space for an arbitrary Haar normalization. In dimension one, the nonzero field 3W⁻² takes value 3 at its center. For arbitrary positive width its exact normalized integral is three times the reference mass, and its Bochner norm satisfies the corresponding estimate.
2. On the real line use the identity immersion, constant covector dt, zero forcing, cutoff χ(t)=t and identity row B, together with a positive metric H. For j(t)=exp(t)j₀ the actual reconstructed cutoff commutator, evaluated on j₀⁻¹(1⊙1), equals exp(t). It has derivative 1 at zero. The same reading for j₀ fixed equals 1 and has derivative 0. A second example extracts the grade-zero norm estimate from the genuine moving coefficient with the explicit derivative price Aχ/r. The operator and relative-chart jet budgets are hypotheses about those specific geometric inputs.
3. For Lebesgue centers p∈[0,1], a single real cutoff has inner radius 2, outer radius 3 and observer x=3. Two identical compactly supported Schwartz slots attain the same unit complex vector at every rescaled point 3−p. The actual grade-zero cutoff jet represents −1/2 throughout the interval. Its integral has norm exactly 1/2 and satisfies the theorem’s envelope bound. No derivative of an integral is inferred from this fixed-jet estimate.

The spatial Haar law is fixed in each center theorem. Angular averaging, a full physical-velocity identification, projection onto a constructed normal frame and chart transition/Jacobian production remain separate inputs to the manuscript construction. The observer-derivative and further annulus or mapped-grid declarations are outside these six names.

## Failed strict attempts

Each process below exited 1. The successful receipts above supply the recorded declarations and examples.

- `ContinuousCenterEnvelope` 20261205T194901.856266Z (process exit 1).
- `ForcingSupportedCutoffJetsChecks` 20261205T200100.931319Z (process exit 1).
- `HermitianCenterIntegralChecks` 20261205T202148.126069Z (process exit 1).

The first envelope producer encountered a strict unused-section-variable lint and moved the complete Banach-target assumption into the theorem binder. The moving-chart consumer made the identity-map evaluation explicit for rewriting; the Hermitian integral consumer removed a redundant pattern name from its extensionality step.

The combined Lake invocation in `20261205T203100.707215Z-lake-build` built all thirteen named targets. The raw log records 3,994 jobs, exit 0 and 22.620 seconds, with SHA-256 `404fb932b9c03a11d382ce316931fbea847840e739d1f28dd3c56fc724e379f7`. All six source hashes match the frozen plan, compiler start, compiler exit and audited files. The resulting `center-moving-checkpoint.json` has SHA-256 `5c6a3fd818cca02d2aab685ab169aa49c154c51550fd50e165db042117d284f5`. The global isometric embedding for the independently prescribed metric remains open.
