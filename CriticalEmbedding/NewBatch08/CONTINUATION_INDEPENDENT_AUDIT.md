# Independent verification of the sampling, multiplier and finite-intensity estimates

The fixed reference is manuscript revision `60a95780c6dbbfca98a43b67b6837965cf17ff1d`. At TeX 2984–2988 the amplitude involves a spatial mass and a scalar intensity evaluated at a fixed sampled site. At 3049–3075 the intensity contains an actual finite signed correction.

- The sampled coefficient is `sqrt(mass) * sqrt(t * ω)`. The self-pair of the same physical position therefore carries one spatial mass and the scalar factor `mass*t*ω` when the inputs are nonnegative. Its value at a site can be used when the site field lacks observation-variable regularity.
- The observation multiplier is a different operation. The actual scalar `a(x)` multiplies the centered position before differentiation. The position and velocity estimates apply the established product estimate through grade `k+1`, including derivatives of `a`. The scale comparison is `0 < d ≤ ell`. The cutoff-velocity estimate uses a zero germ on the open plateau. Outside that ball it pays `(d/R)^N` from the supplied profile's additional decay. TeX 3022–3024 uses an observation-side integral kernel. An application to that kernel requires its own formula.
- The complete metric of two finite sums includes every ordered cross-pair, with two independent spatial masses in the normalized summation. The sampled diagonal contains one population of self-pairs. Its basic shell bound counts labels, including distinct angular strata with the same coordinate. The bucket version first prices the actual differentiated self-pairs, then sums their angular weights. Distinct profiles may occupy one bucket, and distinct buckets at identical coordinates still consume their assigned multiplicity.
- The finite-intensity theorem evaluates `guardedIntensity ζ Q (finiteInnerCorrection I degree d e0 r)` at the selected site. Its input floor, signed-tail budget and absolute prices yield the interval from zero to `Z²*Aq+B0+m/2`. The consumer requires membership of each selected site's center in its pricing domain. It uses no bound on the already assembled intensity as an input.

The core check evaluates a fixed nonnegative guard sampled at a site, verifies the self-pair with mass $1/4$, intensity 9 and angular weight $4/9$, and differentiates a genuine compactly supported Schwartz profile. A varying scalar produces derivative $d$ where its frozen value gives zero. A positive amplitude at the observer gives derivative 3 against the frozen derivative 1. Two identical packets yield complete Gram 4 and diagonal 2. The supplementary check uses two buckets sharing one center, one baseline 3 and one profile. Their nonempty degree-one corrections are −1 and +1, giving actual intensities 2 and 4 and a sum of self-pairs equal to six times the unscaled metric.

The higher-dimensional geometric input, construction of the wave profiles and phase labels, exact nonlinear response, and the embedding satisfying the independently prescribed metric remain separate dependencies of Theorem 1.

## Checked statements and raw strict receipts

Every source below was compiled with Lean 4.35.0, `-j1` and `-DwarningAsError=true`. The independently rehashed source equals both hashes recorded at the beginning and end of that strict run. The independently rehashed output has actual process exit zero. Each producer's printed names match its public declarations. Their transitive axiom union, as well as the union in each consumer output, is `propext`, `Classical.choice`, and `Quot.sound`.

| Source | Exact public declarations or consumer queries | Actual output |
| --- | --- | --- |
| [SampledPacketPrices.lean](SampledPacketPrices.lean) | 7 declarations. `schwartzPacketPrice_smul`, `centeredPosition_smul`, `sampledPacketCoefficient`, `sampledPacketCoefficient_sq`, `sampledPacketCoefficient_eq_of_root`, `schwartzPacketPrice_sampled`, `sampled_metric_self_eq` | [20261205T171547.058749Z](Validation/attempts/20261205T171547.058749Z-SampledPacketPrices.log) · 2.914 s |
| [ObservationMultiplierJets.lean](ObservationMultiplierJets.lean) | 4 declarations. `observationPosition`, `observationMultiplier_position_jet_le`, `observationMultiplier_velocity_jet_le`, `observationMultiplier_velocityWithin_jet_le` | [20261205T190059.326118Z](Validation/attempts/20261205T190059.326118Z-ObservationMultiplierJets.log) · 4.746 s |
| [SampledDiagonalJets.lean](SampledDiagonalJets.lean) | 1 declarations. `sampled_metric_diagonal_jet_le_of_shell_counts` | [20261205T173410.029296Z](Validation/attempts/20261205T173410.029296Z-SampledDiagonalJets.log) · 3.822 s |
| [WeightedSampledDiagonalJets.lean](WeightedSampledDiagonalJets.lean) | 2 declarations. `packetWeight_shell_sum_le_of_bucket_weights`, `sampled_metric_diagonal_jet_le_of_bucket_counts` | [20261205T175725.506800Z](Validation/attempts/20261205T175725.506800Z-WeightedSampledDiagonalJets.log) · 4.57 s |
| [ObservationCutoffTail.lean](ObservationCutoffTail.lean) | 2 declarations. `observationPosition_sub_one`, `observationCutoff_velocity_tail_le` | [20261205T190947.745539Z](Validation/attempts/20261205T190947.745539Z-ObservationCutoffTail.log) · 5.095 s |
| [ObservationMultiplierFamily.lean](ObservationMultiplierFamily.lean) | 2 declarations. `observation_metric_sums_jet_le`, `observation_metric_sums_jet_le_of_shell_counts` | [20261205T190835.186950Z](Validation/attempts/20261205T190835.186950Z-ObservationMultiplierFamily.log) · 3.979 s |
| [FiniteGuardedIntensityBounds.lean](FiniteGuardedIntensityBounds.lean) | 1 declarations. `finite_guarded_intensity_mem_Icc` | [20261205T182140.344845Z](Validation/attempts/20261205T182140.344845Z-FiniteGuardedIntensityBounds.log) · 2.308 s |
| [FiniteGuardedSampledDiagonal.lean](FiniteGuardedSampledDiagonal.lean) | 1 declarations. `finite_guarded_sampled_metric_diagonal_jet_le_of_bucket_counts` | [20261205T182729.962167Z](Validation/attempts/20261205T182729.962167Z-FiniteGuardedSampledDiagonal.log) · 3.212 s |
| [MultiplierChecks.lean](MultiplierChecks.lean) | 12 queries. `schwartzPacketPrice_smul`, `centeredPosition_smul`, `sampledPacketCoefficient`, `sampledPacketCoefficient_sq`, `sampledPacketCoefficient_eq_of_root`, `schwartzPacketPrice_sampled`, `sampled_metric_self_eq`, `observationPosition`, `observationMultiplier_position_jet_le`, `observationMultiplier_velocity_jet_le`, `observationMultiplier_velocityWithin_jet_le`, `sampled_metric_diagonal_jet_le_of_shell_counts` | [20261205T190830.997037Z](Validation/attempts/20261205T190830.997037Z-MultiplierChecks.log) · 3.504 s |
| [MultiplierFamilyChecks.lean](MultiplierFamilyChecks.lean) | 8 queries. `observation_metric_sums_jet_le`, `observation_metric_sums_jet_le_of_shell_counts`, `observationPosition_sub_one`, `observationCutoff_velocity_tail_le`, `packetWeight_shell_sum_le_of_bucket_weights`, `sampled_metric_diagonal_jet_le_of_bucket_counts`, `finite_guarded_intensity_mem_Icc`, `finite_guarded_sampled_metric_diagonal_jet_le_of_bucket_counts` | [20261205T191559.210921Z](Validation/attempts/20261205T191559.210921Z-MultiplierFamilyChecks.log) · 3.518 s |

## SHA-256 fingerprints

| Source | Source at start, end and audit | Raw process log |
| --- | --- | --- |
| SampledPacketPrices | `c2b694e6a8d865fa60962223b1480b626394c2a5380001624f335e30d1430335` | `89f968e506c820971382cf58e36e514650135d8fd49ccca6fd2f72c63ff9ca62` |
| ObservationMultiplierJets | `af30ce4679a40d2253bdbbcc759052da5e22ff0f503dd2106fe70ac2564cb075` | `af7d6e3540436779ba60b2849879f3a082b137e6f0d65901b0ea3d1467465284` |
| SampledDiagonalJets | `6a21e00341d5414dd7639d440d9faec909e21db649be38c33aebf2075c9854fc` | `5446e2a6e1f7a8ff83311f36efc1531be1815f327fe611e67213c117dca47fda` |
| WeightedSampledDiagonalJets | `824d5ee08e531cbaf6a6224448fb7631b1cfa66256435247c809d46bae523e63` | `e2cd6de570c6c0d9dc4bcf1b257153a9f393e72b7ad3572a649056b2cc845967` |
| ObservationCutoffTail | `29a881770d94613f3ea4347ff95777dd9cb57a6b5b24fa45182d36aa447517cb` | `bf828eb67e298c4f88c001c382ad62686984e879ea32cc6073f9ff2756e5a5e9` |
| ObservationMultiplierFamily | `430a454eaafb651fdab777fd8ba36171a871aaf57a6c38c7c0cb57027dcc17ca` | `2f0afcb904ae7dcaea2ec8a6da91756753d688f1f3374bffb8082fbc0c617d96` |
| FiniteGuardedIntensityBounds | `130710dbdc09a95ee9c784e946cce05fa5fdf3b6e46b08e6025d9cb049f2aac4` | `f0c4e113c9117699f6fd7db4b5fd4f941bd82a3be1b5c4e40fce644aa103cae0` |
| FiniteGuardedSampledDiagonal | `4cb62167f1c1778ea2803df3325dcbf23c2c47552ea48ed6b355a1942930270f` | `f57995144dec894fafafc1597b0b888f98e2d99b361a271c7d7505bcf37aa86f` |
| MultiplierChecks | `d9facca5453900c75d900954fc227e545f09661a96e6fa74b4c459f804c9a868` | `efba8fb8334581bf736f3b5ade38ec293e75dfe3a78c94bb0d745ff1a853f170` |
| MultiplierFamilyChecks | `8cfa09b2f1dbcebb06ea2ce59ec5b513b3239faf536c74f922b1feb1c63601b3` | `cbebccbe3f03fd690e0c87adb6de567d6d70eb0daac2a0ecfb3d40cab9eb05d7` |

## Consumer coverage and earlier attempts

- `MultiplierChecks` typechecked 5 Lean proof examples and issued 3 explicit `#check @` signature queries in source order. The axiom output contains precisely its 12 names, each once.
- `MultiplierFamilyChecks` typechecked 1 Lean proof example and issued 8 explicit `#check @` signature queries in source order. The axiom output contains precisely its 8 names, each once. The raw pretty-printer used `⋯` in four places in this longer output. The frozen Lean declarations and plans contain the complete signatures.

The combined Lake build for `MultiplierChecks`, `MultiplierFamilyChecks`, `GuardedSqrtChecks`, the original packet `Checks`, and the public `CriticalEmbedding` entry started at 19:28:21 UTC on 2026-12-05. It completed 3,887 jobs in 304.395 seconds and exited zero. The ten continuation sources matched their SHA-256 values before and after the actual command. The rehashed raw log is `126e9f7d81bac209a6608973e52cf5e8a8d5113ea15847f3712fba90414a2d3b`. [Combined Lake log](Validation/attempts/20261205T191938.209632Z-lake-build.log)

The earlier attempts below are excluded from the successful evidence. The timestamps identify their retained JSON receipts in `Validation/attempts/`. An incomplete receipt supplies no process result.

- SampledPacketPrices retained `20261205T170459.807442Z` (exit 1).
- SampledDiagonalJets retained `20261205T172015.485536Z` (exit 1), `20261205T172920.720217Z` (exit 1).
- WeightedSampledDiagonalJets retained `20261205T174703.566822Z` (exit 1).
- ObservationCutoffTail retained `20261205T190538.282475Z` (supervisor exit 130 while queued, before Lean started) and `20261205T190620.770877Z` (Lean exit 1). The queue-interrupt record accompanies the first runner receipt, which has no Lean process exit.
- ObservationMultiplierFamily retained `20261205T190503.133548Z` (exit 1).
- MultiplierChecks retained `20261205T170523.547096Z` (exit 1), `20261205T171638.242832Z` (exit 1), `20261205T190511.280119Z` (exit 1).
