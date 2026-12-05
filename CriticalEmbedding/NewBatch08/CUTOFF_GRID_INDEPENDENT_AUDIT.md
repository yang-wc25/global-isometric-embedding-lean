# Independent verification of the cutoff coefficients, kernels and grid estimates

Seven production modules contribute 13 theorems and two definitions. Five independent modules query the same 15 declarations and elaborate 12 anonymous examples. Each of the 30 transitive axiom reports contains exactly `propext`, `Classical.choice` and `Quot.sound`. The direct checks ran with the pinned Lean 4.35.0 binary, one worker and `-DwarningAsError=true`. Both the source hash at process start and the source hash after exit agree with the frozen file. The raw log for each command has the digest below and ends with `PROCESS_EXIT=0`.

## Exact declarations

Every name below is in `CriticalEmbedding.NewBatch08`. Each name has a separate production and independent `#print axioms` report. The explicit `#check @` commands expose inferred signatures. Long types can include a pretty-printer ellipsis. The declaration sources preserve their full types.

### Covector reconstruction

`tangentCovectorStrain`, `tangentCovectorStrain_product`, `tangentCovectorStrain_cutoff`, `metricRowCoefficient_comp_eq_sub_kernelProjection`, `metricRowCoefficient_residual_eq_kernelProjection`, `projectedCovectorCoefficient`, `projectedCovectorCoefficient_cutoff`.

The independent module `CovectorCutoffChecks` contains 5 explicit signature queries and 3 anonymous examples.

### Supported forcing

`projectedCovectorCoefficient_cutoff_of_forcing_support`, `norm_projectedCovectorCoefficient_cutoff_le_of_forcing_support`.

The independent module `ForcingSupportedCutoffChecks` contains 2 explicit signature queries and 1 anonymous example.

### Observation cutoff

`observationKernel_cutoff_defect_jet_le`.

The independent module `ObservationKernelCutoffChecks` contains 1 explicit signature queries and 2 anonymous examples.

### Half-Hermitian cutoff

`halfHermitianKernel_cutoff_defect_jet_le`.

The independent module `HermitianKernelCutoffChecks` contains 1 explicit signature queries and 2 anonymous examples.

### Translated lattice

`nativeGrid_ball_card_le`, `nativeGrid_packet_shell_count`, `nativeGrid_packet_sum_le`, `finite_guarded_nativeGrid_metric_diagonal_jet_le`.

The independent module `NativeGridCountingChecks` contains 4 explicit signature queries and 4 anonymous examples.

## Recomputed source and log hashes

Each receipt and corresponding raw log is under `Validation/attempts/`. Add the module name and extension to the listed UTC prefix.

| Module | UTC receipt prefix | Process seconds | Source SHA-256 | Raw log SHA-256 |
|---|---|---:|---|---|
| `TangentCovectorCutoff` | `20261205T190832.949453Z` | 6.312 | `e88238588f6216cceb32ed00ecbf185ddf4aca6a152337bdb944c8e1a0fd603b` | `ab48d6da8f62821b976ef2edc497e63492bb950b03c39e6e3e753a50dacaea21` |
| `ProjectedCovectorCutoff` | `20261205T192329.453423Z` | 3.549 | `12bf104db9d6aefa317600d50b45bd5f65589a5eab075bebc3c7b4921238e910` | `b1e2617cdf6b2dafcc6bfbc92dfaab109b526ad89ddd4fc8bea7465f16400945` |
| `CovectorCutoffChecks` | `20261205T194030.157966Z` | 5.383 | `4757acc4b181c27f889a69a2a1c4f4134d85f2e8669dfe97d23f42e0748b3b53` | `02d2707886029d1fd685ae3a3dca9f6e3f8cff4dea681f35ded4bf696fab4d5d` |
| `ForcingSupportedCutoff` | `20261205T193520.018936Z` | 3.800 | `01c3d4a42b0d9cb5081d214699fed125a7da0bf0e16c83f5cf2d7ea174e75795` | `6c37689d4264d13e6bb77531f7a4fc471efa27a6463ac7261a81a33c3769e0c9` |
| `ForcingSupportedCutoffChecks` | `20261205T193948.158436Z` | 3.503 | `07c1bc135964964fd8b649826b478b878ecc1c6ba20b85504eb16ed107e91d6f` | `ce1c083214e5e79ddc5e7938c70faf4fac265440130659e1d8b9f6d6adb8ed65` |
| `ObservationKernelCutoff` | `20261205T191716.426318Z` | 3.514 | `5102a973ed77f19ce7d858d33f6da5cd14010709bdef94bcf242f7c837023d7e` | `8f39736550ca1a86aefa33c12c7fcfb12490ce9e1bf903f4303503ed0b0164db` |
| `ObservationKernelCutoffChecks` | `20261205T192641.951449Z` | 3.796 | `9e9106f98a76524c57131c6101fda605a7ca73ddee1d9860144f6c34dd30ac0c` | `3a953a454c4c8c734c161238fc51d8986c34277cdc55cec5ff519b351e494e28` |
| `HermitianKernelCutoff` | `20261205T193301.668881Z` | 3.122 | `c67768e20819ace3df3cc14fb8d091e2f84299bc32c7e46d45ff0f2c6625373d` | `d7899ebd59c03d5c029e0fea8c8b68f775ad76ce6058a7264d820acea8befc55` |
| `HermitianKernelCutoffChecks` | `20261205T193816.222584Z` | 3.206 | `193ad95e7278d5fa61618f5e82dc2f07732ade9d2aba205f761ea08b603def4e` | `00d519725e5be5fdb32ef784482766415c73a2f53b32000e1ebe945425e7e016` |
| `NativeGridCounting` | `20261205T193813.052762Z` | 3.730 | `4a8f49f34440ce07ffc49121c065c1b0935caf93f9dbefcbd0f50bbcb1f98314` | `1e8f9d66bbba7f7a66975812de802751b55ccc03df0bdc8cfec54c4794d523bd` |
| `FiniteGuardedGridDiagonal` | `20261205T194054.553745Z` | 2.881 | `f1c1c3e4f9fe34dc15842919cfc6ff6c6048decfeb79a49f6524078b6ba8b8cc` | `2375a57cf91f66c0d262d3cc82f1944d7210e413746a2c2dad4a00ab21c81567` |
| `NativeGridCountingChecks` | `20261205T194502.216554Z` | 4.561 | `de8ce146386f30fc4f1ccb3be67593bf9a1940089161e8600d8e84a8240af310` | `1be5ff390b329658e0b54def3d85587ba77a622c3b37aea48f15db0535556bb5` |

## Mathematical consumers and limits

1. The identity immersion of the real plane, cutoff x and covector dy give the mixed stress dx⊙dy. Its coordinate reading on the two axes is exactly one half. A zero cutoff leaves the original forcing contribution −T/2 in the row solve. With Euclidean B(x,y)=x and row functional l(x,y)=y, the reconstructed functional is zero and its residual is one on the second basis vector. Those computations distinguish the reconstructed row component l−l∘P from the remaining l∘P. The physical normalized shape, Riesz map and displacement EA retain their separate geometric obligations. The circle calculation and pointwise identities are recorded in `COVECTOR_CUTOFF_REUSE.md` and `COVECTOR_INDEPENDENT_AUDIT.md`.
2. A nonzero stress supported at a single point, coupled to a smooth bump plateau, exercises the supported-forcing simplification. The pointwise proof only uses support containment and applies even to this discontinuous stress. The true mixed term still sees the derivative of the cutoff.
3. With H(y)=y, the smooth cutoff with inner radius 2 and outer radius 3 has grade-zero defect of norm 3 at x=3, below the envelope price 6. At x=2 it still equals one and the defect is zero, although x is outside the open plateau ball. This operation cuts an observed kernel value. Differentiating a cutoff multiplied by an actual reconstructed position is a separate derivative calculation.
4. The half-Hermitian consumer retains the entire doubled-carrier subtraction at grade zero and accepts a pointwise nonconstant unit carrier in that identity. For the two real slots (1,2) with carrier i, the real pair is zero, the doubled term is −5/2, and the retained half-Hermitian kernel reads 5/2. Tags and full physical reconstruction of the complex inputs remain external.
5. The single translated lattice has exactly one index and normalized cell mass one in dimension zero. With an empty selected subset, the global shell function still assigns shell zero to the observer’s own lattice index. Dropping a≤d permits the one-dimensional example a=11,d=1 to contribute 11 against the displayed uniform bound 10. The finite guarded diagonal consumer uses a real selected packet and a second candidate grid site outside its pricing set. The shell theorem classifies all indices, while the metric theorem requests membership only for selected labels. Summing different chart windows at a co-located physical site requires the corresponding separate window budgets.

## Failed attempts

The following strict commands recorded process exit 1. Their raw logs are retained. All counts in this audit use the later successful current-source receipts above.

- TangentCovectorCutoff `20261205T190104.447298Z`, `20261205T190526.989241Z`.
- ProjectedCovectorCutoff `20261205T191137.634429Z`.
- CovectorCutoffChecks `20261205T193507.108042Z`.
- NativeGridCounting `20261205T192356.001573Z`.

The tangent source corrected Lean elaboration of the mixed stress, the projected row source removed a redundant finite-dimensional instance, and its independent checks made the quotient contraction explicit. The first grid proof needed the pinned integer interval and finite-product inequalities. Original dependency/cache assembly attempts are separate from these twelve strict source commands.

The frozen gate input is `Validation/cutoff-grid-gate-plan.json`. I verified combined Lake receipt `20261205T194842.006376Z-lake-build`, which ran the five independent modules, both previous sampling checks, the guarded-square-root check, the packet check and the public `CriticalEmbedding` target. The build reported 3,988 jobs, exit 0 and 301.880 seconds. Its raw log SHA-256 is `7bcd233787d745bcaf5042f4ba3ec4d79ddd0bff18f29b50e6391de10ae4a13d`. All twelve scope-source digests agree in the gate plan, at process start, after process exit and in the audited files. The fifteen declarations leave the critical-dimensional isometric embedding of an independently prescribed metric open.
