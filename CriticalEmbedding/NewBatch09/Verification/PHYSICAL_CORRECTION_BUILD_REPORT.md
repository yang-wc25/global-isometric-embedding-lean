# Build report for the physical correction and its two residual scales

Lean 4.35.0 verified the full physical tensor error of the actual supported update at main `16fbb0a8208ea708d248220bb4bcd5cd4e79fa25`. Lake built `CriticalEmbedding.NewBatch09.Normal.PhysicalCorrectionChecks` and `CriticalEmbedding` in 3,238 jobs. All five fresh source processes subsequently exited zero with `-j 1 -DwarningAsError=true`. [Successful receipt](../Logs/physical-correction-third/receipts.json) · [Registered statements](../PHYSICAL_CORRECTION_PLAN.md)

## Verified tensor identities, scales and observation sets

Write `Rchange = originalResidual g (Fphys + μ • Nphys) − originalResidual g Fphys`. Both terms use the supplied prescribed metric. The physical increment is the chart-source indicator of the material increment. The physical forcing is the full two-slot reconstruction of `W` in the actual tangent fibers on the chart source, extended by the zero bilinear form in every other fiber. Let `Tlin` be that section as a bilinear form. The normalized error is `Err = (μ²)⁻¹ • Rchange − Tlin`; the original-scale error is `Raw = Rchange − μ² • Tlin`. With the deficit convention `g − inducedMetric`, the forcing contribution to the target residual change is `+μ² • Tlin`. [Physical assembly](../Normal/PlacedPhysicalCorrection.lean) · [Original-scale reconstruction](../Normal/RawPhysicalChange.lean)

| Public theorem | Verified result |
|---|---|
| [`chartTensorField_normalizedOriginalMetricChange`](../Normal/PhysicalErrorReadout.lean) | In any observing chart, the full coordinate readout of the normalized physical error is the new divided residual field minus the old divided field minus the chart forcing. Only the residual difference is divided by `μ²`. |
| [`chartTensorField_eventuallyEq_zero_off_carrier`](../Normal/PhysicalErrorReadout.lean) | Any tangent bilinear section has zero chart germ at a genuine observing point above the complement of its closed nonzero carrier. The result permits arbitrary sections on charted spaces. |
| [`chartSourceTensor_change_weightedJetBound_target`](../Normal/PhysicalTargetBudget.lean) | A grade-`J` change bound on `Q` extends to the full installation chart target with the same price and width. The actual increment and forcing have topological support in `Q`, so their exterior germs supply the additional observations even when `Q` has empty interior. |
| [`originalResidual_change_weightedJetBound_of_divided`](../Normal/RawPhysicalChange.lean) | On an arbitrary observation set, a divided bound `L` yields the original-scale bound `μ² L` for the actual endpoint update. The scalar equivalence transports every derivative when `μ ≠ 0`. At `μ = 0`, the two endpoints coincide, so `Raw = 0`, while `Err = −Tlin`. |
| [`chartSourceTensor_originalResidual_physical_budget`](../Normal/PlacedPhysicalCorrection.lean) | The same material increment and forcing yield a smooth physical increment and forcing section and two actual physical error tensors. With `K = closure (a.symm '' Q)` in the manifold, both error carriers have closure in `K`. Their full chart-operator weighted prices on the installation target are `L` and `μ² L`. In any observing chart outside `K`, the two error germs and all their jets vanish, and the original physical residual germ agrees with that of the old map. |

The input price applies to the same material displacement and forcing in the cutoff metric. Passing it to the physical target uses the original metric germs, true chart plateau, and physical closure buffer. A bound on the interior of an arbitrary different observing chart still requires chart-transition estimates. Generating the incoming material bound, the stage recurrence, and the limiting immersion are further obligations for Theorem 1. [Scope and assumptions](../PHYSICAL_CORRECTION_PLAN.md)

## Three attempts

The coordinator’s precommand helper archived five sources and one runner before each attempt, giving fifteen source copies and three runner copies. All three runners have SHA-256 `67a8c65ebf988cfed4d4c83a37f3d8aa95c0fc809376449b84d63c1f28c345cb`. Every one of the eight process records checked 38 project inputs and three controls on both sides of the command and recorded `source_unchanged = true`. The three input baselines and exact snapshots are listed below. All five accepted public heads match the preimplementation plan. The retries changed proof bodies only. [First runner](../Logs/physical-correction-first/runner.py) · [Second runner](../Logs/physical-correction-second/runner.py) · [Third runner](../Logs/physical-correction-third/runner.py)

1. **First Lake run, exit 1 after 48.41 seconds.** In `PhysicalErrorReadout.lean:33:77`, rewriting with `smul_sub` failed to match the scalar action on a difference of entire chart-operator fields. The repair extensionalized the coordinate point and both slots, then applied the real identity `mul_sub` under subtraction of the same forcing value. In `PhysicalTargetBudget.lean:76:6`, Lean expected the zero function evaluated at `y`, while the expression ended in the fiber zero. The repair added `Pi.zero_apply` to the existing simplification. All other source snapshots stayed unchanged in the second attempt. No fresh strict command ran in this round. [Failed output](../Logs/physical-correction-first/lake.log) · [Readout snapshot](../Logs/physical-correction-first/sources/PhysicalErrorReadout.lean.txt) · [Target-budget snapshot](../Logs/physical-correction-first/sources/PhysicalTargetBudget.lean.txt)
2. **Second Lake run, exit 1 after 70.33 seconds.** The readout and target-budget repairs built. Four errors remained in `PlacedPhysicalCorrection.lean`. At lines 116 and 121, `sub_self` failed to match the expected dependent bilinear form after substituting exterior residual equality. The repair evaluated the true form on arbitrary ordered tangent vectors and closed each resulting real equality with `ring`. At lines 139 and 140, the zero-function iterated derivatives simplified to `0 z`, but the expected value was the zero multilinear map. Adding `Pi.zero_apply` discharged both evaluations, including grade zero. The other four sources stayed byte-identical into the third run. No fresh strict command ran in round two. [Failed output](../Logs/physical-correction-second/lake.log) · [Assembly before the repairs](../Logs/physical-correction-second/sources/PlacedPhysicalCorrection.lean.txt) · [Accepted assembly](../Normal/PlacedPhysicalCorrection.lean)
3. **Third Lake run, exit 0 after 42.01 seconds.** The build completed in 3,238 jobs. Each of the three Lake logs contains four replayed module-format notices from the earlier `PhysicalChartSupport` and `PhysicalChartExtension` modules. The five fresh strict processes for the current files exited zero without warnings. The first four strict logs are empty and the check module prints the types and axiom results. [Successful Lake log](../Logs/physical-correction-third/lake.log) · [Successful strict checks](../Logs/physical-correction-third/strict-PhysicalCorrectionChecks.log)

Times below are UTC on 2026-12-05. Each receipt records full executable paths, flags and outputs.

| Attempt | Command | Start UTC | Seconds | Exit | Raw log SHA-256 |
|---|---|---|---:|---:|---|
| first | [lake](../Logs/physical-correction-first/lake.log) | 23:12:39.971 | 48.41 | 1 | `3a9179fb71c7a032f91be4afccd6c49015d45c10d2f35a3fb5dbda707a030d2f` |
| second | [lake](../Logs/physical-correction-second/lake.log) | 23:16:04.467 | 70.33 | 1 | `f77a9a4e8f397ae422c4ef3b2bd89f314195462109655b5b9ceb796ea477a850` |
| third | [lake](../Logs/physical-correction-third/lake.log) | 23:19:08.152 | 42.01 | 0 | `8955585509d830ff9ddedcff52abba0513626b49d380403fb9c01ba907a0479d` |
| third | [strict-PhysicalErrorReadout](../Logs/physical-correction-third/strict-PhysicalErrorReadout.log) | 23:20:00.226 | 15.39 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| third | [strict-PhysicalTargetBudget](../Logs/physical-correction-third/strict-PhysicalTargetBudget.log) | 23:20:15.623 | 14.92 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| third | [strict-RawPhysicalChange](../Logs/physical-correction-third/strict-RawPhysicalChange.log) | 23:20:30.549 | 17.82 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| third | [strict-PlacedPhysicalCorrection](../Logs/physical-correction-third/strict-PlacedPhysicalCorrection.log) | 23:20:48.403 | 11.09 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| third | [strict-PhysicalCorrectionChecks](../Logs/physical-correction-third/strict-PhysicalCorrectionChecks.log) | 23:20:59.507 | 2.84 | 0 | `af5a1e33aeef43410ed211515d00d6b4cde55d2699980c4601e4a02299913d89` |

| Attempt | Base on main | Receipt SHA-256 | Precommand snapshot index SHA-256 |
|---|---|---|---|
| first | `4d3379b332b2ab00283979b8aa3277386fff0542` | [`783e502d05daa12ff0228a7811644d0522d95888435da0b243992849725eedf6`](../Logs/physical-correction-first/receipts.json) | [`cfa6ae468de0fddc4fa03856e0911e4f68aacb76b30321d05204526c054966b5`](../Logs/physical-correction-first/source-snapshots.json) |
| second | `16fbb0a8208ea708d248220bb4bcd5cd4e79fa25` | [`2ad3113a4f266c108223acb1289a4ec323a0826fa0a4095e10c5026e189146cf`](../Logs/physical-correction-second/receipts.json) | [`b912b8279af9ab3ea24212d28b21405fdee7f2b94524edecb2e72dd316704208`](../Logs/physical-correction-second/source-snapshots.json) |
| third | `16fbb0a8208ea708d248220bb4bcd5cd4e79fa25` | [`7c1f05cc7f832fbe340dde2864f1c2f5c77bc26421608eee1a2aa5efbcf23fa8`](../Logs/physical-correction-third/receipts.json) | [`7a2823ffc260eefcb70c5e5d0c904af2afca1346ebd2f382a255bf9476968448`](../Logs/physical-correction-third/source-snapshots.json) |

| Successful source | SHA-256 |
|---|---|
| [PhysicalErrorReadout.lean](../Normal/PhysicalErrorReadout.lean) | `5e9c6c17cf2ccf330dd9be91d6a0ae511fba465edee93c00e74b24bee926b181` |
| [PhysicalTargetBudget.lean](../Normal/PhysicalTargetBudget.lean) | `2dea08ffd1f240967798f2d96569da34c58adcb171afc24c27d0a8e6819e3943` |
| [RawPhysicalChange.lean](../Normal/RawPhysicalChange.lean) | `20981e74fcc4ae605211685f3de37a16bba07426b18900c75e746da1bffcbbb2` |
| [PlacedPhysicalCorrection.lean](../Normal/PlacedPhysicalCorrection.lean) | `21b5386819846c901961bf91c4abb37e177d50d3f8a1fbfc384cb2e26cc661c9` |
| [PhysicalCorrectionChecks.lean](../Normal/PhysicalCorrectionChecks.lean) | `001e4aaad378a914a6ecdb4c500f8a4bd367786d789d3c94dbd44196d934129c` |

| Build control | SHA-256 in all three attempts |
|---|---|
| [lakefile.lean](../../../lakefile.lean) | `8d04ed1b2bbbbc8a9fd913fcab4e58d22273e3c2a83db4978ab2bfa18f1bfc82` |
| [lake-manifest.json](../../../lake-manifest.json) | `dae25aa9caafdc207206dcee3451f7f924cf83963b017cfe314d1c1f61e17329` |
| [lean-toolchain](../../../lean-toolchain) | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |

## Independent regressions and axiom queries

The first anonymous example evaluates the actual Fréchet derivative of the real map of slope `μ`. At `μ = 2`, the new-minus-old residual equals `−4`. For forcing `−1` the divided and raw errors both vanish. For forcing `−2` the divided error is one and the raw error is four. At zero amplitude and forcing `−1`, the divided error equals one while the raw error vanishes. The second anonymous example applies a dilation of slope two in **both** slots of the real inner product. Its unit-vector readout changes from one to four, detecting a missing chart transition factor in either slot. [Both regression proofs](../Normal/PhysicalCorrectionChecks.lean)

The successful Lake and strict logs each print all five complete public types and ten matching kernel dependency sets. For each query the printed set is exactly `propext`, `Classical.choice` and `Quot.sound`. The five queries for reused results cover `chartTensorField_sub`, `ContinuousLinearEquiv.iteratedFDeriv_comp_left`, `chartHistoryTensor_update_jets_off_tsupport`, `chartSourceTensor_contMDiff_of_support_buffer`, and `chartSourceIndicator_originalMetricChange_weightedJetBound`. The other five cover every new public theorem in the table above. [Strict query output](../Logs/physical-correction-third/strict-PhysicalCorrectionChecks.log) · [Query source](../Normal/PhysicalCorrectionChecks.lean)
