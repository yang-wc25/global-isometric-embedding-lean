# Reuse for third batch 09

The shared REUSE.md and both previous window-9 publications were checked before this claim. Exact package versions remain Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 / globalEmbedding 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b. No Lake or manifest change is needed.

| Existing asset | Exact use / boundary |
|---|---|
| Correction/Phase1/NativeFiniteReturnBounds.lean | Reuse the actual NativeVelocityTable, including its finite ContDiffOn and within differential entries. Its definition supplies no zeroth position value. |
| Convergence/Scales.lean and ScaleDecay.lean | Reuse observedGrade_le_nextOutput and operation_decay_powers. Do not reprove block arithmetic. |
| Endpoint/ChartBuffer.lean, ChartTransport.lean, PhysicalScaling.lean | Reuse the one fixed observation window, exact physical scaling s*mu and order-dependent chart transition prices. The material representation remains an explicit physical hypothesis. |
| Endpoint/ScheduledNativeSeries.lean | Reuse its already proved same-sequence endpoint. The new edge supplies hgraded from the two original finite-operation inputs. |
| NewBatch09/Transfer/NormalizedMaterialBounds.lean and BlockResidualBounds.lean | Existing normalized full tensor and block-absorption producers already supply hres. They are not a new claim of this window. |
| Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries | Use native within derivative-norm identity and the open-set within-to-full conversion. Exact declaration types will be checked by Lean before certification. |
| global-embedding-lean | Already wired in shared lakefile. Use its finite block stage-index API; its old parallelizable s_n+1 endpoint does not replace this theorem. Apache-2.0 export and its bundled SphereEversion notices remain with upstream. |
| JanetCartan bfbed1e1b5b191c0932f05b597406dc6e9374db1 | Re-read local endpoint signatures; a chosen-point local result gives no common global map. No source is copied/imported for V1/V2; the earlier license/import review boundary is retained. |
| SphereEversion 33ab3d626854a0f0f04ed5772e3102d652e96475 | Reuse existing namespaced export via current imports. No second package or duplicated partition/manifold implementation. |

Runtime and proof verification are distinct. The environment was replaced during intake; old successful version checks are historical, not evidence of a new proof. Only subsequent actual exit codes and printed axioms will be recorded as verification. Use a shared read-only pinned runtime/cache and write generated artifacts only in this window's output root.


## SC1 additional exact reuse

No Lake dependency or pin changes are required. The following existing files are unchanged at the fresh 49a027ffa94a282ffe89fb7d72fb12d05785ea1e tree. The code will directly import them; it will not reproduce a source-threshold or smoothing API.

| Existing file | Git blob | Reused ingredient |
| --- | --- | --- |
| Installation/NativeJets.lean | e08ffb67366489a5eec5ada8facee548b0c22b89 | Compact actual reference prices and positive native derivative scaling |
| Convergence/SmoothedCorrectionPair.lean | c6046fe4a4f0b64e70541ba6ffda770836745764 | Literal same-width, same-W first projection, with the same D |
| Convergence/Smoothing/ChartDisplacementGain.lean | 01f6391f426e2a2c4fed452bba8e67600131df8d | Actual C³ to C^(3+k) gain, before weakening powers |
| Convergence/Smoothing/AtlasTaylorWindows.lean | a6ac92c280b0270fbf1dfe6ff488f1e89dfb4115 | One amplitude threshold before every later u and h |
| Convergence/BlockSchedule.lean | 7bfc1a74f1c1debaf5613f479224df45b0c175c9 | Existing real block-budget threshold |
| Convergence/PrefixBudget.lean | ce684a1990487b1f70fd05cc871ecb1978ab72bb | Existing movement quota |

Static duplicate review searched 1497 available Lean source files after matching their Git blobs against the fixed project tree; the other 61 Lean entries are SignedPencils/Stress paths. The existing broader PairGainBudgets result has already weakened the displacement weight to b^j, so it cannot recover SC1's remaining small factor. SlowRadius elects a new physical radius and is not substituted for the already fixed s of later blocks. The finite quota threshold and atlas width threshold are reused directly. The source's first h₀ before reference construction is outside this leaf.
