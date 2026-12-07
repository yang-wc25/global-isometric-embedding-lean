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


## Low-order producer handoff (source review only)

This is a local source review for the original I03/I04 producers. It proposes no new declaration or ownership transfer. Source blobs below were checked against the complete Git tree at `d168aac74c00c613596481203a011b8d9bff09c8`.

## The frame on one actual chart

Fix the same `F, s, μ, part, e, θ, W, D` as in SC1. Write `Wbar := (smoothedCorrectionPair M₀ b part e θ W D).1` and `Fbar := F + (s*μ) • Wbar`. For a physical chart `d p` and center `c`, put `q := nativeChart (d p) c s`, `w := Wbar ∘ q.symm`, and `A_G(y) := fderiv ℝ (nativePosition (G ∘ (d p).symm) c s) y`. For all `y` the two native position functions differ by `μ • (w y - w 0)`. Expand `nativePosition`, use `nativeChart_symm_apply`, distribute subtraction and the scalar, then cancel `s⁻¹*s` using `s>0`. On `q.target` all representatives are smooth, by `nativeChart_mem_maximalAtlas` and smoothness of the genuine chart smoother. Differentiating there gives `A_Fbar = A_F + μ • fderiv ℝ w` as an equality of germs. This argument does not require `0∈q.target` since `w 0` is a fixed vector. The tensor component stays the same `pair.2` throughout.

## How to obtain a uniform perturbation price

1. Use `chartSmoothing_native_C3_le` with observation chart **`q`**, point `y`, true kernel `smoothingKernel n M₀`, and the same `part/e/θ/W` used to define `Wbar`. The kernel spec supplies compact smooth support in the unit ball and L¹ norm at most 2. For `j=1,2` the result is `‖D^j w(y)‖ ≤ H` with `H := atlasC3Cost L P T * B`. For the constants to have a uniform meaning, `L` bounds local active cardinality, `P` bounds orders 0–3 of the partition in `q`, `T^j` bounds orders 1–3 of active transitions into source patches in `q`, and the incoming `W` has the order 0–3 price `B` there.
2. To discharge the actual radius-`2*b` ball premises, take the same `ρ, part, e, θ` and outer windows `V i := atlasTaylorWindow part e i ρ` as in `atlasTaylorWindow_spec`. Its center-ball conclusion puts `ball (e i (q.symm y)) (2*b) ⊆ V i` for each `i ∈ part.fintsupport (q.symm y)` when `2*b≤ρ`. The plateau on `V i` and the incoming C³ bound on `V i` supply both low-order premises. `atlasTaylorWidth_threshold` gives all future `b=u*h^ε` with `2*b≤ρ` for fixed positive `ρ`. SC1's arbitrary support-shift buffer alone is weaker than this whole-ball statement. Existing `exists_finite_nativeTransition_power_bound` covers positive transition prices on true finite compact physical overlap blocks. `exists_finite_nativeGrid_partition` provides a finite partition, an overlap cardinality and a plateau radius for a given `s`; its existential radius and partition jets need their own uniformity or actual matching prepared-chart witnesses when that ordering is required.
3. Write `δ=μH`; the germ identity gives `‖A_F−A_Fbar‖≤δ`. From `A_F∈firstJets B₀ a₀`, `mem_firstJets_of_perturbation` gives `A_Fbar∈firstJets (B₀+δ) (a₀−δ)`. `native_firstJets_of_original_residual` can produce the input guard for the attained `F` from the independently fixed metric `g`, numerical quadratic chart bounds, and the pointwise relative residual debit `≤g/2`; explicitly the returned frame class has `B₀=2B`, `a₀=a/2` for the input metric bounds `(B,a)`. With a previously reserved `δ₀<a₀` dominating `μH`, use the uniform class `(B₀+δ₀,a₀−δ₀)`. For `δ₀≤a₀/6`, `normal_projection_gap` yields a gap at most `3δ/a₀≤1/2`; `forward_polar_gap` then gives `‖actualPolarOperator L_new.starProjection K_old.starProjection − K_old.starProjection‖ ≤ (7/3)*‖L_new.starProjection−K_old.starProjection‖ ≤ 7δ/a₀` with `K_old=firstJetNormal A_F`, `L_new=firstJetNormal A_Fbar`. `UniformPolar.transportClass` takes `(A_F, μ • fderiv ℝ w)` and tests the second coordinate itself at `a₀/6`.
4. The input price for `DA_F` on the compact physical window is at most `s*C_p(2)` by `exists_native_chart_jet_bounds` at `j=1` and `norm_iteratedFDeriv_fderiv`. The germ identity one order higher gives `‖DA_Fbar‖≤s*C_p(2)+δ`; for `s≤1` one can use `C_p(2)+δ₀`. The finite maximum of reference constants at the attained `F` is available before the later SC1 threshold.

## A consumer that accepts the resulting table verbatim

`Installation.exists_dualTangentLift_field_jet_bound B' a' M_A M_ξ ha' hM_A hM_ξ J` supplies `∃C≥0` before any `O,A,ξ,ell`. Fix an open `O` with `c+s•y∈K p` throughout; an arbitrary compact `K p` itself need not supply an open neighborhood. Take `A=A_Fbar`, `ell=b`, use the guard above, and let `M_A` dominate `B₀+δ₀`, `C_p(2)+δ₀`, and `1`. For `k=0` the position of the operator in `firstJets` bounds its norm. For `k=1` use `b≤1` and the previous Hessian estimate. For `2≤k≤J`, SC1 gives `b^(k−1)‖D^k A‖≤1`; multiplication by `0<b≤1` yields `b^k‖D^k A‖≤1`. For one `C` across all the finite observers and future `W`, fix `B′,a′` and a common `M_A` (taking a finite maximum over `p`) and `M_ξ` before all these `W`. If `ξ` varies with `W`, its actual table needs that uniform `M_ξ`; until supplied this receiver is conditional. The remaining covector field `ξ` must be smooth on `O` and satisfy `∀k≤J, ∀x∈O, b^k‖D^k ξ(x)‖≤M_ξ`. The consumer returns smoothness and all same-scale tangent-lift jets through `J`. It internally calls `actual_freeGramRightInverse_slow_jets`.

The original I03/I04 inputs still include the actual prepared-chart and moving-window domain identities, the common cover, physical compact overlap blocks, numeric partition/transition/overlap prices in the native observer, the same incoming chart C³ budget, reference first-jet reserve and compatibility of its perturbation debit. Later application also requires the covector price at its specified scale. Feeding a single fixed-scale physical SC1 budget back into the first uniform choice of `ρ` would reverse the choices. `exists_uniform_transport_jet_bounds` bounds derivatives of the *response as a function of its frame arguments*. `exists_spatial_polar_difference_jets` and `exists_projection_polar_difference_jets` require absolute jets of both fields through `J+1` at `nativeScale=1`. General SC1 bounds at `b→0` do not provide these. The finite correction estimates also require the four genuine velocity fields and low-defect coefficient prices; the isolated first-array bound supplies neither. These are interfaces for the original producers to connect.

## Checked source identifiers

All paths below are relative to `CriticalEmbedding/`.

| Source lines | Git blob | Role |
|---|---|---|
| `Convergence/SmoothedCorrectionPair.lean` 43–53 | `c6046fe4a4f0b64e70541ba6ffda770836745764` | Identity of actual pair |
| `Installation/Bridges.lean` 24–32 | `b167aff72aa62aafe6e96b0430229a7e6eaa5da5` | Scale and centering |
| `Convergence/Smoothing/NativeChartTransitions.lean` 29–45, 102–108 | `ab4e4c2e93a09819e4383beb0ae1e8f5ea9ddc39` | Same observer, finite physical transition price |
| `Convergence/Smoothing/NativeGridOverlap.lean` 113–131 | `1f2c03eb034a24653b1cc560b96ed7a60e96d698` | Radius after one chosen scale |
| `Convergence/Smoothing/AtlasTaylorWindows.lean` 24–40, 98–105 | `a6ac92c280b0270fbf1dfe6ff488f1e89dfb4115` | Full active ball and future widths |
| `Convergence/Smoothing/ChartBounds.lean` 233–261 | `6e67e817e0fa67d193a320e996e69aeeac49a233` | Native low-order norm price |
| `Installation/NativeEllipticity.lean` 53–73 | `4675460a61e6ab210b42e4a17aaab9b9bf0603a9` | Original-metric reserve |
| `Installation/FirstJetClass.lean` 26–27, 39–49 | `7244acf526f8129dfa3603b443edf4d9bdd30526` | Perturbed first-jet class |
| `Installation/NativeJets.lean` 27–38, 83–93 | `e08ffb67366489a5eec5ada8facee548b0c22b89` | Attained derivative bounds |
| `Installation/PolarGap.lean` 48–67 | `41f2790b0ca29b911a327ff2cbd2c7383fa0ce4c` | Actual forward projection and polar |
| `Installation/UniformPolar.lean` 96–112 | `4d3ba3fd12e532ac33cec943a949a066abe09da0` | Compact parameter set and derivative prices |
| `Installation/NativePolarDifferenceJets.lean` 107–113, 127–133 | `81987403b969a1403fb6dc2cfb5e491810d83a78` | Native-scale spatial polar consumers |
| `Installation/TangentLift.lean` 108–130 | `432ad3fee4c30cb785c4eb317ce86c9f479ec823` | Arbitrary-scale tangent lift |
| `Correction/Phase1/NativeFiniteReturnBounds.lean` 106 onward | `b3f8f1082b094b56eef1068ea6dee588cf00adb5` | Four-field comparison consumer |
| `Correction/Phase1/QuarticLowDefectBounds.lean` 69 onward | `eb7055c5b87a389e2b647380bc77ea19592dc877` | Four coefficient prices |

## LG1 reuse boundary and low-order uniformity

The preceding audited low-order handoff is now refined by the separately registered LG1 leaf. Its whole-ball source is atlasTaylorWindow_spec, its actual global smoothing estimate is chartSmoothing_native_C3_le, and its moment-independent kernel input is smoothingKernel_L1_le_two. No existing local single-convolution SmoothedShape/SmoothedArray proof is copied. The first-jet, normal-gap and polar operator theorems are directly imported. The exact source inventory and statement analysis follow; the originally proposed 665-comment snapshot is historical, while root completed registration guards through 686 comments and main 3228ff877023a81e4a83f22b55725fae5d70a810.

# A low first-array reserve for the global chart smoother

The candidate body-free signature is in `L01-smoothed-first-jet-guard-signature.lean.txt`. No production file, claim, or public proof is proposed before fresh ownership review. The fixed ambient model is `E n`, `E (criticalDim n)` on the given manifold. The positive radius and upper bound `ρ≤1` precede the moment order, physical radius, both scales, finite chart index type, every physical map, the chart/partition data, and the observer point. Compactness of an atlas or its derivative prices is not silently asserted. An attained reserve at one point is sufficient to obtain the corresponding guard at that point. The same `ρ` is available at all points where the actual data meet the displayed numerical premises.

## Source and ownership

The paper at `60a95780c6dbbfca98a43b67b6837965cf17ff1d` fixes the baseline and its lower singular-value margin at 3333–3350, constructs the genuine smoothed comparison at 3353–3363, opens the uniform first-jet neighborhood at 3378–3396, and requires one low C³ radius at 3404–3422. The common kernel low norm and actual partitioned convolution are at 3424–3451; 3499–3515 uses that fixed low radius jointly with the subsequent high-order thresholds.

Checked all 665 distinct issue bodies locally present across `comments.json` and `comments-latest-page7.json` through comment `7461358194`. `7424320087` explicitly assigns `SmoothedShape` the single-patch `nativeConvolution` construction and leaves the partition/transition price on the #9 side. `7451729622` annotates `SmoothedArray` with the same single-convolution argument and retains the numerical-class/geometric-realization distinction for I03/I04 and Q04. `7460941309` is our separate later-block SC1 high-order threshold. The path and symbol searches of the current locally available target sources locate no producer combining the genuine pair, its physical radius, this moment-independent neighborhood, and the first-array rank/second derivative/projection conclusions. A fresh remote ledger and tree still belong to the root before a claim. No I03 window producer, Q04 return, or B09 frame-field producer is taken over.

## Mathematical route

Put `H=atlasC3Cost L P T`, `ρ=min 1 (δ₀/(1+|H|))`. This witnesses the asserted order of choices and covers empty-support costs. For each eligible set of future data let `q=nativeChart d c s` and `w=pair.1 ∘ q.symm`. All terms in `H` are nonnegative by its nonnegative input budgets. For `1≤i≤3`, `‖D^i w(y)‖≤Hρ≤δ₀≤a₀/12`. Invoke `smoothingKernel_L1_le_two` and `chartSmoothing_native_C3_le` in **q**. Its whole radius-`2b` ball hypotheses follow from `atlasTaylorWindow_spec` on the given plateau of radius `τ`, including the raw incoming derivative bounds on exactly its outer window. These are distinct from single-kernel support shifts. The price is uniform in `M₀` and no upper bound on `s>0` is needed.

The physical update has the exact identity `fbar y = f y + μ • (w y - w 0)` for all `y`. Expand `nativePosition` and `nativeChart_symm_apply`; the outer `s⁻¹` cancels the inner `s`. On the open target `q.target`, `f` and `w` are smooth. Thus `Abar=A+μ • fderiv ℝ w y` and for every `1≤j≤3` the difference of the two *actual* `j`th position jets is exactly `μ • iteratedFDeriv ℝ j w y`. The derivative of the constant `w 0` vanishes at each positive order. The result uses a single `ρ` for these three absolute derivative changes, before the whole future input sequence. `mem_firstJets_of_perturbation` at debit `δ₀` yields the prescribed reserve `a₀−δ₀≥11a₀/12`. `normal_projection_gap` on the *actual* `A` and `fderiv ℝ w y` gives `(μ*δ₀)*(3/a₀) ≤ μ/4`. The new frame, first-jet class and Hessian all reference the same physical `Fbar`.

Specializing the preassigned debit to `δ₀=a₀/12` gives exactly `firstJets (B₀+a₀/12) (11a₀/12)`, Hessian `≤B₂+a₀/12`, and projection gap `≤μ/4≤1/4`. Smaller margins can be fixed before the future map and moments as required by another consumer. The per-order difference includes an absolute third-derivative change; with an incoming `‖D³f‖≤B₃` it gives `‖D³fbar‖≤B₃+δ₀`. SC1 at grade `j=2` has the width-weighted output `b ‖D³fbar‖≤1`, which alone grows as `1/b` after removing the weight. The operator bound `‖Abar-A‖ ≤ μ*δ₀` supplies a numerical `transportClass` guard and keeps the true divided perturbation priced. The last bound is stronger than `1/4`. It yields the required `≤1/2` assumption of `forward_polar_gap` and, if needed, the exact old-to-new operator difference at most `7μ/12`. The operator difference subtracts the old normal projection. The positive reference rank and old second derivative are actual inputs. The original uniform I03/I04 membership, shape and angular margins, and Q04 finite solve remain external.

## Reuse and exact dependencies

The verified path, line and Git blob inventory for `SmoothedCorrectionPair`, `NativeChartTransitions`, `AtlasTaylorWindows`, `ChartBounds`, `NativeEllipticity`, `FirstJetClass`, `PolarGap`, `UniformPolar`, and `TangentLift` is in `SC1-low-order-producer-handoff.md`. Additional declarations are `Convergence.Smoothing.smoothingKernel_L1_le_two` at `Convergence/Smoothing/UnifiedEstimates.lean:18`, `smoothingKernel_spec` at `Convergence/Smoothing/MomentCancellation.lean:83`, and `chartSmoothing_contMDiff` at `Convergence/Smoothing/ChartSmoothing.lean:146` (see the source inventory below). A later SC1 consumer may apply this low producer and its high threshold to the same actual pair only after providing all their matching observer budgets. This candidate does not assume SC1 and can price a low radius before the first graph.

- `Convergence/Smoothing/UnifiedEstimates.lean`, Git blob `a211f33403ee607113f25eed089e37b11b353d5a`.
- `Convergence/Smoothing/MomentCancellation.lean`, Git blob `1c46681f1521cb5f0d5fcd27f1f6fc63d02cff1c`.
- `Convergence/Smoothing/ChartSmoothing.lean`, Git blob `30ca4ee65303de9cf1db071320867e4a7b631e77`.
- `Installation/SmoothedArray.lean`, Git blob `2c431015b145d94247c376d8b79057db5b236ed2`.
- `Installation/SmoothedShape.lean`, Git blob `3d8b0c66259f932a0800327324cd06c03d85aaff`.

The choice `δ₀≤a₀/12` preassigns the quarter projection gap for this receiver. The general perturbation theorem permits other sufficient debits for other desired margins. An independent full-tree check examined all 1558 target Lean blobs on the pinned tree and found no earlier same-pair construction of the low first-jet guards.


## SF1 exact actual-row to coefficient-floor reuse

The following reviewed boundary document supplies the implementation route; it introduces no additional declarations. Its SHA-256 is eee50f9431167ec36f870d1c60801b3cc6ccb7714b7fed57b0074c8bcde49a21. Root and all three original roles checked the actual sources and the complete headers. The fixed export source is src/Probes/NormalPolar/ConstructionCompression.lean at pin3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b, blobff0fd00d7b71e73b7d1a33299b0bf9180c7782ff.

# Actual shape-synthesis reserve on the same smoothed comparison

This source review identifies an input of an existing consumer. It introduces no Lean declaration. The concrete receiver is `NewBatch09.inImageNormalCoefficient_weightedJetBound_of_shape_floor`, `NewBatch09/Normal/ShapeFloorCoefficients.lean:32–45`. It requires, on an actual open set `O`, `∀x∈O, ∀v, α*‖v‖≤‖normalRowSynthesis μ fbar Unew x v‖`. Its remaining row, forcing and finite-order budgets are independent obligations. The related frame consumer `inImage_frame_originalResidual_change_jetBudget` specifies both `Unew_i = frame_new(strength(single i 1))` and its floor at `FrameMetricChangeBudget.lean:45–55`. The reached conclusion must therefore concern these same actual strengthened columns and full operator. A pointwise array price with no column identity does not discharge that input.

1. Keep `f,fbar` equal to the actual centered native positions of `F` and `Fbar=F+sμ*(smoothedCorrectionPair ... W D).1` from LG1. Set `u=μ⁻¹ • (fbar−f)`. Then `f+μ•u=fbar` holds on the entire coordinate model for `μ>0`. This definition removes the center constant. On the common open observer target, both maps are smooth. LG1 at each eligible point gives all three *differences of actual jets* through order 3, so differentiating the quotient gives `‖Dʲu‖≤δ₀` for `j=1,2,3` without any positive lower bound for μ. `Installation.ShapeResponse.raw_jet_norms:77` identifies the `j=2,3` quantities with the raw Hessian and its Fréchet derivative. The reference needs its own genuine `D²f,D³f` price. The same centered `f,fbar` are used by every subsequent response and polar projection.
2. Invoke `Installation.ShapeOperator.exists_uniform_actualRow_operator_bound:160–176` with the fixed column set `Finset.univ : Finset (Fin q)` and `R′=max R 1`. This gives a positive `K` before the graphs, chart, scales and unit coefficient vector. Choose the internal debit `δ=min 1 (min (a/12) (α/(2*(K+1))))` and call LG1 with debit `δ` and reference second-jet budget `R`. Its `ρ` is selected before *all* future physical inputs. `R` in the interface may be any real number; the source-specific inequalities are asserted on the actual `O`. `R′` is nonnegative and covers the constant multiplier coefficients even when `R<1`. No upper bound for the old shape synthesis is needed.
3. For each `i`, let `νnew_i := ShapeResponse.transportedColumn f u μ ν_i`. Here `ν_i` is the supplied old strengthened normal column whose actual value and derivative have the prescribed budget. The concrete old and new nature of those columns matters. If the upstream gives the two factors separately, linearity identifies the new columns with the transported old frame on the same strength; its derivative enters the old product column price. `GlobalEmbedding.NormalPolar.actualPolarOperator_eq_compression_formula` in the pinned dependency `NormalPolar/ConstructionCompression.lean:126–129` factors the operator through `Knew.subtypeL`, hence every transported vector belongs to the actual new normal space. `ShapeResponse.transportedColumn_eq_normal_isometry:170` can additionally identify the restriction as the canonical polar isometry under the strict gap. `NewBatch09.normalizedNormalShapeRow_eqOn_hessian:51` identifies the two actual projected rows on `O` with contractions of the full raw Hessian. This equality on `O` is also valid for differentiation at interior points. Under `f+μ•u=fbar` the complete divided difference contains μ⁻¹ exactly once.
4. Put `Snew(y)=normalRowSynthesis μ fbar νnew y`, `Sold(y)=normalRowSynthesis μ f ν y`. For `‖v‖=1`, use the constant scalar multipliers `A_i(z)=v_i` in the ordinary actual-row theorem in step 2. `PiLp.norm_apply_le v i` yields `|v_i|≤1`, and their derivatives vanish. Apply `ShapeOperator.actualRow_apply:84`, pairing both tangent vectors, the true normal row identity in step 3, and `normalRowSynthesis_apply:40`. This actual row equals `(Snew(y)−Sold(y))v` as a bilinear form. Its value bound `≤Kδ` gives `‖Snew(y)−Sold(y)‖≤Kδ` by the unit-vector characterization of operator norm. If `q=0`, the domain is trivial, and this estimate remains valid. `K` already reads the fixed number of input columns through its finite set. No additional factor depending on `q` appears in the debit.
5. `Kδ≤α/2` by the numerical choice before LG1. For every `v`, the old lower bound and the triangle inequality give `α‖v‖≤‖Snew(y)v‖+Kδ‖v‖`; hence `(α/2)‖v‖≤‖Snew(y)v‖`. This is exactly the desired `hfloor` on the same open `O`. The public output can be the single lower reserve; the first spatial derivative of the row response is estimated upstream by the existing actual-row theorem but is not needed in this consumer. In a separate physical tangent-slot reading, `Installation.nativeProjectedHessian_chart_tangents:79` records the factor `s` against `trueSecondForm`. The native-coordinate synthesis inequality here needs no such factor.

## Existing ownership and limits

`Installation/SmoothedShape.lean:34,61` and `SmoothedArray.lean:40` treat a single Euclidean `nativeConvolution`. Their generic row-response and kernel arguments already prove the hard C¹ division estimate. They do not identify the global partition smoother with any one patch convolution. The common-normal-field data, varying strength, its derivative, and a baseline *shape* floor on the specific coefficient subspace still belong to I03/I04. The old floor cannot be inferred from tangent first-jet coercivity, and an open corank-two angular window does not imply a full-row synthesis floor on every coefficient space. This review asserts persistence only for the eligible synthesis with that genuine old floor. Arbitrary high jets of the normalized rows, the forcing image, angular guards/speeds, and the finite solver remain open. FL (full residual price on supplied finite updates), FM (further finite-update budget) and QF (quartic transfer to native displacement and residual) have different data and retain their existing ownership under Issue comments 7448326282, 7448728956 and 7449077268. The receiver `ShapeFloorCoefficients` is already published; recomputing its inverse or generic weighted synthesis estimate would repeat existing work.

## Checked fixed-tree blobs

The following Git blobs in `d168aac74c00c613596481203a011b8d9bff09c8` were matched to the independently mounted source bytes.

| Source below `CriticalEmbedding/` | Git blob |
|---|---|
| `Installation/ShapeArray.lean` | `f6e53fb7ae6bef907511e1c8d54810c1e5eb6612` |
| `Installation/ShapeResponse.lean` | `7a17ee19ebf224cfc03a92d97366811fc6c2a068` |
| `Installation/ShapeOperator.lean` | `460c621b7dc14993fb30fd4610ea04883d4c54c4` |
| `Installation/SmoothedArray.lean` | `2c431015b145d94247c376d8b79057db5b236ed2` |
| `Installation/SmoothedShape.lean` | `3d8b0c66259f932a0800327324cd06c03d85aaff` |
| `Installation/NativeShapePhysicalization.lean` | `3066e8b2b962114e8970c8a2f297685cbb75c833` |
| `Installation/NativeShapeTransform.lean` | `e0e82b29972b2467250b7a925808c89d2b90d0ef` |
| `NewBatch09/Normal/FrameShapeRows.lean` | `965db55c6b1d37acd26812c3250e58b44fdaa566` |
| `NewBatch09/Normal/StrengthenedFrameShape.lean` | `8363174b676ae1dd4ec028fcedb2008c77f0fb02` |
| `NewBatch09/Normal/ShapeRowSynthesis.lean` | `038a4c1c4586eaa20541bb61622fd69db74e9a28` |
| `NewBatch09/Normal/ShapeFloorCoefficients.lean` | `18f1ab6a86a9404e44db071658e021df06d9263d` |
| `NewBatch09/Normal/FrameMetricChangeBudget.lean` | `5d549f3de1e3593868752830815bd422547511d0` |
| `NewBatch09/Normal/HessianPair.lean` | `c1cb7282debc322a7ddc698166893ea359c3c106` |
| `NewBatch09/Normal/ShapeRowJetBudgets.lean` | `a50a5338e08c53845dec20ff9789bcc44224dc63` |



## Additional same-pair reuse, 2026-12-06

The following notes are source-checked mathematical/API handoffs. They add no production theorem and do not assert additional Lean acceptance. They preserve the existing meanings of the actual smoothed pair, physical scale, centered native map and amplitude.

# Zeroth-order comparison prices for the actual global smoother

Under the frozen LG1 partition, plateau, positive width and incoming outer-window C³ assumptions, put `S=(smoothedCorrectionPair M₀ b part e θ W D).1`. For every `x∈M`, `‖S x‖≤2ρ`. For the physical update `Fbar=F+(sμ)•S`, `‖Fbar x−F x‖≤2sμρ`. For every physical chart `d`, center `c` and `y` anywhere in the Euclidean model, let `f,fbar` be the two centered native positions. Then `‖fbar y−f y‖≤4μρ`. These conclusions are a source-level derivation. LG1’s published contract gives the positive-order bounds separately.

Fix `x` and `i` with `part i x≠0`. `subset_tsupport` puts `x` in `tsupport (part i)`. Set `z=e i x`, `K=smoothingKernel n M₀`, and `Vᵢ=atlasTaylorWindow part e i τ`. The unit support in `smoothingKernel_spec` gives `‖v‖<1` for `v∈tsupport K`. Since `b>0`, `dist (z−b•v) z = b‖v‖ < 2b`. `atlasTaylorWindow_spec` supplies `ball z (2b) ⊆ Vᵢ` at this very active center when `2b≤τ`, and `θ i=1` on `Vᵢ`. The incoming bound at `j=0`, by `norm_iteratedFDeriv_zero`, says `‖W ((e i).symm (z−b•v))‖≤ρ`. Therefore `cutoffCoordinateInput (e i) (θ i) W` is bounded by `ρ` on exactly the kernel samples for this center. No bound on cutoff values elsewhere is required.

By definition, `chartConvolution volume (scaledMomentKernel b K) (e i) (θ i) W x` equals `nativeConvolution volume K b (cutoffCoordinateInput (e i) (θ i) W) z`. `nativeConvolution_value_le` and `smoothingKernel_L1_le_two` bound the norm by `2ρ`. Use the convex set `closedBall 0 (2ρ)` in `part.finsum_smul_mem_convex (x:=x) (mem_univ x)`. Its component hypothesis only tests `part i x≠0` and the coefficients are nonnegative and sum to one. This proves `S x∈closedBall 0 (2ρ)` for the same global pair, uniformly in its future moment grade and in the number of charts. By contrast the directly stated `chartSmoothing_norm_le` has the stronger hypotheses `∀i y, |θ i y|≤1` and `∀x, ‖W x‖≤C`.

`nativePosition` and `nativeChart_symm_apply` give `fbar y−f y = μ • (S ((nativeChart d c s).symm y)−S ((nativeChart d c s).symm 0))`. Both arguments of `S` are points of `M` because the underlying inverse of an open partial homeomorphism is a total function. The triangle inequality gives the claimed native price even if `0` or `y` lies outside the chart target. The physical price follows directly from the defining update and `s>0, μ>0`. No geometric assertion about inverse coordinates beyond their target is needed for these algebraic comparisons. A material record requiring an absolute position also needs its baseline position; the expression bounded here is its actual change. This calculation supplies no tensor-coordinate estimate for `pair.2`.

## Checked source lines and blobs

| Source | Git blob |
|---|---|
| `CriticalEmbedding/Convergence/SmoothedCorrectionPair.lean` 43–53 | `c6046fe4a4f0b64e70541ba6ffda770836745764` |
| `CriticalEmbedding/Convergence/Smoothing/ChartSmoothing.lean` 30–31, 90–99 | `30ca4ee65303de9cf1db071320867e4a7b631e77` |
| `CriticalEmbedding/Convergence/Smoothing/AtlasTaylorWindows.lean` 24–40 | `a6ac92c280b0270fbf1dfe6ff488f1e89dfb4115` |
| `CriticalEmbedding/Convergence/Smoothing/MomentCancellation.lean` 83–90 | `1c46681f1521cb5f0d5fcd27f1f6fc63d02cff1c` |
| `CriticalEmbedding/Convergence/Smoothing/UnifiedEstimates.lean` 18 | `a211f33403ee607113f25eed089e37b11b353d5a` |
| `CriticalEmbedding/Convergence/Smoothing/ConvolutionBounds.lean` 40–46, 106–111 | `35daf452174ac0e1fe7da414c207c703fee0de4d` |
| `CriticalEmbedding/Convergence/Smoothing/ChartBounds.lean` 41–55 | `6e67e817e0fa67d193a320e996e69aeeac49a233` |
| Pinned Mathlib `Mathlib/Geometry/Manifold/PartitionOfUnity.lean` 179–182 | `1293d133eaf7c408064eee637e5d823261b26ea4` |
| `CriticalEmbedding/Installation/Bridges.lean` 31–32 | `b167aff72aa62aafe6e96b0430229a7e6eaa5da5` |
| `CriticalEmbedding/Convergence/Smoothing/NativeChartTransitions.lean` 29–36 | `ab4e4c2e93a09819e4383beb0ae1e8f5ea9ddc39` |

## Quantifier and receiver boundary

If a downstream receiver needs a strict native C⁰ change radius `r>0`, take the incoming window bound to be `ρ₀=min(ρ_LG1,r/8)`. Both entries are positive; `ρ₀≤ρ_LG1` preserves every positive-order LG1 input. The global argument gives `‖fbar−f‖≤4μρ₀≤r/2<r` for `0<μ≤1`. This radius is selected after the fixed receiver radius but before the future geometry and smoother data. The amplitude scalar `μ` here is distinct from any angular/Haar measure parameter. No zero-order implication is drawn from the isolated positive-order conclusion. The physical bound keeps its factor `s`; no upper bound on `s` is assumed. An absolute-position receiver must still pay the old position, and tensor-coordinate or other material-record components need their own bounds.

This handoff adds no public Lean declaration, no phase-one signature change and no new claim. The existing nine production/consumer sources remain frozen. It is a checked reuse derivation, not an additional native compilation result.


# Regularity and weighted prices of the same transported rows

The SF1 coefficient consumer uses `NewBatch09.inImageNormalCoefficient_weightedJetBound_of_shape_floor` on a common open native set `O`. Its `hfloor` is the new synthesis floor. Lines 36–40 of `ShapeFloorCoefficients.lean` separately require order-infinity regularity of each transported row, regularity of the forcing, the row prices `Ri`, and the forcing price. SF1 assumes only pointwise differentiability, value bounds and first-derivative bounds of the old strengthened columns. No compactness of `O` or bounds for their higher derivatives are part of that public input.

## The qualitative row-regularity input

For the SF1 choice `νnew_i=ShapeResponse.transportedColumn f u μ ν_i` and `u=μ⁻¹ • (fbar−f)`, a sufficient upstream regularity fact for this route is smoothness of each actual old `ν_i` on `O`. A particular contraction may have smooth rows even when its column has a rough component annihilated by the true second form. In an installed frame this follows from smoothness of the given old frame and strength through `ν_i(z)=frame_old(z)(strength(z)(single i 1))`, by two continuous-linear evaluations. The data have to come from that same attained frame and strength. The differentiability and first-order prices written in SF1 alone do not imply this hypothesis. For example, multiplying a genuinely curved normal column on a smaller patch by a positive C¹ but non-C² scalar preserves pointwise differentiability and a smaller positive shape lower reserve. At zero displacement the returned row still contains that scalar.

Once the actual old strengthened columns are smooth, existing declarations yield `hrow∞`:

1. The two true native positions `f,fbar` are smooth on `O`, so their derivatives are smooth there by `contDiffOn_infty_iff_fderiv_of_isOpen`. The old numerical floor and LG1’s new floor `a−δ₀>0` imply injectivity at every point. Apply `GlobalEmbedding.Paper.smooth_normed_frame_normal_projection` to the two derivative fields, at order `∞`, to obtain smooth projections `Pold,Pnew`.
2. LG1’s quarter gap gives `‖Pnew−Pold‖<1`. `GlobalEmbedding.NormalPolar.contDiffAt_actualPolarPair` composed with `(Pnew,Pold)` supplies smoothness of the actual operator on `O`. Apply it to `ν_i` to obtain smoothness of the same `νnew_i`. `actualPolarOperator_eq_compression_formula` puts its image in the new normal space. For a B09 caller which already has the *new* smooth frame, smooth strength and its displayed normality assumption, two continuous-linear evaluations directly give regularity of the same strengthened column and the polar construction need not be repeated.
3. `NewBatch09.contDiffOn_normalizedNormalShapeRow` takes a natural `k`, `fbar` regular through `k+2`, the new column regular through `k`, and its true normality. Apply it at every `k`, then use Mathlib `contDiffOn_infty.2`. The result is the exact qualitative premise of the coefficient consumer. It is also the `hrow` appearing alongside `hframe` and `hstrength` in `FrameMetricChangeBudget.lean:44–55` and its variants. The original producers still need to identify the actual smooth old columns or actual smooth new frame. This is reuse at the existing geometry interface.

## What the remaining `Ri` input measures

For each future comparison, `WeightedJetBound J δ O (normalizedNormalShapeRow μ fbar νnew_i) (Ri i)` requires the price at *every* order `0≤j≤J` on all of `O` with the actual finite-correction material scale `δ`. Fixing `J` and the reference before choosing that price has a different dependency from first fixing the entire unknown future `W`, or allowing arbitrary material scales unrelated to the smoothing width. `normalRowEntryMap_weightedJetBound` accepts these row prices to build the entry map and cannot itself construct them. The subsequent in-image coefficient bound reads their sum and the independent forcing budget.

- **Orders zero and one.** If the *old normalized shape rows* have genuine preassigned C¹ prices on the same `O`, `ShapeOperator.exists_uniform_actualRow_operator_bound` with scalar multipliers selecting one row yields both the value and first-derivative changes `≤Kδ₀` as in the SF1 argument. Equality of old/new normalized rows with the raw Hessian pairings holds on all `O`. Taking local germs identifies the actual derivatives. For `δ≤1`, the new zeroth and once-weighted first prices are bounded by the corresponding old prices plus `Kδ₀`. Baseline normalized shape prices do not follow from first-jet injectivity or from a lower shape floor.
- **Later attained-reference blocks.** Suppose `0<δ≤b≤1` and SC1 is instantiated through grade **`J+1`**, not just `J`; both scales and observers must be the ones actually used. At grade `j+1≥2`, SC1 gives `b^j‖D^(j+1)(dfbar)‖≤1`. Thus `δ^j‖D^j(rawHessian fbar)‖≤1` at `1≤j≤J` by the norm identities for iterated derivatives of `fderiv`. LG1 supplies its absolute zeroth Hessian price. For the field `νnew`, finite-order prices of the fixed old `ν_i`, of the old first array, and of the projected transport are additionally needed. On a compact *buffered* subwindow of the attained smooth data, `exists_compact_smooth_derivative_bounds` supplies the old ordinary prices. The numerical transport-class derivative bounds in `UniformPolar:106`, composition (`NativeJointFrameJets.local_comp_bound:16`), and linear evaluation give a route from scale-`δ` jets of `(df,dfbar−df)` and the old columns to scale-`δ` jets of `νnew`. On old normal columns one may write it as `ν_i+transportRemainder(df,dfbar−df)ν_i`, for which the response-class bounds apply. The bilinear norm estimate behind `NormalStrainJets:63–105`, applied directly to `normalHessianPair`, then prices the normalized row by `μ⁻¹` times a finite binomial convolution of the new-column and Hessian prices. Such a price may depend on the single previously attained `μ`; it is independent of future `W` only when *every input price* in this argument was chosen before that `W`. It is a proposed composition, not an already proved same-pair `hR` producer. For arbitrary `δ` in the generic B09 consumer the decay from `b` does not transfer. Paper 3496–3497 supplies a relation for the actual later operational scales.
- **First-operation class uniform in the later physical `μ`.** Paying `μ⁻¹` for the raw evaluated shape does not give this price. The exact cancellation uses the normalized old shape plus the two genuine perturbation terms of `ShapeResponse.dividedEntry_eventuallyEq`/`ShapeOperator.actualRow_eventuallyEq_responseRow`, one containing the divided change of the polar transport applied to the old column and old Hessian, the other containing the new transported column and the Hessian of `u`. A uniform high-order bound must apply to the joint data actually admitted by the first finite operation. It needs high-order *weighted* old normalized shape, old column/frame and strength, and old raw Hessian/first-array budgets, together with the matching weighted jets of the smoothed displacement and of the actual divided polar response or a theorem deriving those. In particular, `SC1` by itself bounds the new first array and not the actual divided polar. For a fixed material scale the already published `NativePolarDifferenceJets.exists_spatial_polar_difference_jets` and `exists_projection_polar_difference_jets` only accept `WeightedJetBound (J+1) nativeScale ...`, with `nativeScale=1`, and a separate cut-off `μ≤δpolar(J,a,M)`. Their output bounds the un-divided discrepancy by `Kμ`; at positive `μ` this can pay division in their own domain. A changing `b` and an already chosen physical `μ` do not supply those hypotheses. Rescaling spatial coordinates could address the unit material scale, but does not itself imply that independent grade-dependent cut-off. `UniformPolar.exists_uniform_transport_jet_bounds` controls derivatives in its matrix arguments. The uniform actual value/first-derivative divided estimates in `NormalResponse` and `ShapeOperator` neither imply all spatial orders nor choose the missing old geometric tables. The following local calculation uses the exposed joint-jet declarations for every physical `0<μ≤1`. It is conditional on genuine weighted geometric and smoothing inputs.

1. Before all future `μ,F,W`, fix a natural grade `J`, a positive lower bound `a` and uniform prices for the actual `A=df` and `H=du` through order `J+1`. The native operation must give the true upper price, a lower singular bound `a` for `A`, and `‖H‖≤a/12` throughout the same open `O`. In LG1 the last bound follows by dividing the order-one displacement difference by positive `μ`. For every actual `σ>0` pull both fields back via `L(x)=σ • x` to `O′=L⁻¹(O)`. The pinned `GlobalEmbedding.Continuation.actual_iteratedFDeriv_dilation` gives `Dʲ(g∘L)(x)=σʲ • Dʲg(σ • x)`, including order zero. The genuine scale-`σ` prices become unit prices for `A′=A∘L` and `H′=H∘L`. Choose a common nonnegative ceiling `M` for these unit jets of `A′` and `2 • H′` from the preset prices.
2. On `I=(-1,1)` put `G(t,x)=transportRemainder(A′(x),t • (2 • H′(x)))`. Since `|t|≤1` and `‖H′(x)‖≤a/12`, its arguments belong to `transportClass M a` on the entire open product. `UniformPolar.contDiffAt_transportRemainder` gives smoothness there. `UniformPolar.exists_uniform_transport_jet_bounds` pays its matrix derivatives; take one maximum or sum through order `J+1`. `NativeJointFrameJets.joint_frame_jets` through `J+1` gives inner joint price `M+2^(J+1)*M`. `NativeJointFrameJets.local_comp_bound` gives a common positive outer-composed joint price `K` through the same grade (use `D₀=1+M+2^(J+1)*M` and the factorial factor). Only preset finite prices enter `K`.
3. For the real operation take `t₀=μ/2≤1/2`, so `[0,t₀]⊂I`, including `μ=1`. For `j≤J`, `NativeSlopeJetDifference.norm_spatial_slice_sub` uses the joint order `j+1` on this segment. `UniformPolar.transportRemainder_zero` identifies the entire zero slice with zero and `t₀ • (2 • H′)=μ • H′` identifies the terminal slice with the actual discrepancy. The full spatial derivative is bounded by `K μ/2`. Division by `μ>0` and the same dilation identity evaluated at `x=σ⁻¹ • z` yield a uniform price `K/2` for every `σʲ‖Dʲ[μ⁻¹ • transportRemainder(A,μ • H)](z)‖` on `O`. The existing small-slope public corollary can alternatively be used below its threshold and the absolute matrix response price multiplied by the fixed inverse threshold above it. The single interval already covers both regimes.
4. To pay the actual geometric inputs, the true positive-jet identity `u=Wbar ∘ ob.symm − const` means both `du` through `J+1` and `Hess u` through `J` use at most `J+2` source derivatives. `chartSmoothing_displacement_high_gain` can supply the higher orders on the true observer when it has atlas jets through `J+2`, the incoming C³ budget and `0<σ≤b≤1`. The old normalized shape, old column and old Hessian prices and their actual comparison identities still require their own producers. `ShapeOperator.actualRow_eventuallyEq_responseRow`, bilinear jet estimates and these inputs would give candidate prices for the contracted rows. This note reports the source-level calculation. An instantiated B09 `hR` for the first operation remains open.

The direct finite-return packets in pinned `NormalPolar/ParameterDisplacementFirstIncrement{Raw,}Jets` concern other jointly parameterized probe increments. The pinned target tree has `Installation/NativePolarDifferenceJets.lean` and no file named `PolarQuotient.lean`. The B09 FL/FM/QF plans concern a single finite update and its residual/velocity prices. Neither those receipts nor the first-jet regularity step assert a uniform high-order budget for all incoming same-pair transported rows. The forcing price and image condition for stronger consumers remain separate.

## Source references

| Source and lines | Git blob |
|---|---|
| `NewBatch09/Normal/FrameShapeRows.lean` 51–74 | `965db55c6b1d37acd26812c3250e58b44fdaa566` |
| `NewBatch09/Normal/ShapeFloorCoefficients.lean` 32–45 | `18f1ab6a86a9404e44db071658e021df06d9263d` |
| `NewBatch09/Normal/FrameMetricChangeBudget.lean` 44–62 | `5d549f3de1e3593868752830815bd422547511d0` |
| `NewBatch09/Normal/ShapeRowJetBudgets.lean` 61–74 | `a50a5338e08c53845dec20ff9789bcc44224dc63` |
| `NewBatch09/Normal/NormalStrainJets.lean` 63–110 | `1106f2defa6686c345c45b940c43181e6475993d` |
| `Installation/UniformPolar.lean` 53–106 | `4d3ba3fd12e532ac33cec943a949a066abe09da0` |
| `Installation/NativeJointFrameJets.lean` 16–31, 51–55 | `624e7470a99607ce5a20ce0524f19e1a598f7d7b` |
| `Installation/NativeSlopeJetDifference.lean` 31–36 | `0541fb5999271a5e359391ac167220ce2d552e0c` |
| `Installation/NativePolarDifferenceJets.lean` 65–132 | `81987403b969a1403fb6dc2cfb5e491810d83a78` |
| `Installation/ShapeResponse.lean` 121–173 | `7a17ee19ebf224cfc03a92d97366811fc6c2a068` |
| `Installation/ShapeOperator.lean` 76–105, 160–175 | `460c621b7dc14993fb30fd4610ea04883d4c54c4` |
| `Convergence/Smoothing/ChartDisplacementGain.lean` 46–66 | `01f6391f426e2a2c4fed452bba8e67600131df8d` |
| Pinned `GlobalEmbedding/Paper/SmoothNormedFrameNormalProjection.lean` 17–24 | `5049aaf37b68c4784c68d2e64213116d468bf0ee` |
| Pinned `NormalPolar/InverseSqrtSeries.lean` 96–104 | `938bc1f0b0a8efe89a40c077750090ccb9437bca` |
| Pinned `NormalPolar/ConstructionCompression.lean` 126–130 | `ff0fd00d7b71e73b7d1a33299b0bf9180c7782ff` |
| Pinned `Initialization/Geometry/CoframeFreezing.lean` 29–35 | `f1b958be48e7e66bd12c96620c8a38fa65f56d53` |
| Pinned Mathlib `Mathlib/Analysis/Calculus/ContDiff/Defs.lean` 548, 898 | `c589e5644a4a5d3317e398c306ec04bea45041fd` |
| Pinned `Initialization/Geometry/CenteredRescaling.lean` 21–29 | `6f2ee96b8c6a3aa290261c6144e87381f7d87e6f` |
| Pinned `Probes/Probes/ActualJointChartTransfer.lean` 25–30 | `dd7b2764f060dc1ff7995a2b1b0de323b64ba2b9` |


### Minimal regularity consumer

The additional SF1.C2 example uses the existing `UniformPolar.contDiffAt_transportRemainder` directly. For the same `A=df` and `Δ=dfbar−df`, LG1 with debit `a/12` supplies the required `‖Δ‖≤a/6`. Actual old normality gives `νnew=ν+transportRemainder(A,Δ)ν` on the open set. This uses the existing smoothness proof for the two projections and their polar internally. The example needs only its two existing project imports, adds no public regularity wrapper, and preserves the same `Ri`/`Tf` obligations.

## 2026-12-06 WPR1 phase-one refinement (claim 7462721854)

The exact no-body contract adds arbitrary positive material width and the whole physical amplitude interval to the genuine divided response. Existing `NativePolarDifferenceJets` public estimates use unit material width and a chosen small-amplitude cutoff; existing `NormalResponse` exposes only value and first spatial derivative prices. The initialized circular shape theorem concerns a purchased circle and another restricted slope/map. None is relabelled as the new theorem.

All formulas directly reuse `NormalResponse.frameResponse`, `UniformPolar.transportRemainder`, `NormalColumns.actualColumnResponse` and the existing JetBudget. No alternative polar operator or divided column is defined. The existing already-connected `Initialization.Geometry.CenteredRescaling` exact identity pays the real σ scaling, including order zero, rather than applying a unit bound at a vanishing material scale.

| Previous declaration | Pinned Git blob |
|---|---|
| `Installation/Bridges.lean` 24, weighted table | b167aff72aa62aafe6e96b0430229a7e6eaa5da5 |
| `Installation/NormalResponse.lean` 26, 62, actual frame definition and equality with physical quotient | 1a75bd0a2a1f9c17460291c2dc9bb3c771fae72c |
| `Installation/UniformPolar.lean` 33, 73, 106, diagonal, smoothness and numerical prices | 4d3ba3fd12e532ac33cec943a949a066abe09da0 |
| `Installation/NativeJointFrameJets.lean` 16, 51, actual joint composition and input | 624e7470a99607ce5a20ce0524f19e1a598f7d7b |
| `Installation/NativeSlopeJetDifference.lean` 31, change of spatial jets | 0541fb5999271a5e359391ac167220ce2d552e0c |
| `Initialization/Geometry/CenteredRescaling.lean` 21, exact dilation all orders | 6f2ee96b8c6a3aa290261c6144e87381f7d87e6f |
| `Installation/NativeAccelerationJets.lean` 27, 36, 86, JetBudget, bilinear evaluation and constant scalar multiplication | ee71b7160c7c263dea1551c6d3897382b15b3701 |
| `Installation/NormalColumns.lean` 47, 69, actual divided column and true germ | acc9f89cddecd803f02e2881559a0f64262abcb5 |
| `Installation/NativePolarDifferenceJets.lean` 107, 127, old solutions at unit material width and small amplitude | 81987403b969a1403fb6dc2cfb5e491810d83a78 |

The existing exact `frameResponse` estimates are zeroth and first order. The earlier all-grade public polar discrepancy requires unit material scale and a grade-dependent upper cutoff for μ. The initialized circular physical shape theorem uses a real purchased circle, another map and a restricted slope. The present candidate derives all orders at the supplied positive material width and full physical amplitude interval from the low H reserve and weighted input tables.


The complete route and quantifier separation are recorded above in BLUEPRINT. Plan source is 5755 bytes, SHA256 `1c4672bc50bd850d516bf1b45b76df8e27e4f6a11f485af473b9b276bbfc798e`, Git `b37c2c2ff8985a3e419cc442dfd7d173bc1660e0`. The fixed original source, Lean, Lake and all ten dependency pins remain unchanged. Source provenance is a reuse audit, not a native pass.

The subsequent complete normalized-row price can use this response budget with old normalized-row and old/new Hessian budgets; that further receiver is not claimed or implemented in this phase. The existing phase-one SF1.C2 consumer now has a statically reviewed local body at SHA256 `f50795cde06aecfae774306d3c9d76b7a6274556b9410a101b3df5bee4e01cf9`, still with no native pass.

## 2026-12-06 WSR1 phase-one refinement (claim 7462944129)

This leaf directly combines existing public true-object identities and weighted bilinear calculus. It neither copies the private `ShapeOperator.pairHessian` nor adds a response/row definition. `NewBatch09.normalHessianPair` is already public and has norm at most one.

| Existing operation | Source lines and pinned Git blob |
|---|---|
| Actual divided column and physical germ | Installation/NormalColumns.lean 47–75, acc9f89cddecd803f02e2881559a0f64262abcb5 |
| Actual normal quotient and frame germ | Installation/NormalResponse.lean 53–69, 1a75bd0a2a1f9c17460291c2dc9bb3c771fae72c |
| Actual raw Hessian, transported column, divided scalar germ | Installation/ShapeResponse.lean 74–88, 121–131, 152–167, 7a17ee19ebf224cfc03a92d97366811fc6c2a068 |
| Old and new full normalized shape row vs raw Hessian | NewBatch09/Normal/FrameShapeRows.lean 37–58, 965db55c6b1d37acd26812c3250e58b44fdaa566 |
| Unit-norm bilinear contraction | NewBatch09/Normal/HessianPair.lean 38–49, c1cb7282debc322a7ddc698166893ea359c3c106 |
| Full true polar extension lands in the new subspace | Pinned NormalPolar/ConstructionCompression.lean 126–130, ff0fd00d7b71e73b7d1a33299b0bf9180c7782ff |
| Weighted bilinear product, addition, scaling | Installation/NativeAccelerationJets.lean 27–94, ee71b7160c7c263dea1551c6d3897382b15b3701 |
| Index-set version of true row response identity | Installation/ShapeOperator.lean 76–109, 460c621b7dc14993fb30fd4610ea04883d4c54c4 |
| Actual coefficient consumer taking all new row bounds and forcing | NewBatch09/Normal/ShapeFloorCoefficients.lean 32–45, 18f1ab6a86a9404e44db071658e021df06d9263d |

The original numerical comparison at TeX 3393–3407 splits the true change into the same two terms. The donor-circle high-jet purchase addresses the physical installation of a different map. The B09 row-table consumers accept the hR family as an input, while its strain results either start from the new second array or pay the unnormalized tensor directly. The C2 and WPR1 checks deliver smoothness and divided-column control, respectively. No preceding declaration located generates this entire actual transported hR from the old normalized rows and the paid physical perturbation factors.


The exact full plan is 6795 bytes, SHA256 `8c2f85c3db07c30e983e9049a172f515089323666b80b1c5d3425b2b3d15d86e`, Git `a1709e2bc457acef0b255287c6a9fd8f4239f531`. Root also read the fixed TeX lines 3380–3410: the two variation terms at 3401–3402 and the absolute old D²/D³ prices at 3408 match the retained inputs. This is an interface accounting boundary, not a claimed counterexample to the paper.

The public producer supplies a budget for the literal normalized row of f+μu with the literal transported old column. Its anonymous consumer uses only the public WPR1 frame theorem and the existing true quotient germs to produce each Q_i; the WPR1 anonymous example is not callable and is not treated as a public lemma. Existing SF1/C2 or the original finite construction must still supply the same-data floor and qualitative row/forcing regularity. The source high-order Hessian prices, physical forcing, actual legal updates and original metric remain separate genuine dependencies.

No dependency pin, lakefile, public root or foreign module is modified. The preceding local WPR1 bodies have hashes `ecc50b8378121e8fb4fffee1eb207dea93d61e95ef96f66d48694e9a31568174` (8659 bytes) and `890e60d6233bedd28d5da2d7ea2500a42658f79953fe3b5f63b31d81c50a40ce` (3363 bytes); they are statically cross-reviewed candidates, not yet native-accepted library declarations.

## 2026-12-06 HG1 phase-one refinement (claim 7463250213)

The old pair gain has one extra b in its outgoing derivative weight. It cannot be converted to the required same-width Hessian bound by dropping that factor at small b. The existing high-gain theorem supplies the stronger derivative statement before this weakening, so no smoothing theory is recreated. Low Hessian order zero uses exactly the order-two observer bound; the all-order C3 wrapper would unnecessarily demand an additional observer grade when J=0.

| Pinned existing source | Distinction or exact use | Git blob |
|---|---|---|
| `Convergence/PairGainBudgets.lean` 64–125 | Same pair, but b^k D^(k+1) displacement for k≥2. At k=j+1 it gives b^(j+1) D^(j+2), one extra b in the weight, which cannot imply the desired b^j Hessian price at σ=b. Also takes tensor smoothness/zeroth price and global cutoff price. | 064abf38437d7174434497a0817255e189928dc2 |
| `Convergence/Smoothing/ChartDisplacementGain.lean` 46–66 | Genuine high-order gain, only k kernel derivatives for displacement order 3+k, no D price. | 01f6391f426e2a2c4fed452bba8e67600131df8d |
| `Convergence/Smoothing/ChartBounds.lean` 177–207 | The order-2 low estimate calls for exactly the first two observer grades. | 6e67e817e0fa67d193a320e996e69aeeac49a233 |
| `Convergence/Smoothing/AtlasTaylorWindows.lean` 23–38 | Cutoff, open sets, containment, all sample points and moving centers. | a6ac92c280b0270fbf1dfe6ff488f1e89dfb4115 |
| `Convergence/SmoothedCorrectionPair.lean` 43–54 | Original W and D, same partition, moment and width. | c6046fe4a4f0b64e70541ba6ffda770836745764 |
| `NewBatch09/Normal/SmoothingHistoryBudget.lean` 19 and `CutoffSmoothingHistory.lean` 15 | The history derivative is d(W−S_b W) under moment/error data, not the Hessian of the actual normalized comparison displacement. | 0333b1b8c0654f2d0ed05aedc91ced7480a186c0, bc9df1cc069407fbba07349e569f8f83b7201163 |
| `NewBatch09/Normal/PlacedPhysicalCorrection.lean` 31 | The finite physical metric residual and correction have other target fields; its input does not price this Hu. | 188050cf7d82f988d2a5b6a6e4b4378e57b5a2a9 |

The existing SC1 threshold prices high orders of the new first array itself on a contracted range of future h. Recovering Hu from that generic estimate would require dividing by μ and tracking the high-order old reference separately. Here the direct value identity removes that division and the finite estimate holds at every b,σ in the stipulated range. The known low guard supplies positive jets only through order three. No claim or production implementation is part of this research note.


Reviewed note: 7180 UTF-8 bytes, SHA256 `aeab2f6d2a9f74c965a268a9cb1c81e53d71e06b0b00f589a5b3e67a9fd8119d`, Git `12c8bac5d57fe402877f062927d36f46bb0cf7f0`. Its closing no-claim sentence records its preclaim research status; claim 7463250213 subsequently freezes this route.

The global value identity is checked using the literal `nativePosition` definition and `nativeChart_symm_apply`, which is valid for every model point. Thus the center subtraction is preserved before differentiation, and no membership or derivative at the center is invented. The two raw-Hessian derivative shifts reuse Mathlib's existing norm identity. The full outer Taylor window and its all-sampled-point buffer remain genuine premises. The tensor is the same actual D in the pair, though the first projection does not consume a D derivative estimate.

Existing WPR1/WSR1 source candidates remain pending native acceptance. This leaf only produces the actual incoming Hu budget and a consumer that removes the high du premise using that budget. It does not construct the old Hessian/normalized rows, old columns, synthesis floor, forcing, physical height or legal Q04 actuator. No dependency pin, lakefile, public root or foreign path changes.


## AC1 — the same smoothed comparison and its actual coefficient (claim 7463565451)

This is one anonymous consumer in `SmoothedComparisonCoefficientChecks.lean`, with zero new public names and no new objects. Its mathematical head and six-leaf graph are frozen before a production body. Root and the original proof/audit agents have read the whole candidate and plan; production/native status is **phase1-no-body**. Only after the two complete immutable publication readbacks may the original agents implement and audit it.

The baseline is HG1 phase-one commit `ead557594ff78f83545316d864324480b56542fb`. Pre-claim main was `6d6e2741de8aa1593a097eaa46b340a5ed13bded`, root `c9b72cf037922f75519ce5c1ac8941b59f8f2ddf`; root 13 and CriticalEmbedding 30 entries were read completely. The 12 root controls/pins and all actual mathematical dependencies are unchanged, own tree is still `8c4e3de04775129ff4009dff10e78d91e1a39873`, and there is no new applicable AGENTS/claims instruction. The current ledger has 795 complete comments through 7463542485; SHA256 of concatenated sorted id, NUL, body and LF is `e638672d892d0d51ef5715a8acb4dcae9e99e7715f2cc48cc13c55c692f6a960`. No competing same-object coefficient consumer was found. Older owners retain old geometry, normal frames, forcing and image membership, legal Q04 and finite corrections.

### Why this consumer is complementary

The complete original 1556-project-source intake is retained. The extra targeted scan found five files mentioning the actual smoothedCorrectionPair and nineteen mentioning inImageNormalCoefficient/halfCoefficientJetBudget, with empty intersection; the actual-pair/normalized-row intersection is also empty. The full original SmoothedMetricChangeBudget source was read: it prices the physical history/metric change but assumes the new row regularity, floor and numerical row table. Existing C2, WSR1 and HG1 checks each supply a different proper part, and their anonymous examples are not public constants.

AC1 directly calls the already owned public LG1/SF1/HG1/WPR1/WSR1 results and original B09 geometry/coefficients. LG1 is used independently at a/12; its small derivative consequence cannot be read from the SF1 conclusion that only gives a floor. The actual old Hessian table also pays the higher df table, so an independent old Mdf price is unnecessary. Infinity smoothness of the actual response comes from UniformPolar's smooth safe-class function and true smooth arguments, not from a finite WPR jet table.

Static import review of the five imports after HG1: zero new old-project sources, zero new earlier owned predecessors, zero new external roots or missing external native objects. The future body contributes just one module. This is not an import/build result. All original Lean/Mathlib/globalEmbedding/parallelization/local and SphereEversion source pins and reuse/license boundaries above remain unchanged; no lakefile change is needed for this consumer.

Original actual forcing image membership is still needed for exact normal-strain identities downstream. It is not needed for the stated smoothness and norm bound of the canonical coefficient, and is not silently claimed here.


## 2026-12-06: reuse of the actual finite normal displacement

The source of this note is the target tree `yang-wc25/global-isometric-embedding-lean@d168aac74c00c613596481203a011b8d9bff09c8` and its manifest-pinned dependency `yang-wc25/global-embedding-lean@3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The AC1 anonymous candidate at local source SHA256 `195429a6674c4eaec7720cd670009775d25418434fc66844a0d5e901720f418d` has undergone source review. Its native check is pending. Its anonymous declaration supplies no exported theorem name. The following is a source-level route for a caller with its coefficient conclusion and the associated actual column data.

## Displacement and position price

On the same open native set O, let F be AC1's actual fbar, U_i its actual transported νnew_i, W the actual forcing, and c the vector-valued `NewBatch09.inImageNormalCoefficient μ F U W`. The canonical finite correction field NC is exactly `NewBatch09.inImageNormalDisplacement μ F U W`, defined by `NC(x)=Σ_i c_i(x) • U_i(x)`. For x∈O, the new column normality already obtained by the compression formula makes every summand and the full sum belong to the new normal space. The supported global version of this assertion is a separate public theorem.

Full smoothness of c on O and of the columns on O gives full smoothness of NC by continuous-linear coordinate evaluation, scalar multiplication and the finite sum. The published `NewBatch09.contDiffOn_inImageNormalDisplacement` proves this from row and forcing smoothness, column smoothness and injectivity of the actual entry map, all available in the construction behind AC1. Its injectivity follows from the positive synthesis floor via `norm_le_bilinearEntries` and `Installation.UniformPolar.injective_of_lower`. The quantitative coefficient table together with its smoothness gives `JetBudget J σ O O c KC`, where KC is the exact `halfCoefficientJetBudget` used in AC1.

The old true ν_i had price V_i and its actual divided transported response had price Q_i. The identity `ShapeResponse.transportedColumn_eq` and `0<μ≤1` give `JetBudget J σ O O U_i (V_i+Q_i)` via `JetBudget.const_smul`, `JetBudget.add` and `JetBudget.le`. These component prices are available from the quantitative WPR/WSR construction inside AC1. A bare coefficient budget by itself contains no column prices.

For a reader with these actual component tables, define the fixed evaluation `L_i(v,z)=v_i • z` on `E q × E p`. The coordinate CLM `PiLp.proj 2 (fun _ : Fin q => ℝ) i` has norm at most one by `PiLp.norm_apply_le`; the scalar multiplication CLM has norm at most one by `ContinuousLinearMap.opNorm_lsmul_le`. Composing them gives the norm-at-most-one bilinear operator used in `JetBudget.bilinear`. Each actual summand has price `2^J KC (V_i+Q_i)`. Apply the public `NewBatch08.weighted_finset_sum_jet_le` with S=univ at every grade j≤J, using the open-set identity for iterated derivatives within O. Along with smoothness this gives the complete local position table

`JetBudget J σ O O NC (2^J * KC * Σ_i (V_i+Q_i))`.

The corresponding coordinate norm and the same finite-sum transfer to ambient derivatives are used in `NewBatch09.normalRowEntryMap_weightedJetBound`. Where a producer already supplies a genuine factorization `U_i(x)=frame(x)(strength(x)(single i 1))` and prices KE,KA for those actual factors, `NewBatch09.inImageNormalDisplacement_frame_jetBudget` directly gives `2^J (2^J KE KA) KC`. The AC1 componentwise route uses the transported columns without introducing any independently chosen factorization.

## Linear strain and the actual range

Write `A(x)=normalRowEntryMap μ F U x`, `w(x)=bilinearEntries n (W x)`. In the entry Hilbert space `EuclideanSpace ℝ (Fin n × Fin n)` the definition gives the exact coefficient `c=½(A* A)⁻¹ A* w`. On O the previous positive floor gives injectivity of A. Part 2 of `GlobalEmbedding.Paper.frame_gram_inverse_identities` says that the reverse Gram composition is `(range A).starProjection`. Hence, for every forcing, `2 A c=P_range(A) w` pointwise. The two complete slots in `NewBatch09.normalRowEntryMap_apply` identify this with the entry vector of twice the true synthesized row.

The local `NewBatch09.finite_normal_strain_eqOn` uses true new-column normality and first derivatives on the same O to give `μ⁻¹ • normalMixedTensor F NC = −2 • Σ_i c_i • normalizedNormalShapeRow μ F U_i`. Its entry vector is therefore `−P_range(A) w`. The orthogonality here uses the Euclidean norm of all ordered entries. The original tensor uses its bilinear operator norm. Recovering a form from its faithful entries preserves equality; the two norms induce distinct notions, and this calculation asserts orthogonal projection only for the ordered-entry inner product.

If the upstream forcing also satisfies `bilinearEntries n (W x) ∈ (A x).range` throughout O, `NewBatch09.twice_normalRowSynthesis_inImageNormalCoefficient` gives twice the original tensor synthesis equal to W, and `NewBatch09.inImage_normal_strain_eqOn` gives the exact normalized strain `−W` on O. AC1 prices c for arbitrary forcing and does not establish this range condition. This note supplies neither a forcing decomposition nor a Q04 correction.

## Support and one derivative of velocity

The inclusion `tsupport NC ⊆ tsupport W` holds unconditionally by the zero-forcing formula. A global-model-space conclusion needs the actual supporting condition `tsupport W ⊆ O`. With this condition, `inImageNormalDisplacement_mem_normal` gives global normality from local column normality, `contDiff_inImageNormalDisplacement_of_tsupport` gives global model-space smoothness under its existing regularity hypotheses, and `inImageNormalDisplacement_weightedJetBound_univ` extends the paid position table with the same price. The global strain identity `inImage_normal_strain_eq_of_tsupport` also requires the image condition on O. The single chart's global model-space extension does not provide a compatible field on all charts of M.

`NewBatch09.velocity_selfGram_jetBudget` accepts `JetBudget (J+1) σ O S NC P`, with O open and S⊆O. It gives `JetBudget J σ O S (fderiv ℝ NC) (P/σ)` and the full ordered self-Gram table at price `2^J (P/σ)^2`. To use it at grade J with the component route, prepay the coefficient and actual column inputs at grade J+1. A position table only through grade J does not pay this additional derivative.

## Pinned definitions and proof APIs

Paths below are relative to `CriticalEmbedding/` in the target unless the dependency is explicit.

| Source | Exact use and Git blob |
|---|---|
| NewBatch09/Normal/SupportedNormalField.lean 17, 38 | Actual finite sum and support containment, `afce30072d5a2ff932a821537967e766c680328f` |
| NewBatch09/Normal/SupportedNormalRegularity.lean 25, 42 | Open-set and supported global smoothness, `0935a5572850eecd404298a48cd2f1812d6c2655` |
| NewBatch09/Normal/FramePositionBudget.lean 22 | Position with actual frame and strength, `52b5310a35225079145760a255846737e0174460` |
| Installation/NativeAccelerationJets.lean 27, 36, 73, 86 | `JetBudget`, bilinear product, addition, scalar multiplication, `ee71b7160c7c263dea1551c6d3897382b15b3701` |
| Installation/ShapeResponse.lean 126 | `transportedColumn_eq` for the very same field, `7a17ee19ebf224cfc03a92d97366811fc6c2a068` |
| NewBatch08/PacketFamilyJets.lean 23 | `weighted_finset_sum_jet_le`, `3e85dcd8156a4a22fc6d3f263970bd0701024540` |
| NewBatch09/Normal/ShapeRowJetBudgets.lean 69–77, 102–109 | True coordinate norm and finite weighted sum as used by the existing row map, `a50a5338e08c53845dec20ff9789bcc44224dc63` |
| NewBatch09/Normal/ShapeFloorCoefficients.lean 32, 51–55 | Actual coefficient price and lower-bound-to-entry map, `18f1ab6a86a9404e44db071658e021df06d9263d` |
| NewBatch09/Normal/ShapeRowSynthesis.lean 34, 49, 54 | Tensor synthesis and true ordered-entry map, `038a4c1c4586eaa20541bb61622fd69db74e9a28` |
| NewBatch09/Normal/InImageCoefficients.lean 19, 23 | Explicit half and in-image recovery, `9a6461651a36cac6fdc0c59b4f893dab936a7300` |
| Dependency src/Foundations/GlobalEmbedding/Paper/FrameGramInverseIdentities.lean 12 | True range projection identity, `4a80c1e315f31fed761aeaf7d51d5e7bb4c42e05` |
| NewBatch09/Normal/FrameNormalStrain.lean 38 | Canonical two-slot strain with factor −2, `d3dbeb0ca4059845c0bba5f468bc47bb8c6b3f22` |
| NewBatch09/Normal/InImageNormalStrain.lean 28, 46, 58 | Actual coefficient, faithful tensor equality and local in-image normalized strain, `271f2e18c8e814031977974148f304e672980786` |
| NewBatch09/Normal/SupportedNormalStrain.lean 27, 44 | Global normality and supported in-image strain, `73a39b992b7fa0b63d5469e6dc292aaa0a8c0b7f` |
| NewBatch09/Normal/SupportedNormalJets.lean 19 | Same-price extension to univ, `52e96ecb6027e88d32f483b912f05c1f955b22fc` |
| NewBatch09/Normal/VelocitySelfGramBudget.lean 32 | Velocity and full self-Gram from grade J+1 position, `7b78a42926a9262a903d7faff914cc855148e9a9` |

All source-level steps use existing definitions and estimates. The substantive external inputs for moving beyond this local price include the forcing's image or complementary component, the supporting/gluing data of the actual correction, and the extra pointwise and derivative prices needed by a later operation. No new public proof or scheduled work is proposed here.


## PI1 source reuse and scope

Claim 7464743439 joins existing actual-chart geometry to the existing B09 row-image consumer. The fixed source matrix and exact declaration locations are preserved in the PI1 BLUEPRINT note and the full independent source attestations below in AUDIT. Target source baseline remains d168aac74c00c613596481203a011b8d9bff09c8; the latest preclaim source trees match it on every dependency. Mathlib remains 56a005855ea17e0b0958f73ec801ae140b0a1679 and globalEmbedding remains 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b. No additional package, copied generic dual theorem, new shape representation or norm instance is proposed.

Use `NativeShapeTransform.nativeProjectedHessian_rescaled_tangents` for the two actual rescaled chart slots and `mvfderiv_native_chart_coordinates` for their real operator. The native normalized row is already a projected Hessian contraction. `OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective` and the target tangent-space equivalence give actual coordinate bijectivity. The scalar coefficient conversion is exactly (sμ) times the physical dual coordinate; the row pulls back with its reciprocal.

Use the existing symmetric-square product/map/descent APIs and Mathlib `LinearMap.range_dualMap_eq_dualAnnihilator_ker`, which has no surjectivity or finite-dimensional premise over a field. Actual finite basis expansion produces the Euclidean coefficient. The existing faithful `bilinearEntries` and `normalRowEntryMap_apply` recover the original full two-slot form. The anonymous recipient calls `inImage_normal_strain_eqOn` once with its newly derived image hypothesis and unchanged regularity/normality/injectivity inputs.

The four directly relevant historical claims are 7416783604, 7416865379, 7443263598 and 7445035148. Their statements are component APIs, rather than this physical/native row-image iff. Installation donor rows of the terminal old graph do not give image membership on a later comparison; Q03 must still produce actual annihilation for the supplied comparison columns. Full normal spanning/strength is needed before identifying that joint kernel with ker II. Complex mixed carriers need realification or complex counterparts at their existing owners. No equality of chart-transported metric projections with the ordered-entry Euclidean projection is assumed. The full source note also preserves the derivative loss J+1 to J in the self-Gram estimate.


## PI2 reuse, direct scope and ownership

Claim 7465193850 reuses `normalRowEntryMap_apply`, `normalRowSynthesis_apply` and the actual continuous-linear `normalHessianPair`. Let P be `Fintype.linearCombination` of the supplied columns as elements of the actual normalSpace F x. The entry operator factors through the ambient inclusion of P for every real mu, so equality of P outputs implies equality of actual entries. Actual entry injectivity then makes P injective. The pinned `GlobalEmbedding.Paper.immersion_normal_rank` gives precisely p-n from the same actual differential; `LinearMap.injective_iff_surjective_of_finrank_eq_finrank` gives P surjective using q=p-n. These existing APIs handle q=0 without a basis selection or a duplicate generic theorem.

The original `native_firstJetNormal_eq` and legal chart inverse identities are used only in the anonymous bridge back to PI1. The public legal-chart certificate is kept as API scope, named _he because it is not required by the finite-dimensional argument. The public theorem requires no n<=p extra premise: the immersed differential already implies it. No division by mu occurs in the kernel proof; the anonymous PI1 call still retains its own mu!=0 input. The normal target is the same physical subtype containing true II(Q), not an independently chosen Euclidean fiber.

When a full old frame and actual common polar equivalence are already provided, use `nativeChartPolar_apply_normalEquiv` at the same fixed hgap for every column and then `Submodule.map_span`. `actualNormalPolarEquiv_operator` identifies its ambient action with the existing transported operator. Do not choose different existential isometries for different columns and do not write a new transportation-spanning wrapper. AC1 instead quantifies arbitrary q and columns without a full old frame/strength representation; PI2 supplies the distinct entry-injectivity plus exact-count route in that setting.

The source matrix and exact pinned blob references appear in BLUEPRINT and the original independent receipt below. Root additionally read the complete ImmersionNormalRank, ShapeRowSynthesis, HessianPair and ConstructionNormalEquiv sources, plus the exact finite-dimensional and native-normal APIs. Fixed Mathlib/globalEmbedding and all manifest entries remain unchanged. The two new direct external roots are existing `GlobalEmbedding.Paper.ImmersionNormalRank` and `Mathlib.LinearAlgebra.Finsupp.LinearCombination`; static availability is not a native build result.

Prior claims 7443228935 and 7445035148 supply regularity and row/entry estimates; 7444279829 concerns actual normal fibers of a specified stabilized graph; 7449413717 concerns stress coordinate transport; 7461975957 provides a predetermined-ball normal two-frame; 7464966677 provides the initial diagonal seed and constant normal columns. Their scopes are retained. PI2 is the actual full-column kernel identification from immersion, exact count and the entry map. It is not the construction of any of those frames, the paper's mean or mixed forcing, signed normal-onto, support/gluing, or Q04. The paper's held menu alone has the wrong count; include all remaining normal columns before using q=p-n.


## PI2 same-field upstream and downstream source handoffs

The candidate archive preserves the complete 19303-byte physical-forcing handoff and 9520-byte canonical-normal self-Gram handoff with both original independent reviews. Root read both complete notes, the relevant TeX passages, the original metric projection and the four exact downstream declaration heads. This is reuse and mathematics review, without a new Lean execution.

On the same actual comparison Fbar, Q03 must still construct the genuine projected global mean identity or the guarded inhomogeneous mixed solve. Existing full kernel readings, weighted metric projection and both actual chart slots then give the needed annihilation. For this direction an actual factorization through true II gives ker II contained in the row kernel; a coordinate entry projection or a null equation for a single coefficient does not replace the full forcing equation. The native metric convention contributes s^-2 to the physical two-slot reading. The mean excess is passed as W. For the mixed residual u=i (κ⊙c₀)-T/2, the existing half coefficient and -W strain require the matching real/imaginary parts of 2u, or of 2a*u when the carrier is included. This is the adapter normalization already consistent with the manuscript, not a claimed manuscript error. The original guard, envelope error and actual solution family remain upstream.

For that same N=sum c_i U_i, the existing PB2 position table at grade J+1 gives spatial dN at J with price P/sigma and full self-Gram price 2^J(P/sigma)^2. Q04 velocity grade k+2 thus needs the grade k+3 position data, with the actual width condition or an explicitly paid weight conversion. Spatial dV does not assert time or moving-parameter derivatives. The actual physical placement is (s*mu)N((z-c)/s). With the original g and F-Fbar=mu*Werr, the existing normalized metric identity is Delta H-W+mixed(Werr,N)=-Gram(dN,dN); the history and all overlap cross terms remain present. A bare squared h^(2/5) velocity estimate gives h^(4/5), not the Q04 h^(2+1/8) residual. The existing Q03/Q04 producers must still cancel the lower terms for the same complete correction. No new wrapper is proposed.


## PI3 direct reuse and exact normalization

The fixed NativeShapeTransform gives the projected native Hessian on the actual unscaled chart derivative De in both slots as s times the same trueSecondForm. Thus the normalized row reads mu^-1*s times a functional on the actual physical image. This is distinct from using both rescaled slots s^-1*De; no cancellation by mu occurs here. The source column may contain a tangential part. The finite-dimensional dual and injectivity inequalities are reused without a general rank wrapper. The anonymous consumer directly imports Upgrade.ProtectionSupported for the already-public actual onto/rank equivalence and Phase1.Interfaces for stress_kernel_finrank. The existing global PhaseRegular route requires different actual input.

The three fixed imports of the producer expose its standard APIs. The consumer has the three explicit imports in the frozen head; its broad Upgrade closure must be paid by the later native/Lake gate. A readonly inventory predicted 44 presently absent trace/olean module groups (34 GlobalEmbedding, 8 Upgrade, 2 Mathlib), partly already needed by PI2; that is inventory, not a build result or immutable future cache count. The original packages and lakefile are unchanged.

### Implementation references

The notes use the fixed project, export and mathlib commits in the PI3 review. They describe an uncompiled implementation route and leave the three reviewed phase-one texts unchanged.

- Let `N := normalSpace … F x`, `II := trueSecondForm F hF x`, and `R := II.range`. For an actual input column use `r i : Module.Dual ℝ R` equal to `(innerSL ℝ (U i y)).toLinearMap.comp (N.subtype.comp R.subtype)`. The two inclusions respectively send the physical normal subspace into the ambient space and the actual range into the physical normal. The composition is algebraic. It needs neither an inner product on the domain symmetric square nor an independently chosen normal basis. At an actual product Q one can evaluate on `(⟨II Q, ⟨Q, rfl⟩⟩ : R)`. If elaboration needs the ambient coercion at a general `t : R`, spell it as `((t : N) : E p)`. Mathlib `Analysis/InnerProductSpace/LinearMap.lean:164,172` defines `innerSL` and gives `innerSL ℝ u v = inner ℝ u v` (Git `9e464cfcd28bd0ac75d7d79f814305a6c88a4a28`).
- Use ordinary coordinate families as the domain of J. A coefficient map is `LinearMap.proj i : (Fin q → ℝ) →ₗ[ℝ] ℝ`. Its `.smulRight (r i)` is a linear map into `Module.Dual ℝ R`. Sum those maps over Fin q with that exact result type. `LinearMap.smulRight_apply` gives `(l.smulRight d) a = l a • d`. Evaluating the resulting dual on t gives Σᵢ aᵢ⟨Uᵢ(y),t⟩ by two finite-sum evaluations. The displayed type annotation fixes the parameter ℝ and constant family in the projection. Mathlib `LinearAlgebra/Pi.lean:83` (Git `6a972a7d5173b038866dbc073a26cfcad051c9af`), `Algebra/Module/LinearMap/End.lean:314,323` (Git `92cb2b2ce191a91ff9e899cf47aa0d383b2da51e`) and `Algebra/Module/Submodule/LinearMap.lean:269` supply the three operations.
- `coords := EuclideanSpace.equiv (Fin q) ℝ` has type `E q ≃L[ℝ] (Fin q → ℝ)`, so the B09 coefficient for the ordinary family a is `coords.symm a`. Its i-th coordinate is definitionally a i. This is a continuous linear equivalence, with no isometry claim for the pi sup norm. Mathlib `Analysis/InnerProductSpace/PiL2.lean:296` (Git `faca794e57c6dbf186f94af4036b58d449d0d0d9`).
- For `hab : J a = J b`, evaluate hab at the same actual range element by `congrArg (fun l : Module.Dual ℝ R => l t) hab`. The term to multiply on both sides is μ⁻¹ s because this version chooses the unscaled De. Use `normalRowSynthesis_apply`, `normalizedNormalShapeRow`, `normalHessianPair_apply` and `nativeProjectedHessian_chart_tangents`. Both `nativeSecondFormArray … b d` and `nativeProjectedHessian … b d` are the same projected Hessian by definition. A typed local equality for this matrix entry avoids global simplification of two Hessian definitions or proof-dependent tangent casts. Pull the common scalar through the *finite sum*. Taking the equality between a and b directly avoids an extra kernel-zero conversion.
- Obtain equality of the two synthesized full forms by two applications of `ContinuousLinearMap.ext`, whose hypothesis is pointwise equality. For each slot lift a native vector along the same chart differential. With that form equality `hforms`, the closing expression is `coords.symm.injective (hinj (congrArg (bilinearEntries n) hforms))`. The coercion required by hinj is definitional from `normalRowEntryMap = (bilinearEntries n).comp (normalRowSynthesis …)`. This exact final expression already occurs in the frozen PI2 source at line 60. No basis-coordinate reconstruction or invocation of `bilinearEntries_injective` is needed. Mathlib `Topology/Algebra/Module/ContinuousLinearMap/Basic.lean:184` (Git `3aa8a4b1764c8a47541336e448ad0af111121f0d`).
- The final dimension inequality is `LinearMap.finrank_le_finrank_of_injective (f := J) hJ`. Rewrite its domain and target using `Module.finrank_pi` and `Subspace.dual_finrank_eq` respectively. A static traversal of the producer's three frozen imports finds the original source modules for the algebraic operations, chart differentiation, Euclidean-space equivalence and this rank inequality. No native query was run.


## PI3 implemented source candidate and existing interface consumption

The phase-one declaration and micrograph are unchanged. The new producer uses the actual range `R = (trueSecondForm F hF x).range`, its inclusion in the physical normal space, and that normal space's inclusion in the ambient Euclidean space. Each measured column defines an ordinary real linear functional on R. Their finite linear combination is an algebraic map from `Fin q → ℝ` to `Module.Dual ℝ R`; finite-dimensional duality and the existing injective-map inequality then give the desired row-count bound. This avoids a new general rank, duality or surjectivity theorem.

The same unscaled chart differential appears in both Hessian slots. The previously proved chart identity supplies radius s, and the actual normalized row supplies mu inverse. The source uses the product mu inverse times s and never cancels it. Full synthesized-form equality precedes the faithful ordered entries, and only the given entry injection is used to recover the coefficient. Neither normality nor smoothness of U enters this pointwise argument.

The anonymous consumer imports the original three frozen modules. It calls `GlobalEmbedding.Upgrade.trueSecondForm_surjective_iff_finrank_ge` with the same actual differential and full count q=p-n, then `immersion_normal_rank` and `CriticalEmbedding.Phase1.stress_kernel_finrank`. The actual differential also gives n<=p through the two tangent model equivalences; this pays the natural subtraction in the critical branch. The producer does not infer full normal count from a partial or held menu.

The complete sources and original reviews are archival candidate data, not importable accepted modules. They do not supply the actual geometric floor, a family of immersions, global smooth kernel data, a quantitative inverse, the original Q03/Q04 forcings, or the final embedding. Existing owners retain those obligations. Prepared public/private queries and their output validator are text only. Synthetic JavaScript log fixtures test parsing and cannot certify a Lean theorem or equality of its full signature.

The recovery handoff preserves the original canonical and independent tools, one shared lock and provider ordering. The old driver has no existing PI3 dispatch flag. Its old 127-product preflight only covered V1/V2/Checks. Historical missing-product counts are not a reconstructed current cache inventory. No toolchain, dependency pin, foreign path or in-flight native request was changed by this work.


### Existing route from the same row floor to the physical kernel bundle

The complete current reuse handoff is `floor-kernel-handoff-v3.md` inside the records archive, 6141 bytes, SHA256 0d865b72ce7dd3a79bf3a9df0f747ecdd01ae4f57054c793bf2fba362ea7cf92. It adds no declaration or claim. The actual SF1 synthesis floor transfers with constant one through `norm_le_bilinearEntries`; `UniformPolar.injective_of_lower` then provides PI3's actual entry injection. The same map's LG1 derivative floor is a separate condition, transported through the genuine inverse-chart derivative to obtain physical immersion. The full normal count still needs the same actual inventory.

For a full-base construction, each point needs onto for the same smooth immersion. The existing ambient row `stressTrueSecondFormAmbient` is smooth under all-point immersion and has the same kernel as its normal-valued version. Actual normal onto and `stressFiberEquiv` identify its ambient range with the physical normal space, hence its rank is p-n everywhere. Existing `constantRankBundleKernelPrebundle`, its smoothness and rank theorems then apply with finite normed models. This does not assert onto the full ambient Euclidean space.

The target model of the existing normal prebundle is an ordinary Pi space with its sup norm. A dimension identity does not make that target a Euclidean inner-product model for the more specialized epimorphism APIs. StressKernel does supply the relevant quotient inner product on its symmetric-square source; arbitrary source and target instances must still match the chosen bundle. The ambient constant-rank route needs no silent model replacement. Local fixed-coordinate kernel-chart shrinking likewise requires its actual finite-dimensional inner-product models and smooth coordinate row. Smooth metric projection uses the specified stress metric, supplied by `stressRiemannianMetric g` when it is induced by the original prescribed tangent metric. These hypotheses, along with the actual row family and full covering, remain explicit upstream obligations.

## Joint material geometry: existing family APIs and first recovery successor

The [fixed-source handoff](verification/executor-recovery-01/material-family-reuse.md), with its independent review in the checkpoint records, uses the actual LG1 jet and the inverse material chart to obtain physical derivative injectivity. Existing globalEmbedding APIs provide joint normal projection and actual spatial Hessian jets on their stated open parameter domains. The buffered-atlas true-form identity retains the same map, inverse frame in both slots and normal inclusion; no reference normal identification is required for that route.

For a family, build the true row over the chosen parameter/material base with the pulled-back material stress source. Joint smoothness and pointwise constant rank remain real inputs; a single slice or arbitrary compact parameter set cannot supply them. The corner-chart route retains within-domain, MapsTo and uniqueness hypotheses. NB05's pullback comparison applies to a genuine pulled-back row. C02-MP and C02-UM remain distinct existing claims; UM's archived translation example is candidate-only.

The [SC1 dependency difference](verification/executor-recovery-01/sc1-checks-fixed-source-delta-01.json) compares complete fixed source graphs without treating the running upper as completed: 3797 shared sources agree, 35 source modules are new, and no new Mathlib module is required. Its predicted rebuild count is conditional on successful first-Checks reuse; Lake must check the actual traces. These are reuse and recovery records, with no additional mathematical claim.

## SC1、LG1 与后续消费者的定点复用（2026-12-07）

新复用证据与原字审查在 [sc1-preparation-lg1-repair-01](verification/sc1-preparation-lg1-repair-01/README.md)。SC1保留先固定F/图/尺度与有限高价、再选阈值、最后引入h/u/W/D的量词；j≥2时平滑正阶取k=j−2，权重b^(j−1)恰剩一b。原F的高阶价与同一Fbar实际firstArray之差由同一b控制，消费movementQuota使用同一个h。它的fresh只需2 own+42 foreign CE，不需把首包V1/V2产物加入自有namespace。

LG1仅补用原ha₀来完成匿名消费里的线性比较，不添任何数学前提。新body5235B与原冻结头及postproof附录同字，原源仍保留。原代码中两个选定事实只能给3μδ₀≤a₀/4，ha₀给a₀/4≤a₀/2。SF1三处限定算术与C2实际normal列、WPR的μ/2区间/J+1价、WSR同一actualrow、HG的J=0及σ≤b≤1、AC旧α经SF1变α/2，都有定点源级复核，未因此新增公名或替代原上游几何任务。PI1使用s⁻¹De两槽与sμ，PI3使用De两槽与μ⁻¹s；PI3消费先从同一物理mfderiv单射导n≤p再做自然数相减，不能省略该前件。

LG1固定源码增量79=7CE+22GE+50Mathlib，有5份旧CE本地缺文件待原字恢复。新39 foreign CE/6直接源图和12旧lower的trace/sidecar清单已归档，后者只证存在不证Lake新鲜度。唯一未在12lower中的Positive已有同pin15文件、2147501B可复用；只计划最低优先级的最小补层，不动原provider票或在途upper。未来canonical/direct/query须明确绑定同一个LG1 v2候选，宿主旧5228B和有效5235B分别记录。

以上全部属于实际编译前的复用/修补准备；首包仍在运行，后继未排队。上一a4d59837的双全文读回原票随包保留，完整主定理与上游actual forcing/residual支付仍OPEN。

## LG1 prepared continuation and exact image/endpoint reuse

The additive [LG1 runtime checkpoint](verification/lg1-runtime-preparation-01/README.md) reuses the reviewed recovery workspace and the exact SC1 predecessor instead of changing their fixed inputs. The LG1 strict view uses the same package upper and bottom-to-top lowers as canonical; only the reviewed Positive supplement is added below the two existing Mathlib lowers. Its 39 foreign CE module paths and six direct imports are fixed from source. New-cache existence is not a freshness or native proof claim.

For original Q01 pure returns, B08's row-coefficient decomposition supplies an image functional with the complementary stress error retained. PI2.C receives the correctly normalized physical two-slot image part, while mixed and mean producers must supply their own exact full-kernel equations on the same Fbar. The source review preserves the factor of two for mixed forcing and the existing half in the mean normal coefficient.

The endpoint review reuses the established B10/TB10 and original Endpoint analysis, and adds current complete declaration heads plus the actual original-g residual and auxiliary-distance roles. It preserves empty and arbitrary finite-component sources, nonorientability and the one-map conclusion. The absolute geometry constant and the common actual construction history remain upstream obligations. No new node or weakened theorem was introduced.

## Completed artifact reuse after actual failure

See the [failed-recovery/PI1 evidence](verification/failed-recovery-pi1-repair-01/README.md) for the fixed 89 successful upper groups and unchanged 3,740 lower traces. Their source, actual output and sidecar identities are retained. The two interrupted modules have no usable current artifact in the explicitly searched locations; historical successful-build hashes do not provide loadable files. Future Lake freshness remains a separate obligation.

The original 41-module gap is disjoint from PI1 v2, PI2 and the PI3 producer. SC1/LG1 each retain four other unfinished dependencies; PI3 Checks retains Interfaces. The complete ten-source-closure comparison justifies selecting PI1 for independent validation, without changing any prior success prerequisite. PI1 must supply its 110 additional consumer source names and use the exact repaired producer in its own canonical, strict and query contexts.

The sole PI1 proof change reuses the pinned Mathlib dual-annihilator interface. It preserves the physical stress kernel, same chart derivative, scale, normalized row map and symmetric-tensor reading. The complete public and anonymous consumer types are frozen as before. All candidate/query records remain source-only until real compilation and complete standard-axiom outputs.

## Independent PI1 preparation and exact recovery limits

The checkpoint `verification/pi1-independent-preparation-01` keeps the previously read source/artifact plan and runtime-input contract in full. The intended 37-file workspace consists of 31 project sources (24 archived missing-host files, six unchanged host sources and the repaired PI1 source), four original controls and two byte-identical probes. Only seven TensorInterfaces files are intended for new copying; the fifteen Positive files remain readonly. The materializer's third draft records actual exclusive creation separately from reuse of a matching existing file. None of these copies has run.

The old complete 3870-row provider archive was recovered from its published Git blob and inflated in V8. The new 3758-row index still lacks complete recovered bytes; its former physical verification and exact compressed/plaintext identities remain historical evidence. Of the 24 missing original-host sources, actual historical providers are 21 files in an existing project snapshot, two LG1 source supplements and one TB02 source. Their current availability is unknown while the executor is offline. The original host absence flag does not mean the recorded supply path was absent.

Fixed Lean 4.35 sources distinguish setup-directed canonical imports from first-root direct imports. The new intended strict root must merge verified foreign CE objects with only fresh PI1 own outputs. Complete type/axiom event parsing complements the original pinned query verifier, and a subsequent independent review must still inspect the actual statements and object origins. No dependency gate, source premise or custom axiom is introduced or removed.


## Same forcing, same rows, and the actual native residual slots

The existing PI1/B09 interface now has a precise source-level coefficient calculation in `verification/pi1-layout-preparation-02/physical-half-coefficient-source-review.md` and `actual-residual-scaling-review.md`. For D=de, L=D/s and B_i(Q)=⟨U_i,II(Q)⟩, fixed NativeShapeTransform gives B_i(v⊙w)=sμ S_i(Lv,Lw) and S_i(Dv,Dw)=(s/μ)B_i(v⊙w). B09's full synthesis identity and actual row injectivity identify its canonical coefficient. If W(L,L)=2β_L(B/μ), then NC=sβ_L; if W(D,D)=2β_D(B/μ), then NC=β_D/s. The same W has β_D=s²β_L. These equations retain the same ordered columns, actual F and forcing, and do not identify off-image projectors.

Root fetched all five cited existing source files in full at 2ca603ab, 23730 B. NativeResidual's local D is the inverse chart derivative J; its actual residual pulls back as W_native(a,b)=R_phys(Ja,Jb), so a genuinely factored physical component selects the ordinary forward-D branch after the chart inverse identity. Existing StrengthenedFrameShape records strength.adjoint ∘ frame.adjoint, and replaces strength.adjoint only with the explicit self-adjoint premise. No duplicate Lean wrapper is introduced. Original residual image membership, actual component factorization, and arbitrary ambient normal-vector identification remain separate obligations. This is source/mathematical review only, with zero new native acceptance.


For the signed mean residual w_a=H₀(t_a)−Y_a, the new signed-mean reviews reuse metricKernelProjection_orthogonal/of_mem directly. Equality of P(H⁻¹ℓ_a) and P(H⁻¹m_a) yields annihilation on ker B without an extra surjectivity premise for that final implication. A dual equality ℓ_a∘P=m_a∘P is another sufficient input; they are not identified without the needed metric identities. In producing the equality, R_i is defined on the actual K=ker B, so P(H⁻¹m_a) must first be proved to inhabit K or supplied as a K-valued target. C_i R_i=id_K, C_i q_i=0 and the squared partition identity then give cancellation, provided the actual leading operator is already identified with Σ_i C_i t_i. Neither abstract weights nor a standalone right inverse defines that operator. The precise inclusion needed by PI1 is ker B_U⊆ker B; an arbitrary partial normal menu gives no such inclusion. Original Correction #8 Q03.02–04, B01 center transport and B08 packet roles remain unchanged. No new Lean declaration or native result is introduced.


## Recovered PI1 source identities and C2 actual-column reuse

Reuse of the complete ThirdBatch01 preparation archive and ThirdBatch07 source inventory recovered the fixed identities of all 3758 PI1 consumer inputs. The root separately fetched and decoded those originals plus our older 3870-provider archive, then rebuilt the identical 782915B table e81147cb. The 3648 shared Git identities, all 110 extra Git/SHA pairs, 48505834 source-byte sum and four historical producer/consumer name and name+Git commitments all match. This avoids rereading thousands of source files.

A bounded supplement used 20 actual Mathlib and 33 actual GE sources. The exact 72-GE incoming certificate uses the original project and extra-source import rows plus those actual GE import declarations. The root checked each edge and path. The complete old source-index JSON/gzip, contextual fields, original parser and full ordered import lists remain separate missing artifacts. The new table is not substituted into any selected controller, policy or prior gate. Current physical file/cache availability and new native acceptance remain unobserved/zero.

For C2, reuse the literal smoothness proof in NewBatch09's FrameMetricUpdateBudget and FrameMetricChangeBudget: hframe.clm_apply (hstrength.clm_apply contDiffOn_const). The caller must use those actual columns, or give nu_i(y)=frame(y)(strength(y)e_i) on the whole same open window, and apply ContDiffOn.congr. Pull physical fields back through the legal native-chart inverse into their stated physical smoothness window. The row formula keeps strength.adjoint unless the explicit self-adjointness/coordinate identity is paid. A newly chosen frame or good-copy plateau on a closed support does not identify the installed ordered columns over the whole window.

The frozen C2 nu-infinity hypothesis is retained. Its necessity is documented by a complete mathematical sphere/zero-displacement example for the hypothetical deletion; no Lean instance, counterexample to the paper or new theorem is asserted. Same-history actual columns and smooth strength remain original Installation I02/I03/I04 data. The associated old-41 intersection calculation is scoped to archived source graphs, with no current cache claim.

See verification/pi1-source-identity-recovery-01/ and verification/sf1-c2-column-handoff-01/ for the complete identity table, reproducible recipe, actual source evidence, original reviews and prior publication receipts. Existing modules, heads, bodies, dependency ownership and all native gates remain unchanged.

## Same-map held/full kernel interface and recovery-input reuse

The existing PI2 full-count hypothesis cannot be silently replaced by the smaller paper held count. On the same material fiber H=D II, ker H/ker II is range(II) intersect ker D. At full critical rank with q=(n-1)(n-2)/2 held rows, the remaining obstruction is a covector on an h=n-1 dimensional complementary fiber. Its zero test is intrinsic; local coordinate frames need not glue as a global ordered normal frame.

Reuse Stress.surjective_prod_iff_held_kernel and ambientCompression_restrict for the literal same rows; Phase1.nestedKernelIsometry and its metric equality preserve the same stress vectors. NB05's actual ordered prefix axes give the h zero tests by backward decomposition. Their later row readings may be nonzero, so each test is not generally an individual beta coordinate. The stable-splitting total-space theorem states continuity; smooth lifted sections use the separate smooth Riesz lift, induced metric and kernel inclusion with their original hypotheses.

The existing complete PI2 consumer remains a route for full-normal stress compatibility once the actual full columns, row injection, chart slots and regularity are supplied. For a partial menu, actual mean differences require complementary same-point readings, or a direct identity with a finite displacement using those columns. FrameNormalStrain supplies the latter only after its individual coefficient/column differentiability and actual normality premises, or via the separate total-normal-displacement identity. The L=s^(-1)D and D slot factors remain2/(s mu) and2s/mu respectively. Gram coefficient uniqueness assumes genuine image membership.

The new review includes13 reused/full-read Lean primary sources totaling93006B, four exact PI2/PI3 candidate bodies14999B recovered from two immutable archives, and the actual Correction proof blueprint. It adds no implementation and does not redo the full dependency closure. The local quadratic graph countermodel is confined to a hypothetical deleted-count interface, with the frozen head preserved.

Runtime reuse is now narrower and explicit:34 permitted canonical source/import lists are available, but the selected programs still require the unchanged original gzip/raw index and actual host/mounted products. Controller checks10 current package HEADs; layout binds mounted source bytes and actual facets separately. Five unchanged scripts passed actual Python syntax compilation only; no original runtime or Lean gate was restored. See the complete original reviews, scope corrections, exact source identities, command recipe and actual tool results in verification/physical-kernel-runtime-review-01/.

## Reusing the high gain for refined material shape prices

See `verification/refined-material-jets-review-01` for the complete root/proof/reuse/independent source reviews and exact identities. Existing WPR1 and WSR1 accept arbitrary positive weight, while HG1/AC1 publicly constrain σ≤b. The unrelaxed `chartSmoothing_displacement_high_gain` at k=j−1 gives the same actual Hessian displacement the positive-order price b^(1−j). For each p, η_p=b^((p−1)/p) has η_p^p=b^(p−1) and η_p^j≤b^(j−1) for 1≤j≤p. Shift the p+1 derivatives of df/du to at most p derivatives of their Hessians, then reuse WPR1, actual-column germs, and WSR1 on the same open observer. All low first-jet, smoothness, normality and scale conditions remain. Each p has its own weight; finite maxima of preselected prices cover finite J.

For a later block, fix the attained baseline, s,μ, full old fields and legal observation windows before bounding the finite higher derivatives. If A≥1 bounds orders 2..J, b≤1/A pays b^(j−1)||D^j Z||≤1. Orders 0 and 1 retain their genuine existing prices. Derivative suprema may be purchased on compact K, but the called theorems still require an open O inside the priced region and all original buffer/floor/normality hypotheses on O. The actual operation's forcing, image condition and mean equation remain separate inputs.

The installation reuse has two distinct normalizations: UniformInitialShape bounds the same raw position derivatives divided by Aθ and, at its separately selected grades, by fixed μ₀. Thus Hf≤ε min(Aθ,μ₀) and old normalized rows pay ε min(Aθ,μ₀)/μc times the bilinear column price. Preserve the chosen graph and a common advance ceiling; AC1's stage μc is not automatically μ₀. InitialShapeRadius instead fixes the actual immersion/divisor before shrinking its radius. H2SingleWitness's padded graph and ActualMetricHistory's supplied-history telescoping do not identify the installed F* without the endpoint equalities.

`normalizedNormalShapeRow_frame_apply` reads S†E†II/μc exactly, and the self-adjoint variant requires its explicit adjoint equality. Polar transport of the same strengthened columns supplies the new coordinate identity only when all ordered rows, strength and chart slots are actually matched. All r=q+h normal coordinates, rather than only the held sublist, are needed for the manuscript's full array estimate unless a controlled reconstruction is supplied. The existing native shape transform fixes both s factors. No new public producer is warranted by these source observations alone; the next minimal consumer, if absent, still needs its own registered no-body freeze before any proof body.

## WSR1.RC implementation reuse

The implemented anonymous candidate uses the existing WPR1/WSR1 public producers, `JetBudget.bilinear`, both actual-column/actual-first-array germs and the true-normal row's existing C^p theorem. Its two frozen imports are unchanged. The fixed Mathlib real p-th root supplies t^p=b; natural ordered powers then give η^j≤b^(j−1) through p. `norm_iteratedFDeriv_fderiv` is a general currying-isometry norm identity without an extra smoothness premise, so it supplies the p+1 first-array shift from the p Hessian table.

This stage freshly read three complete fixed Mathlib files totaling 168006B; eight previously acquired exact project/candidate texts were reread without treating them as new GETs. The source inventory distinguishes provenance and makes no compiled dependency-closure claim. Original reuse notes 2516B and 1529B are preserved, including the actual import ranges read by that role.

No new public theorem is exported by the 7600B anonymous candidate or its reversible private probe. Its conclusion has a complete source proof but has not been accepted by Lean. HG1's actual high-gain primitive may supply the refined Hu table while preserving rho; that next interface still needs scoped claim/freeze before implementation. No ordinary σ≤b bound is silently upgraded to an η>b bound.

## HG1.R: reuse in the implemented refined Hessian source

The candidate reuses the original HG1 zero-grade witness, the existing chartSmoothing smoothness and chartSmoothing_displacement_high_gain results, native-position/chart identities, actual Taylor windows and Mathlib's exact derivative norm shift. No kernel, convolution or polar-calculus theorem is duplicated. The fixed 16-entry source inventory totaling 185716B is reused from phase one; new external source GETs in this body phase are zero. Original acquisition labels refer to their original phase-one reads and do not claim new reads here.

The complete 7834B source and 608B probe are reconstructed from their original agent text and independently hashed. Old HG1 remains an archived dependency requiring native acceptance; its source review is not a compiled provider. Both original independent source reports, all four phase-one publication receipts and the exact original body release are archived. The reused source inventories and future full type/axiom query requirements remain distinct from native validation.

The separate prospective amplitude design keeps the original low guard while normalizing by a clipped positive scalar. It is not part of this source theorem, has no new claim or proof body here, and does not pay the remaining same-operation row/forcing/global inputs.

## Reuse edge from actual smoothing to full-amplitude polar response

WPR1.A directly consumes the original WPR1, JetBudget.const_smul/le and the real frameResponse definition; it does not reimplement polar calculus. The body-phase source review reuses the existing 16-source/100517-byte inventory; its 9/7 acquisition counts describe the preceding interface phase, not new reads now. Same-width constant normalization preserves the actual nonlinear input.

HG1.RG consumes HG1.R and the existing first-order chartSmoothing_native_jet_le, kernel L1 cap, native-chart smoothness and Mathlib derivative norm identities. Existing HG1.C/AC1 use combined prices involving old A/a12; WPR1.C assumes du's table; GradientTable concerns an installed history. None exports the proposed same-pair linear-B smooth-gradient budget. The first derivative estimate pays the missing value of du without a C3 observer requirement at J=0.

The original reuse role traced the UNION of the two old producer closures: WPR1 has 28 CE+70 GE; HG1 has 65 CE+82 GE; intersection 25 CE+70 GE; union 68 CE+82 GE including the two roots. The 148 foreign inputs are 66 canonical CE and 82 fixed GE sources, checked by that role against the actual trees. This is a union, not an assertion that each branch uses every input, and it is not compiled closure evidence. The old container remains Git cfb352973863ab0f5bd62e0cd34832ec64c65462; its WPR1 8659-byte and HG1 9807-byte values are now separately archived unchanged for the existing service's overlay protocol.

TB01's frozen 35 old project commands contain only eight of these GE predecessors and none of the needed CE targets. Its complete frozen 45-command plan remains untouched. The existing external queue may consume the four exact temporary mappings and build both top targets from a pinned commit. Fixed native results are still required; Mathlib-cache availability does not assert GE/project build success. The root's prepared plan keeps the old execution-domain UNKNOWN states and the unfulfilled original PI1 input identity separate.

## Reuse after the concrete native failure

The repairs use existing Mathlib operations: ContDiffOn.const_smul with the exact real scalar already in W/Hhat, and ContinuousLinearMap.toSeminormedAddCommGroup from the pinned Operator/Basic declaration. The nested structures are explicit local instances of the same canonical operator norm. HG1.RG reuses HG1.R, the general first-order chart smoother estimate, atlas windows, kernel L1<=2, smooth fderiv on open sets and iterated-derivative norm shifts. No additional dependency pin or duplicate foundational theory is introduced.

Under OWNER_DIRECTIVE, the original Q/installation/convergence owners retain their modules. Existing `actual_metric_transfer_comparisonResidual`, `installed_map_difference`, `actual_transfer_chart_contraction`, V1/V2 and the scheduled endpoint are the integration route. The actual global return, its full velocity table, low-defect prices, smoothing errors and quotas must refer to the same physical history; current source bounds do not construct that history. Read incremental coordination comments and use the existing Colab queue rather than repeating full historical API scans.
