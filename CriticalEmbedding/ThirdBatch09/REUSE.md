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

