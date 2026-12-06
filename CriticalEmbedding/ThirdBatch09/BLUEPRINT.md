# Third batch 09 finite velocity to physical series

Phase 1 signature proposals at d168aac74c00c613596481203a011b8d9bff09c8. Text headers have no proof bodies. Paper revision 60a95780c6dbbfca98a43b67b6837965cf17ff1d.

| Node | Input | Output and dependency | Pinned paper lines |
|---|---|---|---|
| V1 | Position value and weighted differential jets of the same native increment on an open window | Ordinary iterated derivative of that increment bounded by the same block constant times h to power 1/3, at all orders up to observedGrade. Reuse NativeVelocityTable, observedGrade_le_nextOutput and operation_decay_powers. | 3361–3375, 3474–3495, 3571–3584 |
| V2 | Raw finite velocity and value tables for one scheduled U, together with its material representatives and their exact placement at fixed s, μ | Use V1 to populate all orders of chartJets_of_material_atlas.hbound with multiplier 1. This produces the exact per-point hgraded for scheduled_embedding_of_chart_residuals_and_budgets. The compact chart window is chosen once for the sequence and the physical multiplier may depend on observation order. | 3308–3326, 3636–3675 |
| Existing independent edge | Actual next original-g residual in the finite material charts, with block entrance price, or a bounded already normalized full tensor | fixedChartResidualBounds_of_material_block_estimates or fixedChartResidualBounds_of_finite_material_normalized_bounds supplies hres | 3520–3529, 3563–3570, 3672–3676 |
| Proposed integration check | V2 for the endpoint move, existing hres, existing height budgets and margins | Anonymous consumer of the unchanged scheduled_embedding_of_chart_residuals_and_budgets. The physical limit is the same initial position plus the pointwise series of this move. | 3662–3715 |

Q04 must still produce a single smooth physical correction meeting the value and velocity bounds together with its comparison bound. In particular an arbitrary additive constant in the increment preserves all velocity derivatives. The separate value estimate is essential for summability, even at order zero. Remaining inputs include the material window with its actual representation equality, legal finite steps, quota, physical chart residual and height margins. Existing TR3/4 covers the residual side. There is no separate election of maps for orders, no uniform upper bound on the block-dependent C, and no obligation on k above the active observedGrade. The factor for a native position jet of order k in the physical coordinate system is (s μ)(s⁻¹)^k. The finite coordinate change may mix lower derivatives. chartJets_of_material_atlas supplies that fixed order-dependent multiplier.

Stage membership uses stageIndex_eq_iff at every left-closed, right-open block. Both the first operation and a switch use the outgoing exponent of the block performing the operation. The h recurrence is global. Its explicit formula and positivity recover 0 < h j ≤ 1. The third-batch module need not duplicate an exponent lemma. The provided open-window identity between iteratedFDerivWithin of fderivWithin and the next-order position norm requires the point to be in the open window; proof-side checks should include k=0 and k=1.

Proposed production paths: CriticalEmbedding/ThirdBatch09/NativeVelocityJets.lean and CriticalEmbedding/ThirdBatch09/ScheduledChartJets.lean. Import lines are in the signature text files. An anonymous consumer and explicit axiom checks, if frozen, belong in CriticalEmbedding/ThirdBatch09/Checks.lean.

## Registration and stage gate

Issue #1 claim: https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7460574147 . This is the new third-batch window 9; no existing Convergence, Endpoint or NewBatch09 owner is reassigned. The common DAG remains unfrozen. This isolated V1/V2 contract was statically reviewed before any proof body. Phase-one publication contains no Lean production module and no claim of native verification. After exact readback the author may implement this local subgraph. Root is the only remote publisher, always against the actual main parent with expected_sha and force=false.


## SC1: later-block first array of the actual smoothed comparison

Claim: Issue #1 comment 7460941309. Registration follows a fresh complete tree and all 635 earlier comments at main 49a027ffa94a282ffe89fb7d72fb12d05785ea1e. This is a complementary refinement of L02, restricted to ThirdBatch09. It does not replace the Convergence owner's partition/buffer adapters, initial reference, or Q04 finite operation.

One new public theorem is planned in SmoothedComparisonFirstArray.lean: `exists_later_threshold_for_smoothed_comparison_first_array`. Its proof-free complete header and anonymous same-h quota consumer are in INTERFACES.md. The selected statement fixes the attained reference, physical observation charts, compact blocks, physical scales, kernel grade, finite observation grade, actual partition/cutoffs, a buffer valid at every width below b₀, and all atlas and C³ prices before choosing the threshold. It then quantifies over every later h,u,W,D. The conclusion concerns the literal first projection of `smoothedCorrectionPair` and Fbar_ph = F + (s μ) pair.1, in the exact critical-dimensional target.

The internal dependency graph is:

1. `Installation.exists_native_chart_jet_bounds` gives finite nonnegative prices for the fixed attained F on the finite compact observation family. No separate reference-threshold theorem is added.
2. `iteratedFDeriv_nativePosition_succ` and Mathlib's actual differential/position norm identity convert the same Fbar_ph first array. At order j≥2 the smoothing summand has the physical multiplier μ s^(j+1). Constants from physical observation chart changes are charged in the stated physical P/T inputs.
3. `chartSmoothing_displacement_high_gain` with k=j−2 bounds the actual (j+1)-st smoothed position derivative using only the original W's C³ price, retaining b^(−(j−2)). After multiplication by b^(j−1), exactly one b remains. The reference summand also costs at most b times its fixed price because 0<b≤1 and j−1≥1.
4. One finite A≥1 simultaneously dominates the sum of these two prices. Reuse `atlasTaylorWidth_threshold` at radius 2 min(b₀,1/A), then restrict the returned threshold by 1/2. This supplies all width, buffer, and price conditions before any later h,u,W,D.
5. SmoothedComparisonFirstArrayChecks.lean will instantiate the selected theorem and `exists_block_budget_threshold` at the minimum of their two thresholds. The same h satisfies both the actual movement quota and the exact same pair's first-array table. The consumer is anonymous; no wrapper theorem is added.

Only high first-array orders 2≤j≤J are supplied. Empty observing families and J<2 remain admissible. No high derivative of a future W or D enters the elected price. The original initial h₀ ordering, uniform prepared atlas construction, low rank/normal/strength/divided-shape margins, complete legal correction, residual convergence, and same-map endpoint remain explicit upstream work. SC1 is a phase-one contract, not yet an elaborated or proved declaration.

## LG1: one low radius for the same genuine comparison

Claim: Issue #1 comment 7461705018. This local refinement of L01 adds only SmoothedComparisonLowGuard.lean and SmoothedComparisonLowGuardChecks.lean under the present prefix. The complete proof-free public and anonymous consumer headers are in INTERFACES.md. Registration occurred before any LG1 production body or Lean invocation. The earlier V1/V2 and SC1 contracts remain unchanged.

Fix the numerical overlap, native-observer partition and transition costs L,P,T, the attained reference first-jet class (B₀,a₀), its second-position-jet bound B₂ and a positive debit δ₀≤a₀/12. Elect one positive ρ≤1 before every later moment order, physical scale, smoothing width, atlas/partition, physical F,W,D and observer point. The input W has genuine chart C³ size at most ρ on the displayed atlasTaylorWindow. The output refers to the literal same pair and physical Fbar=F+(sμ)pair.1, in E(criticalDim n).

1. Let H=atlasC3Cost L P T and choose ρ=min(1,δ₀/(1+|H|)). This directly fixes the order of choices; it does not inherit a high-grade kernel price.
2. atlasTaylorWindow_spec with 2b≤τ pays the whole radius-2b convolution balls, from the actual τ-plateaus and the original W jets. A support-shift-only buffer is insufficient for this particular low-jet consumer.
3. Apply chartSmoothing_native_C3_le in the actual nativeChart q, with smoothingKernel_L1_le_two. All three positive derivative orders have price Hρ≤δ₀ uniformly in the moment order and future s>0. The atlas cost inputs are in q; a physical-chart price that depends on s cannot be used for this early election.
4. Write w=pair.1∘q.symm. The exact global function identity is fbar=f+μ(w−w(0)). Both functions are smooth on the true open q.target. Their actual derivative differences of orders 1,2,3 are μDʲw. No order-zero bound is claimed because the centering value may lie outside the controlled target/window.
5. Reuse mem_firstJets_of_perturbation and normal_projection_gap to get the same Abar's firstJets(B₀+δ₀,a₀−δ₀), second-position-jet bound B₂+δ₀, and projection gap at most (μδ₀)(3/a₀)≤μ/4. The chosen 1/12 debit is a sufficient reserve for this receiver, not a necessary new manuscript premise.
6. The single anonymous consumer keeps the very same elected ρ, Fbar and point. For any actual reference third-jet price B₃ it obtains the absolute bound B₃+μδ₀, then feeds the actual projection gap to forward_polar_gap and bounds actualPolarOperator(P_new,P_old)−P_old by (μδ₀)(7/a₀). No additional public wrapper is introduced.
7. Only after phase-one publication and full immutable readback: author implementation, strict native compilation, actual full types and axioms, the anonymous consumer, explicit/default Lake, independent fresh outputs and publication/readback.

LG1 is independent of SC1. SC1 at j=2 controls b times the third position derivative, so removing its weight cannot yield the absolute low-order perturbation needed here. LG1 supplies no compact/prepared atlas or its uniform numerical costs, original reference rank reserve, full divided-shape/window producer, forcing table, or joint legal Q04 return. Those real producers retain their original owners. Both leaves must be applied to matching actual data before any higher assembly.

Registration review used main 3228ff877023a81e4a83f22b55725fae5d70a810 and 686 complete issue comments through 7461690997. Relative to the fully checked d0ec root/CE/owned Merkle trees only twelve ThirdBatch01 paths changed; original control/config and all LG1 input subtrees remained identical. The pinned 1558 Lean source blob audit and subsequent changed-path/claim review found no same global-pair producer. This is a scoped refinement of the existing graph, not a new common DAG.
