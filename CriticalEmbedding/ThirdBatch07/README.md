# Third batch, window 7: terminal mixed Gram and residual primitive

The accepted collection contains **ten proved theorems and five definitions** in six producer modules. The first five producers and the new four-mode residual producer passed strict Lean 4.35.0. The expanded explicit All and Checks targets passed lake build (3776 jobs), followed by strict Checks. Fifteen actual type and kernel-axiom queries report only propext, Classical.choice and Quot.sound. Independent consumers accepted all ten complete frozen signatures. See [FOUR_MODE_VALIDATION.md](FOUR_MODE_VALIDATION.md) and [FOUR_MODE_NATIVE_REVIEW.md](FOUR_MODE_NATIVE_REVIEW.md) for the new theorem; [VALIDATION.md](VALIDATION.md) and [C_NATIVE_REVIEW.md](C_NATIVE_REVIEW.md) retain the first packet's actual results. Raw evidence is in [verification](verification).

The first nine-theorem packet, including FIRST_PACKET_MANIFEST.json, is the historical 38-file snapshot at commit 5879de3d8708276d4784e2b01da7ad072e67594d. Its producer files are unchanged. The current All and Checks additionally include R3 and belong to the new FOUR_MODE_PACKET_MANIFEST.json. The default root target was actually checked in the first packet (2608 jobs) and remains a proposition entry point.

**Full H7 and Theorem 1 remain open.** These are chart-level inputs to the existing I02c/H7 construction. The default root imports the target proposition; its successful build is not a proof of the target. The global manifold, metric and dimension hypotheses have not been changed.

## The actual maps and estimate

On the same native chart, the two positions are:

    main(x)  = μ · Σᵢ aᵢ(x) Uᵢ(x)
    donor(x) = μ/(2C) · Σⱼ bⱼ(x) Wⱼ(x)

The mixed field is the Gram of their actual sum minus their two self-Grams. Where both scalar topological supports meet, orthogonality cancels the two leading amplitude velocities. Outside either support, that scalar vanishes on a neighborhood, so its derivative vanishes. The three remaining products differentiate an old column once, once or twice. For nonzero μ, positive C, nonnegative t and finite grade J, the full tensor budget is:

    (2^J)^3 · (Σᵢ Aᵢ Pᵢ) · (Σⱼ Bⱼ Qⱼ) · (2t + t²) / C

The hypotheses provide original scalar J+1 budgets, old-column J budgets and J+1 regularity, and t-small positive derivatives. They do not assume a bound on the final mixed Gram. Support orthogonality holds throughout the open buffer O containing S; a condition only on S would not justify the finite-jet cancellation.

The physical-width theorem pulls the original columns back by the same affine map y ↦ c+s·y. Each row retains its own paid old width r; s/r ≤ 1 and s/r ≤ t produce the two native budgets. Both actual scalar supports are transferred through the affine homeomorphism. This theorem does not construct the old fields.

The vector theorem treats the same local residual Σᵢ mᵢ(x)T(x)(Rᵢ(x)). An orthonormal basis of its fixed local fiber gives an exact scalar-column packet. Coordinate and column readings preserve budgets; the mask product costs 2^(J+1), and all d fiber coordinates are explicitly counted. No global frame is assumed. Zero dimensions, empty finite sets and grade zero are retained.

## Accepted declarations

All names have prefix CriticalEmbedding.ThirdBatch07.

| Module | Theorems | Content |
|---|---|---|
| [TerminalMixedGram](TerminalMixedGram.lean) | row_derivative; row_ordered_cross; packet_gram_cross | True derivatives, supported cancellation and both slot orders of the finite packets. |
| [MixedGramJets](MixedGramJets.lean) | mixedRowRemainder_jets; packet_gram_cross_divided_jets | The three surviving products and the complete normalized scalar cross term. |
| [MixedGramTensor](MixedGramTensor.lean) | packet_gram_cross_divided_tensor_jets | Full continuous bilinear tensor and iterated-derivative norm. |
| [PhysicalMixedGram](PhysicalMixedGram.lean) | packet_gram_cross_divided_jets_of_physical_frames | Genuine old physical widths and inverse-pulled supports. |
| [TransportedResidualGram](TransportedResidualGram.lean) | masked_transport_packet_eq; masked_transport_cross_divided_tensor_jets | Exact local vector expansion and its tensor estimate. |
| [FourModeResidualJets](FourModeResidualJets.lean) | exists_fourModePrimitive_native_jetBudget | Uniform native jets of the literal four-vector second primitive, from original physical coefficient budgets. |

The five definitions are rowPosition, leadingVelocity, slowVelocity, mixedRowRemainder and packetPosition in TerminalMixedGram. [All](All.lean) imports the producers. [Checks](Checks.lean) queries all fifteen public names. [IndependentChecks](IndependentChecks.lean), [TransportIndependentChecks](TransportIndependentChecks.lean) and [FourModeIndependentChecks](FourModeIndependentChecks.lean) consume the seven, two and one full frozen theorem statements.

## Source, ownership and continuation

The fixed paper is global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d, papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex, blob c823daa54a9eac94ac2c2fc5926082c84ab415ab, especially 2067–2070, 2124–2141 and 2188–2207. Issue #1 comments 7460549958, 7460940486 and 7461159344 record the claims. This window writes only CriticalEmbedding/ThirdBatch07; original Installation, NewBatch07 and all other windows retain their work. Root controls, public DAG, package pins, Lake configuration and the public root are unchanged.

The original exact interfaces were published in 6df9f21a; tensor, physical and transported-vector continuations in 65a491cb. See [BLUEPRINT](BLUEPRINT.md), [CONTINUATION_BLUEPRINT](CONTINUATION_BLUEPRINT.md) and [TRANSPORT_BLUEPRINT](TRANSPORT_BLUEPRINT.md).

[FOUR_MODE_BLUEPRINT](FOUR_MODE_BLUEPRINT.md), published in 29a7fcdf, is now realized by the accepted R3 producer. It uses the existing PeriodicNativeJets and FourierMeanDebit estimates for the same actual four-vector primitive. The physical field is smooth to all orders as explicitly stated in that frozen head; no later finite-grade improvement is silently counted here.

Further refinements have published complete interfaces in [QUADRATIC_BLUEPRINT](QUADRATIC_BLUEPRINT.md), [FOUR_MODE_SLOW_BLUEPRINT](FOUR_MODE_SLOW_BLUEPRINT.md), [STRONG_DONOR_BLUEPRINT](STRONG_DONOR_BLUEPRINT.md), [MASKED_FOUR_MODE_BLUEPRINT](MASKED_FOUR_MODE_BLUEPRINT.md) and [QUADRATIC_TENSOR_BLUEPRINT](QUADRATIC_TENSOR_BLUEPRINT.md). They are outside this ten-theorem acceptance count and code release. The exact order of the donor C^-2 constant is recorded in [H7_DONOR_PRICE_NOTE](H7_DONOR_PRICE_NOTE.md).

Elected fields, physical budgets, true normal transport, overlap compatibility, main self-Gram comparison, background linear terms, normalized terminal shape and complete H7 remain geometric obligations. Global installation, correction, convergence and the exact Theorem 1 remain open. The same three direct agents continue; local acceptance and publication are not stopping conditions.

## R13/R14 phase-one refinement: the actual receiving pulse

The complete public interfaces in [PULSE_RECEIVER_BUDGET_BLUEPRINT.md](PULSE_RECEIVER_BUDGET_BLUEPRINT.md) refine the same I02c/H7 contribution. Issue 1 comment 7467567018 reserves two producers, PulseReceiverValue and PulseReceiverLength, and their two independent readers. The value theorem consumes the existing uniform pulse reserve. The three length statements identify the actual acceleration norm square, construct its globally smooth periodic scalar model, and bound its physical older-width jets from the actual weights and phase. The fibre and source spaces remain arbitrary real normed spaces with the displayed inner-product assumptions; no derivative of an individual marked normal is required for the scalar identity.

The complete four frozen mathematical heads, reuse inventory, finite dependency graph and independent statement audit are in [verification/pulse-receiver-phase1-01](verification/pulse-receiver-phase1-01). The four names are proposed public statements without proof bodies or native acceptance at this phase. They do not change the accepted ten-theorem/five-definition collection, All or Checks. Actual geometric identifications, common history prices for the raw weights and potential, the other scalar factors, donor columns and the final H7 statement remain with their original owners.

The same packet preserves Q1 recovery attempts 02 and 03 as actual nonblocking-lock exits 75 with zero Lean commands. Four original queued outcomes remain unknown. The published runtime restoration at d04c7425 is a separate verified input context, not a proof. R13/R14 still need their additional isolated dependency outputs before compilation. The original team continues after this interface milestone.

## Pulse proof and runtime recovery after host disconnection

The [cloud recovery checkpoint](verification/pulse-receiver-cloud-recovery-01/README.md) preserves 119 exact original text files (1,264,650 bytes) from the uncompleted proof/runtime publication, plus the actual second-attempt controller, final raw log and independent reviews. The 17 original gzip payloads (11,278,595 bytes) remain unavailable in cloud and are explicitly indexed. Historical planned READMEs and manifests are embedded as original data; they do not assert that the 136-file plan was published.

The second collected native attempt reached environment and cache checks with exit 0, then a singleton dependency build whose Lake leader returned -9. The compiler's final status was not observed; the other 39 commands and all R13/R14 native gates were not reached. The recovered review retains the controller's process-reaping limitation and the independently unchanged post-sandbox output inventory. Four older queued outcomes remain UNKNOWN.

The same checkpoint binds Q2's 23 fixed project sources, its previously successful producer, unchanged independent reader and exact public type/axiom query. The reader/query remain unexecuted. It also retains source-only square-price reuse and reviewed, unexecuted compiler-selection and descendant-reaping proposals. No acceptance count or canonical Lean import changes here: ten public theorems and five definitions remain accepted; R13/R14, the remaining private continuations, H7 and the exact Theorem 1 remain open. The original three direct agents continue.

## Fixed readers and the masked R14 application

[This checkpoint](verification/fixed-source-reader-handoff-01/README.md) preserves complete fixed-source comparisons for Q1–Q3/R4–R9, nine unrun single-producer queries and the Q2/R4/R6 source-input index. Q1 selects the 10,440-byte repaired source. Historical producer records and the pending independent gates remain separate; the shared 21-project-source closure does not assert current artifact availability.

The source reviews retain R9's constant/type order, the full signed occurrence table for R11–R12 and the actual cosine/sine cancellation equations still needed for H7. The original geometric and same-history obligations remain with their owners.

The same checkpoint freezes the complete anonymous masked R14 interface and five existing-API steps, registered in Issue #1 comment 7470645512. The actual scalar row is identified on its whole open domain; the mark hypotheses are required only at nonzero mask values. The frozen file has no proof body. Its original R14 dependency, the new consumer, all outstanding reader/query gates and the exact global theorem still require actual native evidence. No canonical source or acceptance changes here.

## Masked pulse length consumer candidate

[The uncompiled consumer and retained witness](verification/masked-pulse-length-candidate-01/README.md) implement the previously published masked R14 application. The exact 1,384-byte interface is preserved, followed by a 2,360-byte proof. Its separately retained private witness reverses byte for byte to the original consumer and keeps axiom attribution explicit.

The proof uses the same weights and physical angle, the fixed scalar length model, and equality of the actual masked row on the whole open domain. Source review checks the existing APIs and all boundary cases in the head. No new Lean command, kernel output, public name or acceptance is recorded. Original R14, this consumer and its witness still need native verification; H7 and Theorem 1 remain open.

## Actual pulse reuse and the explicit H4 occurrence price

The existing [pulse blueprint](PULSE_RECEIVER_BUDGET_BLUEPRINT.md) now records the finite local-unit/partition route, actual old-normal isometries, the distinction between pointwise length and angle-independent primitive transport, and preservation of the real angle at different widths. The [donor price note](H7_DONOR_PRICE_NOTE.md) gives the explicit 30-occurrence pulse H4 price, with both copy suprema retained, and the fixed support envelope for one partition across later coefficients. These are pure appended clarifications of existing nodes. All frozen heads, candidates and canonical Lean remain unchanged; no native or acceptance count increases, and the actual complete donor routing and H7 remain open.

## Common-copy H4 anonymous application

[The phase-one head and dependency plan](verification/common-copy-quintuple-phase1-01/README.md) use one partition across the actual five rows of each protected group and retain the distinct private covectors of its copies. They directly reuse the original incidence algebra and partition exports. This source-only refinement of R11/H7 has no body or new public name; the actual layout and complete geometric installation remain with their original owners. Native verification and the exact global theorem remain pending.

## Common-copy quintuple candidate and witness

[The uncompiled anonymous candidate](verification/common-copy-quintuple-candidate-01/README.md) retains the exact published common-copy head and adds the proof using the original one-copy payment and supported partition identities. Its reversible private witness records the intended full-type and axiom queries without claiming any output. Both source reviews keep inactive copies, private Dbar, arbitrary slots and epsilon=0. Actual compilation, fresh consumption and artifact checks remain pending; no canonical source, public declaration or acceptance count changes here.


## Runtime recovery evidence: preserved data and source checks

The new [runtime recovery packet](verification/runtime-data-recovery-01/README.md) preserves the two fixed evidence archives (118 and 76 payloads), with original manifests, root checks and independent reviews. It records the actual 2,859-source R13 closure and corrected 1,656-module platform closure, and keeps the Cli/ProofWidgets configuration and C07 wrapper-drain limits explicit. This publication does not run Lean/Lake, claim new axioms output or theorem acceptance, or create another runtime domain; TB01 remains the shared recovery owner. The mathematical candidate and exact Theorem 1 retain their prior unaccepted/open status.


## DH1: actual strong-donor Hessian under the reference read

[The phase-one packet](verification/strong-donor-hessian-phase1-01/README.md), registered as C07.H7Cross.DH1 in Issue 1 comment 7474199259, freezes a 1253-byte anonymous head and its checked dependency graph. It estimates the actual donor position's complete Hessian after the same old reference reader, with the supported leading C^-2 price and all three slow terms. The same signed scalar and old column require J+2 inputs; a new polar reader still needs its separate difference estimate. This is an unimplemented, uncompiled local consumer. The packet also preserves 78 original mathematical source/review files and later corrections. No accepted count or canonical source changes.

## C07.H7Cross.DH1 — implementation candidate and native handoff

The supported strong-donor Hessian source is now archived in `verification/strong-donor-hessian-candidate-01/`, following the unchanged phase-one 1253-byte header and both actual POSTs. Its 8914-byte anonymous proof, reversible 9256-byte same-body query and 1661-byte independent full-signature consumer remain IMPLEMENTED_UNCOMPILED. The application record fixes the same pre-C coefficient domain and ordinary paying row, and separates the actual new-reader difference and whole-buffer frame budgets. A 502810-byte independently rebound input archive preserves the complete source-closure evidence and previous publication tickets. The existing external Issue 2 service can receive these exact three staged modules; actual results and strict flags still require fresh evidence. No canonical Lean, public name or acceptance is added. Theorem 1 remains OPEN.

## DH1: first real native diagnostic and exact-head repair

The actual Issue 2 run for request 7475485953 failed in the proof's extra nested-operator topology; the downstream query and independent consumer were not reached. [The first repair](verification/strong-donor-hessian-repair-01/README.md) retains the complete original receipt/log and changes only two proof-body fragments, preserving the 1253-byte head. Its 8772-byte producer and 9114-byte witness await a fresh run, with the original independent consumer unchanged. Strict/type/axiom/provider gates and acceptance counts remain pending/unchanged; the same I02/H7 assembly continues.

## R11: actual ordinary build and deprecation repair

The two existing R11 sources now have a real ordinary Lake exit 0 and three named standard-axiom outputs. [The native record and exact API repair](verification/r11-native-result-and-repair-01/README.md) retain the complete original receipt/log and change only two deprecated dependent-if lemma names in each source. The revised pair still needs its actual run; strict commands and artifact-provider evidence were not present in the original result. The frozen estimates, same-coefficient H7 application, canonical files and acceptance counts remain unchanged.
