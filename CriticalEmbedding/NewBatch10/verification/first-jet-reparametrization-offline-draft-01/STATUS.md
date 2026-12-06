# T24 source reparametrization — complete uncompiled candidate

**One complete proof-text candidate; zero native commands; zero canonical Lean source; zero newly accepted declarations.** Theorem 1 remains open.

This directory preserves the exact source reviewed by the original theorem, reuse and independent roles. Its extension is `.lean.txt`, so it is not a Lake source module. The first line says `UNCOMPILED OFFLINE DRAFT`. The `#print axioms` command is present as text and has never been executed for this candidate. Static review, source identity and Git publication are not Lean acceptance.

## Exact contract and source

| Item | Value |
|---|---|
| Candidate | `FirstJetReparametrization.lean.txt` |
| UTF-8 bytes / lines / terminal LF | 2271 / 55 / exactly one |
| Git blob | `0a4cb7bcde745ae0606707d7f26818b589f990f2` |
| SHA-256 | `80f2fef0f554738fa0b12fd8b61b6d7a8bf569d30d1e52c2cacd764ba69c946a` |
| Intended canonical path | `CriticalEmbedding/NewBatch10/FirstJetReparametrization.lean`, absent |
| Sole proposed declaration | `CriticalEmbedding.NewBatch10.span_firstJets_comp_eq_top_iff` |
| Sole public import | `Mathlib.Analysis.Calculus.FDeriv.Add` |
| Exact frozen header | 533 bytes; Git `16cf4aab1d18c51db3382abb636b090d1eb16bab`; SHA-256 `9582d96d70df62e3369b4bcfae099c0395ff4e892e41bbdf796b302c1dbc055e` |

There are six caller normed-space classes, arbitrary index type including the empty type, and potentially distinct source types X and Y. Zero spaces are allowed. The statement does not add completeness, finite dimension, nontriviality, a nonempty index, or a local inverse for the source function. The explicit existing proposition `(fderiv ℝ φ x).IsInvertible` supplies a continuous linear equivalence for the actual derivative; it is not an unchecked class.

The right-hand side is evaluated at the original marked point `φ x`. Both sides keep the same value `g i (φ x)` and the same index `i`. Every outer column is assumed differentiable there. The source function may be nonlinear.

## Phase-one gate was completed before this body

Claim 7452806585 was actually posted on 2026-12-06 at 06:11:31 UTC. Root and the independent reviewer matched the direct 6981-byte comment to the complete 566-comment ledger. The author and reuse reviewer each confirmed the same full comment by direct GET.

The final plan, inventory, registration and two actual T23 archive-post receipts were published as `f19a61260201345cc11fd2fd2a2abdd66ba22964`, sole parent `d769577b2b53cfdacf1d600d1223a4de02b23c35`, with nonforce expected-parent CAS at 06:24:45 UTC. The five phase-one documents total 137563 bytes. Root at 06:25:15 and independent review at 06:25:35 separately read the actual published commit, complete tree and five full payloads.

Only at 06:26:10 did root authorize the original `theorem_proof` role to write this candidate. Root received and hashed the complete body at 06:29:33. Phase-one publication notice 7452984725 was actually read back at 06:27:17. The two real phase-one postpublication receipts are carried beside this archive as 2630-byte root and 983-byte independent files; neither is a preCAS ticket relabeled as a postpublication ticket.

Final phase-one identities remain unchanged: plan17792B/Git17d46552b3d0fb9622ef9f43334c4173faf914f8; inventory69803B/Gitd92c3970bd11e6d2b8242b04a12ebeccfb865337; registration46184B/Gite26f21d099527e19cc4fc2d75c21457276cdfec7. The registration preserves the old unpublished plan's omitted prose premise `L.IsInvertible`, its exact repair, and historical preclaim states. No candidate source was revised or rejected in this stage.

## Actual proof mechanism under static review

1. `differentiableAt_of_isInvertible_fderiv hφ` derives differentiability of the inner function at the marked point, before the existential witness is unpacked.
2. Extract `e : X ≃L[ℝ] Y` whose forward continuous linear map equals the actual `fderiv ℝ φ x`. The local `he_apply` evaluates only that equality on a direction.
3. The existing `e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ F)` sends `D : Y →L[ℝ] F` to `D ∘ e : X →L[ℝ] F`. Pair its underlying linear equivalence with the identity on values using ordinary `LinearEquiv.prodCongr`.
4. For each actual index, `Prod.ext` and `ContinuousLinearMap.ext` reduce the jet equality to the true chain rule `fderiv_comp x (hg i) hdiff`. The nonlinear function φ itself is never replaced by e.
5. Both range/image inclusions preserve the original i. Existing `Submodule.span_image_linearEquiv` and `Submodule.map_eq_top_iff` then express the desired equivalence.

No new jet structure, named private declaration, anonymous example, Checks module or external equivalence API is introduced. T19 through T23 are not imported. The role tickets and source identities are in REVIEW.json; the complete candidate is the adjacent text file.

## Reuse and source evidence

The phase-one inventory identifies 40 selected full inputs totaling1007833 bytes: 21 Mathlib public-import witnesses496544B, three additional Mathlib sources84616B, fourteen project inputs132874B, the Foundations reuse inventory31323B and the fixed paper262476B. Root distinguished nine fresh inputs163036B from thirty-one prior full inputs844797B. Independent review actually refetched all40. These are selected inputs, not the whole transitive import closure or a count of fetch calls.

Twenty verified public edges connect the21 witnesses from the single Add import. The actual Comp source binds x explicitly, Const supplies the differentiability implication, the CLM-space source gives arrowCongr's pointwise formula, LinearAlgebra/Prod gives ordinary prodCongr, and Submodule/Map gives implicit e and p for the last theorem. At the archive checkpoint, all14 project inputs plus the Foundations inventory retained their exact Git identities.

The published final plan and its mathematical review record boundary counterexamples for dropping invertibility, dropping outer differentiability, changing the source map between columns, using the wrong marked point, or replacing continuous invertibility by a merely algebraic bounded bijection. These are mathematical checks, not compiled counterexample modules and not counterexamples to Theorem1.

When φ itself is a continuous linear equivalence, the existing stronger `ContinuousLinearEquiv.comp_right_fderiv` already handles arbitrary outer functions and should be used directly. The existing fixed FiniteJetAtlas scalar parameter theorem also remains the direct scalar interface under its own source and Boundaryless conditions.

## Review results and unresolved native work

The author ticket is1107B, the reuse ticket1005B and the independent ticket1757B. All three approve the exact unchanged2271B candidate for an uncompiled archive. Root independently read the immutable candidate blob and checked the full text, exact header, import route, actual chain rule, equality directions and same-index witnesses. No specific static defect or extra premise was found.

The first elaboration-sensitive point is the second component of hjet: reduction of ordinary prodCongr, arrowCongr, refl, double symm and composition under CLM.ext. The final submodule coercions and public import visibility also remain native checks. Source lemmas with rfl bodies support these reductions, but no kernel result is inferred from inspection.

Root's latest manual recovery check, 2026-12-06 06:41:41 UTC, was `pwd` in the original environment. It failed with HTTP502 before a process was created. There is no Lean process, exit code, log, full printed type or axiom output for T24. Private transport diagnostics are not published.

On recovery, root must first inspect the original T18 postpublication R3 receipt/log/process/artifacts, whose completion remains UNKNOWN. Then synchronize current main and execute the pending work under `/workspace/shared/critical-lean-build.lock`, with `-j 1 -DwarningAsError=true`. Preserve failed inputs/logs. T24 needs strict producer compilation, a fresh single-import observer with full type and actual `#print axioms`, current explicit joint targets and default `lake build`. The44-target list is a frozen prospective snapshot and must be refreshed if sources change. It does not certify a new joint import or a fresh query over all98 accepted names.

## Ownership and continuation

Original Reference claim7415607827 still owns actual source charts and bundle-coordinate germs, real global normal sections, one fixed finite parameter space, relative collars, uniform coefficient buffers and common Sard parameters. This model lemma produces none of those premises. Ordinary total fderiv does not supply unchecked boundary/within-derivative conditions. Neither a global frame, orientability, connectedness nor parallelizability is assumed.

A separate read-only reuse check found existing projector idempotence/range and derivative-cancellation APIs, plus the already established supported-section producer. No projector wrapper is newly claimed. The exact geometric handoff is being checked separately; those extra sources are not counted as T24 dependencies.

At the updated preparation checkpoint 2026-12-06 06:41:40 UTC, current main is e89483d3f9ed66cbd529be82be0c7b6b3adda5b0, complete tree 21e25bd50281cba27a7d5bfa0366b8cfdd70db8e with10939 blobs, and the entire567-comment ledger has SHA-256 6256abb434fe75c994e5ddf1d42b1cb2cc16696f5d3565215d65a229acf65f28. The earlier comment bodies, five controls, two target guards and canonical-path absence were checked. This proposed archive adds five B10 files only.

Main advanced from f19 to e894 before the archive update was attempted. The foreign commit adds nine B01 Q03.05 Poisson-mean handoff documents77793B and preserves every old file. Root read all nine complete payloads, kept their actual scope and the B01-specific metadata correction, and rebuilt this proposal on the new parent. Those nine files are not T24 dependency inputs. The prior52002d337467f44f6ce92fb1e3442864d2f6d2f0 proposal was never on main: the guard stopped before calling update_ref.

Independent review also corrected one STATUS attribution sentence before publication: root and independent audit compared the direct claim with the complete ledger; author and reuse roles each directly read the complete claim. The earlier57f530102dafe7284f05210fe5629f3823a2880a proposal was never on main. The2271B Lean candidate, three original candidate tickets and two actual phase-one postpublication receipts remain unchanged.

Current counts: T24 one complete uncompiled candidate, canonical0, native0, newly accepted0. B10 published accepted98, last actual joint-native coverage96, legacy PublishedAll91 are distinct measures. T19–T23 native gates remain pending. Theorem1 is OPEN and there is no independently verified fatal counterexample. The original three direct roles continue; no new team, descendant, branch, force update, timer or automated wake-up is introduced.
