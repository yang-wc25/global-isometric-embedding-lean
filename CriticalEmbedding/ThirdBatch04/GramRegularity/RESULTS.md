# Gram regularity: affine levels and isotropic frames

This packet implements the affine matrix step at manuscript lines 1038–1049 and one explicit consumer of the existing parameter-avoidance machinery in C02.3. It also supplies the independent isotropic-frame step at lines 946–955 in C01.4. There are ten proved public theorems. H3–H9 have published phase-one plans and locally prepared candidates. H4/H5 have actually passed their author source gate; their independent gate and all new aggregate acceptance remain pending. It does not prove the numerical-specialization producer C02.4 or Theorem 1.

## Registration and fixed inputs

The initial seven statement headers and their dependency plan were published in `24609a3d7ce70f92c946130ae7989a41a3e6feb6`, after [Issue 1 registration 7460530060](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7460530060). The affine-incidence statement G9 was separately registered in [comment 7460670282](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7460670282), then published as text and dependency plan in `49a027ffa94a282ffe89fb7d72fb12d05785ea1e`. Each plan was read back in full before implementation.

The paper is fixed at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The complete source was locally checked against that Git blob. The existing project configuration is unchanged: Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. Formal Lake receipts record all ten manifest pins and their observed Git heads.

Only `CriticalEmbedding/ThirdBatch04/GramRegularity/` is owned by this window. The public root, shared graph, package configuration and every other owner's path are unchanged.

## What the statements establish

All public names are in `CriticalEmbedding.ThirdBatch04.GramRegularity`. The complete headers are in [declarations.txt](declarations.txt), [incidence-declaration.txt](incidence-declaration.txt), and [homogeneous-declarations.txt](homogeneous-declarations.txt).

| Node | Declaration | Actual output |
|---|---|---|
| G1 | `gramRightInverse` | The same affine equation `Y D Yᵀ = G`, with invertible `G`, gives the explicit right inverse `Yᵀ G⁻¹` of `Y D`. |
| G2 | `gramTangentLift` | For symmetric `D`, each symmetric `H` is attained by the same explicit variation `Z = H (Yᵀ G⁻¹)ᵀ / 2`. This directly consumes the original `Phase1Check.gramDifferential`. |
| G3 | `gramRankObstruction` | The affine equation with invertible `G` forces the row count `a` to satisfy `a ≤ rank D`. |
| G4 | `symmetricMatrix_finrank` | Mathlib's identity-form self-adjoint matrix submodule has dimension `a*(a+1)/2` over every field. |
| G5 | `gramFDeriv_apply` | The actual real Fréchet derivative of `W ↦ W D Wᵀ` at `Y`, on `Z`, is `Z D Yᵀ + Y D Zᵀ`. The formula requires no symmetry of `D`. |
| G6 | `gramFDeriv_range` | At the same nondegenerate affine level and with symmetric `D`, that actual derivative has range exactly the symmetric submodule. |
| G7 | `gramFDeriv_finrank` | The range of that actual derivative has real dimension `a*(a+1)/2`. |
| G9 | `gramAffineBadProjectionNull` | On the stated real parameter chart, the actual affine Gram bad set has null parameter projection if each matrix variation has an ancillary-preserving parameter lift and the marked dimension is less than `a*(a+1)/2`. |
| H1 | `gramFDeriv_range_of_fullRowRank` | Over any `RCLike K`, symmetric `D` and full row rank of `Y*D` imply that the actual `K`-Fréchet Gram derivative has range exactly the ordinary symmetric submodule, including at Gram value zero. |
| H2 | `isotropicFrame_rank_and_normalRank` | On the same independent isotropic `c`-frame for a nondegenerate symmetric form in dimension `r`, `2*c ≤ r` and the derivative range has `K`-dimension `c*(c+1)/2`. |

G8 is the registered import/verification node, not a theorem. `All.lean` now imports the affine/incidence chain and `HomogeneousFrame.lean`. `Checks.lean` prints all ten complete types and their axioms.

The algebraic right-inverse and tangent-lift statements use a characteristic-zero field. G4 works in characteristic two as well. The affine differential and incidence declarations use real scalars. H1/H2 use the same `RCLike K` for the matrices, derivative and dimension; their complex instance uses ordinary transpose as well. Transpose always means ordinary transpose. In particular the derivative's target is the symmetric submodule, whose dimension is `a*(a+1)/2`; it is not all `a*a` matrix coordinates. Empty matrix sizes are included, and `D` may be singular.

## How the incidence consumer uses the existing graph

For the actual smooth maps `anc = (D,G)` and `Y` on an open set of `P × X`, the equation is the polynomial matrix map

`E((D,G),Y) = Y D Yᵀ - G`.

Its derivative restricted to the `Y` variable is the fixed-`D` Gram derivative. G7 and rank–nullity give the codimension of its vertical kernel. The proof then applies the original `CriticalEmbedding.Coefficients.Continuation.ancillaryIncidenceProjectionNull` to this actual equation and actual bad set.

The lift input requires one and the same parameter direction to make `d(anc)` zero and to produce the requested value of `dY`. Both `D` and `G` may otherwise vary with parameters; the open set can couple the parameters and marks. The conclusion uses outer volume and does not assume the projected set is measurable. Every marked coordinate must be paid for by `finrank ℝ X`.

This conditional application supplies no numerical election. Surjectivity in joint numerical/raw coordinates does not itself establish surjectivity at a fixed numerical tuple. The original producer must still supply the allowed named-template family, its common numerical open set, and the specialized raw-fiber estimates at lines 1051–1085. A geometric consumer must prove the displayed lifts for its own family. Homogeneous levels `G=0` with positive row count are outside G1–G7's nondegenerate-level hypothesis. H1/H2 handle the independent-frame calculation there using actual row rank instead.

## Verification and remaining work

The seven-declaration author run, independent source rebuild and actual explicit/default Lake runs have complete receipts under [verification/](verification/). The independently compiled consumer also checks the empty target dimension over an arbitrary field, the impossibility when `v<a`, and the actual derivative rank when `a=0`; see [Audit.md](Audit.md). All seven original declarations report exactly `propext`, `Classical.choice`, and `Quot.sound`.

G9's author `lake build CriticalEmbedding.ThirdBatch04.GramRegularity.Incidence` exited zero. The updated eight-declaration `All`/`Checks` Lake build then exited zero with 2722 jobs; the default `lake build` exited zero with 2608 jobs. A fresh `lake env lean -j1 -DwarningAsError=true CriticalEmbedding/ThirdBatch04/GramRegularity/Checks.lean` exited zero and printed all eight complete signatures and exactly the standard three axioms for every declaration. See `verification/lake-coefficients-02`, `lake-default-02`, and `author-checks-02` JSON/log pairs. All 22 recorded source/configuration inputs remained unchanged. The independent G9 rebuild also passed: 14 native source commands, an initially empty object prefix, the canonical project object path excluded, all source copies unchanged, eight aggregate type/axiom queries and one separate frozen-type consumer. Each queried theorem has exactly the standard three axioms. See [G9Audit.md](G9Audit.md) and [the full independent receipt](verification/independent-g9-native.json).

Historical failed elaboration logs are retained as failed attempts. An axiom name printed while an attempted proof was in error is not a successful axiom check. Accepted sources contain no `sorry`, `admit`, or custom `axiom`; the meaningful axiom gates are the zero-exit strict query processes on the accepted source hashes.

A successful default `lake build` here compiles the existing `CriticalEmbedding` root and `PrescribedMetricTarget` proposition. That root still does not import a proved Theorem 1. The existence of the final embedding, its exact target dimension, and all geometric, election, transport, correction and convergence producers remain governed by the original shared dependency graph.

## Isotropic-frame validation and registered successors

The separate [homogeneous-frame plan](HomogeneousPlan.md) and [two full headers](homogeneous-declarations.txt) were registered in Issue comment `7460936603`, published in `dbfdf3531fce194793aaf7dc8081da27004fa187`, and read back before implementation. Their accepted source is blob `4d008e159d8d62c6d36d33a61efbe97fb890c7a1`. The author strict source check exited zero on its first attempt. A separate initially empty project object directory rebuilt the original Gram identity, Algebra, Dimension, HomogeneousFrame and an independent consumer; all five strict commands exited zero. The consumer checks the genuine complex isotropic frame `(1,i)` for `D=I`, complex normal rank one, and an empty frame of normal rank zero over arbitrary `RCLike K`. See [HomogeneousAudit.md](HomogeneousAudit.md).

The integrated ten-declaration entry point has also passed actual explicit Lake (2723 jobs), default Lake (2608 jobs), and a strict fresh `Checks.lean` process. Its complete ten signatures and individual axiom lists appear in `verification/author-checks-10-01.json`; each list is exactly `propext`, `Classical.choice`, and `Quot.sound`. The independent verifier added H1/H2 and rebuilt the new All/Checks on its own verified G9 prefix, with the canonical project object directory excluded; all three further commands passed. See `verification/independent-ten-native.json`.

The next leaf is [SchurGramPlan.md](SchurGramPlan.md), registered in Issue comment `7461192653`, with one complete proposed header in [schur-gram-declaration.txt](schur-gram-declaration.txt). It will use the original rectangular Schur normal and H1 to specify the two normal components simultaneously. Its phase-one plan is published. A source candidate has been written after readback, but no H3 native acceptance is claimed. A subsequent application must still identify the actual whole-sample Gram zero set in that chart, pass to the same quotient form, and account for marks, witnesses, and numerical specialization.

## Publication history

The eight-theorem affine packet is published at `4de6e08e7730b58b10643f4c2e6af3dbc7e8c3ca`. All 53 packet files were fully read back with matching contents and Git blobs; other owners' files were preserved. The explicit/default Lake and strict eight-theorem checks were then executed again and all exited zero. `AffinePacket.json` is a historical snapshot of that immutable commit, including its earlier eight-theorem All/Checks, rather than a hash list for later versions of those entry files. The publication/readback and subsequent native receipts are now kept under `verification/affine-publication-01.json` and the three `*-post-01` JSON/log pairs.


The ten-theorem packet is published at `1cd68b060868be35f0c8db1619c878e752d39cab`, with sole parent `7793831c64ea1a9e96f47eb5c00ccff357395841`. The compare-and-swap used that exact parent and `force=false`. All 27 changed files were read back in full with matching contents and Git blobs; all other leaf modes, types and blobs were preserved. Three actual postpublication commands ran on 2026-12-06 at 17:24:17–17:24:27 UTC: explicit Lake (2723 jobs), default Lake (2608 jobs), and the strict ten-signature/ten-axiom query. Every command exited zero, all recorded inputs stayed unchanged, and each theorem's axiom list is exactly `propext`, `Classical.choice`, and `Quot.sound`. See [the publication receipt](verification/ten-publication-01.json) and the three `*-10-post-01` JSON/log pairs. `TenPacket.json` remains the historical snapshot for that immutable publication; later documentation updates do not rewrite its old graph or entry hashes.

## Pending homogeneous rank/Gram chain

The existing [subgraph](subgraph.json) now records the finer dependency chain. These are published interfaces followed by local proof candidates, not further accepted aggregate proofs:

| Nodes | Published phase-one commit | Candidate output and remaining gate |
|---|---|---|
| H3 | `1cd68b060868be35f0c8db1619c878e752d39cab` | The actual joint Schur/Gram derivative range and normal rank on the original pivot chart; the first strict run exited 1 on an unused final `simp` argument. The minimally corrected second attempt was queued at the 18:17 UTC checkpoint. |
| H4/H5 | `4b104ddf41c74d879a4e4ae2419ff7d039dcfd2f` | Full Gram zero is equivalent to pivot-row Gram zero under the actual rank condition; the original rank/Gram bad set is exactly the joint zero set. First author strict run passed at 18:24 UTC, with both complete types and standard-three axiom lists. Independent fresh-prefix source/consumer validation is pending. |
| H6 | `c281e23db6acb0985268a3250a8a39ba2f5d9d44` | Actual real homogeneous rank/Gram bad-set projection is null under the same ancillary-preserving parameter lifts and the full marked-dimension fee. Author and independent native gates wait for H3/H5. |
| H7 | `621e2f0496b338654b7cadf9d2e280243748096a` | For the original symmetric form and sample, the smooth pivot quotient family preserves the full Gram expression and supplies the concrete differential lift `(0,Z*L) ↦ (0,Z)`. Native validation is a separate successor. |
| H8 | `e404823831d22b2512d158d4d6337c9d815faa31` | The whole nondegenerate homogeneous Gram bad set is covered by actual sample-rank and row/column-pivot charts. Its common raw tangent and every marked-dimension fee remain explicit. Local source and consumers await native validation. |
| H9 | `1c7467f0ef4fadc22045f17074487b1e94a4cc0b` | H7 and H8 give null projection for the original `P D Pᵀ=0` rank-r bad set on a smooth family with symmetric D and rank D≤r throughout its open domain. The producer must establish that domain and pay all marked coordinates. Local source and consumers await native validation. |

The H4/H5, H6 and H7 publication receipts are stored under `verification/`. Their plans and complete statement headers were fully read back before their proof bodies were written. H7 directly reuses ThirdBatch01's `registerRestrictionAtPivot` and the original rectangular Schur smoothness; it does not duplicate the register reconstruction or claim a smoothly varying left inverse. Its inverse-smoothness bridge uses an explicitly typed matrix identity, preserving the original elementwise/Pi norm. Reindexing quotient columns in a future consumer must also conjugate the quotient form.

The intended next aggregate has fourteen public declarations, adding H3–H6 only after their author and independent strict source checks. H7, H8 and H9 do not delay that aggregate. The currently published `All.lean` and `Checks.lean` still have the accepted ten declarations. No new canonical Lean source is included in this documentation checkpoint. The archived H4/H5 author source is explicitly a pending-validation snapshot, accompanied by its original actual log.

The narrow Schur dependency-cache preparation and the existing `RectangularSchurNormal` Lake build actually exited zero; their receipts are `cache-schur-01` and `lake-rectangular-schur-01`. Those successes verify preparation and the existing ancestor, respectively, not H3. An accidentally duplicated H3 request was cancelled while still waiting, with `native_started=false`; its original log and cancellation record are retained. The original H3 request subsequently ran at 18:16:09–18:16:26 UTC and exited 1: `warningAsError` rejected the single unused `Module.finrank_pi` argument in the final `simp`. Its exact failed source and log are preserved as `failed-schur-gram-01-source.txt` and `failed-schur-gram-01.log`. Only that argument was removed for the next attempt; the complete public header is unchanged. The corrected H3 request and the separate H4/H5 independent request remain on the unchanged shared lock. The H4/H5 author request completed successfully at 18:24:23 UTC. Queue waiting is not a successful or failed Lean check.

ThirdBatch01 reported that its module-system R5 consumer cannot import the legacy G4 source through its module entry point (Issue comment `7462123496`). The same G4 statement is still available through its explicit legacy consumer. A minimal export migration will be assessed after the currently frozen native gates; this checkpoint changes no Lean source, proof statement, accepted object or package configuration.
