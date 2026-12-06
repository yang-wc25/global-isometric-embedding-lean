# T21 candidate 01 — UNCOMPILED OFFLINE DRAFT

[FirstJetSpacetimeChecks.lean.txt](FirstJetSpacetimeChecks.lean.txt) is one complete candidate text. It has **5976 UTF-8 bytes, 127 lines and one terminal LF**; Git blob `f456ee6a54537629aa283f8ac0d325583724552d`, SHA-256 `f6077ebede7775ada87c1a5f9e66c29076712b5e2f9e7a08f7528a4cc5725844`. It has not been submitted to Lean. This archive adds no canonical Lean source or accepted declaration.

## Frozen contract and actual composition

The exact 994-byte, 20-line anonymous header occurs once and matches [the published plan](../../FirstJetSpacetimePlan.md). The source has two ordinary imports, one anonymous example, zero new public names and zero named private helpers. The six caller class binders and all differentiability/span premises are unchanged.

The proof introduces the statement's two actual let definitions r and g. It constructs scalar spacetime joint span from the supplied spatial joint span and the actual time coordinate. At arbitrary time tau, its local equality uses b=L(0,1) and the correction v-b*tau; the complete covector follows from the two coordinate inclusions and real scalar linearity. No division or nonzero time premise is used.

One T19 call uses r and the actual moving vector family t composed with fst. The product's vector derivatives remain present. One T20 call then computes the actual coefficient derivative for that same g at the original arbitrary c0. For each fixed coefficient array, the proof first computes the material derivative of the actual background plus finite sum. It removes the resulting fixed background jet only when differentiating with respect to coefficients. Thus the original conclusion still uses the value and full material derivative of one actual u.

Empty scalar dictionaries cannot satisfy the scalar joint-span premise. An empty vector dictionary forces a trivial target. No extra nonempty, nontrivial, finite-dimensionality or completeness assumption is introduced. The finite dictionaries are substantive hypotheses; their existence in arbitrary infinite-dimensional models is not asserted.

## Stage order and reviews

The shared scope was registered in [Issue comment 7451138221](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7451138221). Stage-one commit `f27ba872c84eaa592c2cdac320db647f38322fc7` was published with expected parent `81f112550c8141bf488ce4e7302f4ea574e45aff`, force=false. Root observed the successful ref update at 04:03:27 UTC, read back the complete publication at 04:03:55, and the independent role separately did so at 04:04:09. Only after both actual readbacks was the existing proof role authorized to write this candidate.

Root, the original definitions/reuse role and the original independent audit reviewed these exact 5976 bytes. No definite mathematical or source-API defect was identified. Their review supports archival as uncompiled text; it does not certify elaboration, type inference, kernel acceptance or axiom closure. [REVIEW.json](REVIEW.json) preserves the exact independent receipt, the source identities and the pending checks.

The implementation audit adds two selected source files to the frozen phase-one inventory: Lean's `src/Lean/Meta/Tactic/Intro.lean` at the fixed toolchain commit, and Mathlib's `Analysis/Calculus/FDeriv/Comp.lean` at the fixed Mathlib commit. The former uses mkLetDecl to retain the values introduced by intro. The latter supplies the actual chain-rule binders. These source reads do not run either tactic or theorem.

## Current execution state

The manual original-executor pwd probe at **2026-12-06 04:06:37–04:06:42 UTC** returned HTTP 502 before process creation. It has no exit code. The public evidence records the raw diagnostic's length and SHA-256 without its internal connection endpoint. No replacement environment was created.

T19 and T20 still each have two complete uncompiled archival texts and no canonical producer/check sources. T21 now has this one complete uncompiled text, zero canonical sources, zero Lean commands, zero type queries and zero axiom-query results. Its two #check and two #print axioms lines are instructions awaiting execution.

T18 postpublication round 3 remains **UNKNOWN**. Empty polling of original session 84598 returned Unknown process id; that recovered neither a Lean exit nor a log. The prior accepted T18 round 2 is separate evidence and does not fill the missing round-3 receipt. Completed published B10 names remain 98, and the latest joint native verification scope remains 96. **Theorem 1 remains OPEN.**

## Required native recovery and acceptance

On original-executor recovery, first inspect the old T18 round-3 receipt, logs, processes and output objects before any retry or overwrite. Check the exact toolchain/pins and actual current sources. The last fully observed local foreign synchronization was f0c850cff2b84692d17d762f44a7e0209e06e466 with 2151 files; that historical observation does not certify current disk contents.

Use the original root compiler, one Lean thread and the shared lock `/workspace/shared/critical-lean-build.lock`. First execute T19 and T20's already frozen dependency, strict producer, independent check and native type/axiom gates against their exact candidates. Preserve every failed source version and raw output. Then run the planned strict T21 check with -j 1 -DwarningAsError=true, the explicit joint three Checks and CriticalEmbedding targets, and default lake build.

The new check's concrete elaboration risks are the local let introduction and branch conversions; precomp/prodMap and span image witnesses; product/CLM extensionality and real scalar actions; and the final actual finite-sum derivative and conversion to the same continuous synthesis. Inspect both complete printed predecessor types and both actual #print axioms outputs. Review the exact anonymous header in the source accepted by Lean. No placeholder or custom axiom is permitted.

The published [plan](../../FirstJetSpacetimePlan.md) contains the exact gate commands. Source inspection and matching hashes never replace their actual exits or native outputs. Canonical integration and completion counts require the successful original-environment gates and independent review.

## Ownership and publication

The original Reference owner keeps R02.b/L15–L16: the actual normal bundle, global family, common chart domain, joint smoothness, relative collars, incidence/avoidance and a common regular parameter. This conditional pointwise check supplies none of those geometric inputs; [the geometry handoff](../../FirstJetGeometryHandoff.md) states the remaining obligations.

The root fully read the intervening B01 commit e33b4a589914d4fdfb608d9ed492cea70cb56619, which adds seven documentary/draft files totaling 38525 bytes and preserves every prior file. The proposed archive is based on that updated main, modifies only new B10 verification paths, and carries the exact two actual T21 phase-one postpublication receipts. Publication still requires a fresh ledger/head, expected_sha, force=false, and full root and independent immutable readbacks. The same three direct roles continue; no branch, descendant, schedule or automatic wake-up is created.
