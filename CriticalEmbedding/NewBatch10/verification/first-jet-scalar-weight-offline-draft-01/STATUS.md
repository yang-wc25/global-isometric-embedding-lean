# T22 — common scalar weight: complete uncompiled candidate

Status: **UNCOMPILED OFFLINE DRAFT**. This packet records a complete source candidate and static reviews; it records no Lean acceptance.

## Ownership and phase order

New batch #10/10 remains the sole writer of `CriticalEmbedding/NewBatch10/`. Claim [7451610876](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7451610876) freezes one producer, one public theorem, no Checks module, no named helper, and no anonymous example. The original Reference R02.b / L15–L16 owner keeps the actual global normal family, chart compatibility, collars, common parameter choice and uniform smallness obligations. No ownership is transferred by this packet.

Phase one was published at [a672aa06be69413903c51074d59e525d337160f2](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/a672aa06be69413903c51074d59e525d337160f2), sole parent `8877b8baf671d4dd63861a22fe93174ee8357e27`, tree `ea6712ec38cf77220ca902769847c42e4a77f0ad`. Root actually reread that publication at 04:39:14 UTC and the independent reviewer at 04:39:31 UTC on 2026-12-06, before proof-body authorization. Both original receipts are carried unchanged beside this packet. Phase-one publication notice [7451698652](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7451698652) was actually read back byte-for-byte.

The proof author produced the complete candidate after that gate. Root, the definitions/reuse reviewer, and the independent reviewer read the same full candidate. All approve only uncompiled archival, without modifying the frozen declaration.

## Exact source identity and statement

The only candidate is `FirstJetScalarWeight.lean.txt`: 2051 UTF-8 bytes, 49 LF-terminated lines, exactly one terminal LF; Git blob `1b1995ca674fb74d3805e048dd700faea710ead7`, SHA-256 `6aae9735430a101d7a36c6c74c4dfb9a336dd8f292427c69ec325e9cb5aab54c`. Its canonical path remains absent: `CriticalEmbedding/NewBatch10/FirstJetScalarWeight.lean`.

The 504-byte, nine-line statement, with no terminal LF in the frozen header, is unchanged (Git `d9a590b2ea7f590471765b1b9ec034ae5298e2ce`; SHA-256 `6a7646ab89f4f621e5105c50b4a4986202be5edabd171da392df83dc3e57228a`):

```lean
theorem span_firstJets_smul_eq_top_iff {X F ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (η : X → ℝ) (g : ι → X → F) (x : X)
    (hη : DifferentiableAt ℝ η x)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (hηx : η x ≠ 0) :
    Submodule.span ℝ (Set.range fun i ↦
      (η x • g i x, fderiv ℝ (fun y ↦ η y • g i y) x)) = ⊤ ↔
    Submodule.span ℝ (Set.range fun i ↦ (g i x, fderiv ℝ (g i) x)) = ⊤
```

The candidate has exactly one `public import Mathlib.Analysis.Calculus.FDeriv.Mul`, one public theorem in `CriticalEmbedding.NewBatch10`, and one textual, **unexecuted** `#print axioms`. It has no new public structure, private named helper, Checks source, anonymous example, placeholder or custom axiom. The statement adds no finite-dimensionality, completeness, nontriviality, positive weight, globally nonzero weight, finite index, or inhabited index assumption.

## Proof mechanism and static checks

At the fixed point set a = η(x), ℓ = Dη(x), and D = X →L[ℝ] F. The two diagonal maps are the action of the same unit `Units.mk0 a hηx` on existing identity continuous linear equivalences. The lower block is existing `ContinuousLinearMap.smulRightL ℝ X F ℓ`. Existing `ContinuousLinearEquiv.skewProd` therefore acts by

`E(v,A) = (a • v, a • A + ℓ.smulRight v)`.

The lower block receives the original v. Its definition preserves the underlying function even though the continuity certificate uses an existence theorem. Evaluation at an arbitrary direction reduces `hjet` to the symmetry of the actual `fderiv_fun_smul` identity; no surrogate derivative is substituted.

Both range inclusions explicitly reuse the same index i. The forward image witness is `jet i`; the reverse range witness uses `(hjet i).symm`. This also handles an empty index type. The final two lines use `Submodule.span_image_linearEquiv E.toLinearEquiv` and `Submodule.map_eq_top_iff` with the same E and the original span.

The coefficient is the same scalar function for every member of the family. The phase-one counterexamples to nonzero-free, per-column-weight, or differentiability-free variants remain relevant. They are paper calculations, not compiled Lean results. This pointwise lemma supplies neither a uniform inverse bound as η approaches zero nor any global cutoff construction or common C¹ buffer.

## Source reuse and review evidence

The fixed Mathlib commit is `56a005855ea17e0b0958f73ec801ae140b0a1679`; the Lean commit is `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The frozen inventory remains 22 selected complete source inputs / 540593 bytes, including 18 Mathlib public-import witnesses, three nearest project bodies and the total-fderiv boundary source. It is not the complete transitive dependency closure.

Implementation review adds two actual root full-source reads: `Mathlib/Algebra/GroupWithZero/Units/Basic.lean` (20990 bytes) and `Mathlib/Data/Set/Operations.lean` (14729 bytes). Selected root input identities therefore total 24 files / 576312 bytes, with earlier complete reads explicitly reused. Their exact hashes and source-level evidence are in `REVIEW.json`. The alternative `Set.range_comp'` route inspected by the definitions reviewer is unused; its three extra files are not added to this candidate's required-source count.

The author receipt is 856 bytes; the independent candidate receipt is 1811 bytes, both compact with no terminal LF and reproduced unchanged in `REVIEW.json`. The definitions review and root findings are also recorded there. Static source inspection does not certify elaboration, the final exported type, or axioms.

## Actual runtime state

The original executor's manual `pwd` probe ran from 04:47:26 to 04:47:30 UTC on 2026-12-06 and failed with HTTP 502 before process creation. No Lean or Lake process was started. The retained private diagnostic has 348 UTF-8 bytes and SHA-256 `8ad8daf1a14adbc483a754d4e18771b85a4051bf9b67a88bf4cf6290863c04b7`; its internal endpoint is not published.

T18 round 2 remains an actual successful native run; its later publication round 3 remains **UNKNOWN**. The earlier `Unknown process id 84598` response supplied no exit code or log recovery. This packet does not reinterpret it as success or failure. On executor recovery, inspect the original round-3 logs, receipt, objects and processes before any retry or overwrite.

| Item | Actual state at this archive preparation |
| --- | --- |
| T22 complete candidate files | 1, uncompiled |
| T22 canonical source files | 0 |
| T22 Lean/Lake/type/axiom commands | 0 |
| T22 accepted new public declarations | 0 |
| T19 complete uncompiled candidate files | 2 |
| T20 complete uncompiled candidate files | 2 |
| T21 complete uncompiled candidate files | 1 |
| Published completed B10 public names | 98 |
| Latest fresh joint native scope | 96 |
| T18 postpublication round 3 | UNKNOWN |
| Main paper Theorem 1 | OPEN |

## Pending native gates and continued work

Root remains sole compiler under `/workspace/shared/critical-lean-build.lock`. Recover original execution state, synchronize the latest main without overwriting another owner's work, and preserve each attempted command's input hash, output and exit status. Materialize a canonical candidate only for the controlled native attempt, then run producer verification with `-j 1 -DwarningAsError=true`. No such command has run for T22.

A fresh single-import query must print the full exported type (including all implicit/typeclass parameters and deep terms) and actually execute `#print axioms CriticalEmbedding.NewBatch10.span_firstJets_smul_eq_top_iff`; only standard Lean axioms are allowed. Check that exactly the frozen four caller classes and hypotheses survive. Any failed attempt, including recovery output containing `sorryAx`, stays recorded as failed.

The future 44-target list in `REVIEW.json` includes the 42 existing B10 canonical modules, T22 and `CriticalEmbedding`; T19–T21 draft text files are absent from that list and are not being treated as imports. A multi-target Lake build is distinct from a fresh joint import and complete axiom query over all published names. Existing `PublishedAll` explicitly covers 91 legacy declarations; merely compiling it cannot extend the latest fresh joint native scope of 96 to 98. Default `lake build`, exact signatures and actual axiom output remain required at their respective integration gates.

This archival step does not close SW5 or Theorem 1 and is not a stopping point. Continue the original team's work, manual recovery checks when warranted, reuse inspection and complementary unclaimed nodes. Do not start extra agents, descendants, branches, scheduled reports or automatic wakeups.
