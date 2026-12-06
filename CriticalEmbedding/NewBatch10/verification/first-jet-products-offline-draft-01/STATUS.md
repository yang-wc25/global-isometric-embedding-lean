# T19 first-jet products — uncompiled draft archive

**Status: UNCOMPILED OFFLINE DRAFT.** The two complete proof texts in this directory passed source-level and independent mathematical/API review. No T19 Lean command, type query or axiom query has run. The formal `.lean` paths are still absent. Theorem 1 remains OPEN.

## Authorization, ownership and historical status

This is the same FJP0–4 leaf registered in [Issue 1 comment 7449289335](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7449289335). The [explicit preparation decision 7449867907](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7449867907) permits these uncompiled texts after the contracts and reuse boundary were frozen. It changes only this window's earlier decision to defer candidate writing. The earlier records of zero candidate texts and zero compiler runs remain true at their recorded times.

Only the existing three direct agents worked on these texts. The root remains the sole Git writer and actual compiler. The original Reference, Coefficients, Incidence and other windows retain their paths and geometric obligations. No branch, force update, new agent, descendant, schedule or automatic wake-up is introduced.

## Exact candidate objects

| File | UTF-8 bytes | Git blob SHA-1 | SHA-256 |
|---|---:|---|---|
| `FirstJetProducts.lean.txt` | 4320 | `8ad659478fee48bbcd0eefeaf09621420906044e` | `7ceb28bb0e30fa099287168d5ba0b6a08f149de7feaffa2c57f4bb42b8308edc` |
| `FirstJetProductsChecks.lean.txt` | 2274 | `04f537aebacd8d001b1ae05b144bbf4793ef6d55` | `08d42bbd19ed41087dbeb6061532fd125186475566fd004386b2b2acf5e42dde` |

Both files start with the valid Lean comment `-- UNCOMPILED OFFLINE DRAFT` and retain the `.lean.txt` extension. The producer has exactly the two registered public Mathlib imports and one proposed public theorem. The observer has one ordinary producer import and one anonymous example. Its `#check` and both files' `#print axioms` commands are present as pending commands; there is no output from them.

## Frozen full declarations

The producer header is exactly 596 UTF-8 bytes without a final LF, SHA-256 `3528928818e045af4fd32dff5eb32a0719d1f155bdffb0a7bd0a9dd7630d2441`:

```lean
theorem span_firstJets_of_smul {X F ι κ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Finite κ] (s : ι → X → ℝ) (t : κ → X → F) (x : X)
    (hs : ∀ i, DifferentiableAt ℝ (s i) x) (ht : ∀ j, DifferentiableAt ℝ (t j) x)
    (hscalar : Submodule.span ℝ (Set.range fun i ↦ (s i x, fderiv ℝ (s i) x)) = ⊤)
    (hvector : Submodule.span ℝ (Set.range fun j ↦ t j x) = ⊤) :
    Submodule.span ℝ (Set.range fun p : ι × κ ↦
      (s p.1 x • t p.2 x, fderiv ℝ (fun y ↦ s p.1 y • t p.2 y) x)) = ⊤
```

The anonymous application header is exactly 634 UTF-8 bytes without a final LF, SHA-256 `edbc7d9804fd429bc2cf0550c60d249f718401975fb463a99fbfee4487f116a1`:

```lean
example {X F ι κ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fintype ι] [Fintype κ] (s : ι → X → ℝ) (t : κ → X → F) (x : X)
    (hs : ∀ i, DifferentiableAt ℝ (s i) x) (ht : ∀ j, DifferentiableAt ℝ (t j) x)
    (hscalar : Submodule.span ℝ (Set.range fun i ↦ (s i x, fderiv ℝ (s i) x)) = ⊤)
    (hvector : Submodule.span ℝ (Set.range fun j ↦ t j x) = ⊤) :
    ∀ (v : F) (D : X →L[ℝ] F), ∃ c : ι × κ → ℝ,
      let u : X → F := fun y ↦ ∑ p : ι × κ, c p • (s p.1 y • t p.2 y)
      u x = v ∧ fderiv ℝ u x = D
```

These are literal matches to the immutable registered plan blob `9e219b56db22916dff298986a1bcc506a8e1730f`. There are no extra global section premises or caller-side finite-dimensional, completeness, nontriviality, orientability or global-frame assumptions.

## What the candidate proof does

| Node | Concrete argument in the text | Validation state |
|---|---|---|
| FJP1 | Map every scalar first jet by the linear map `(b,l) ↦ (b • t_j, b • Dt_j + l.smulRight t_j)` into the span of actual product jets. | Static review only |
| FJP2 | Use the finite vector synthesis map to derive finite dimensionality of F inside the proof, then choose one continuous linear right inverse R. | Static review only |
| FJP3 | Put `a = R v`, `B = ∑ a_j Dt_j`, and lift `D-B` through that same R. Sum the resulting product-jet combinations. | Static review only |
| FJP4 | Choose one coefficient array c from the joint-jet synthesis. Prove the value and actual derivative of the same finite function sum. | Static review only |

The empty vector-index case is retained: its original span premise forces the target space to be trivial. The producer permits arbitrary X and an arbitrary scalar index. It does not claim that finitely many scalar jets span an infinite-dimensional first-jet space in the observer.

No parameter-derivative surjectivity is asserted here. A later consumer must first identify its entire coefficient-to-jet function with the appropriate continuous linear or affine map before differentiating it.

## Review evidence and remaining native checks

`REVIEW.json` contains the exact independent receipt (4598 bytes, SHA-256 `a4b56d5610fc4d86692d16220494c96409d456ee5a916e63f482935d9db01845`), complete header texts, source metadata, root lexical checks, the preserved transmission correction, and the observed main/Issue baseline.

The independent reviewer actually fetched and checked 25 distinct pinned Mathlib source texts, 597614 UTF-8 bytes, during this draft review. The root separately read six key Mathlib sources and checked their complete bytes and hashes. The registered phase-one inventory and the implementation guide still supply the larger import/reuse closure. These source reads establish the API review provenance; they do not establish compilation.

The first meaningful native check is producer lines 36–41, where Lean must elaborate and reduce `Phi`, `StrongDual`, `flip` and `smulRight`. The rewrite at line 48, continuous/linear coercions at lines 58 and 64, and the observer's componentwise products and `let u` also remain unvalidated by Lean. No definite source error is known after static review.

The author's first observer transport message was incomplete and contained a wrong tail and `skip`. The author withdrew it before root candidate ingestion and sent the complete `04f537...` text. That fragment was never a file, blob, tree or compiler input. Its text is retained in `REVIEW.json` as a rejected transmission fragment. The accepted candidates contain no proof placeholder token; the observer's tactic subgoal `?_` is followed by its complete proof.

## Original executor and pending gates

The original executor still failed before process creation with HTTP 502 at the 2026-12-06 02:29:33 UTC probe. No replacement Lean environment was created. Current remote main has not been materialized locally; the last actual full local foreign-source synchronization remains `f0c850cff2b84692d17d762f44a7e0209e06e466` (2151 files).

T18 postpublication round 3 remains UNKNOWN. Its last observed receipt had no acquired lock or commands, but the process may have progressed after that observation. On recovery, first inspect that original receipt, logs, process/object state and old session 84598. Do not overwrite the record or assume an exit code.

After that inspection, synchronize the current exact source/control bytes, confirm ownership and both heads, and prepare the canonical files. Under the existing shared lock `/workspace/shared/critical-lean-build.lock`, the root runs the following gates, preserving every actual command, source snapshot, start/end, exit status and raw output:

```text
lake build Mathlib.Analysis.Calculus.FDeriv.Mul Mathlib.Topology.Algebra.Module.FiniteDimension
lake env lean -j 1 -DwarningAsError=true -o .lake/build/lib/lean/CriticalEmbedding/NewBatch10/FirstJetProducts.olean CriticalEmbedding/NewBatch10/FirstJetProducts.lean
lake env lean -j 1 -DwarningAsError=true -o .lake/build/lib/lean/CriticalEmbedding/NewBatch10/FirstJetProductsChecks.olean CriticalEmbedding/NewBatch10/FirstJetProductsChecks.lean
lake build CriticalEmbedding.NewBatch10.FirstJetProductsChecks CriticalEmbedding
```

The raw `#check` output must show all five producer class binders, both differentiability assumptions, the scalar joint-jet span and vector-value span assumptions and the actual product-jet conclusion without truncation. Native syntax may print unnamed arrows or different line breaks, so the source header hash and full native output serve distinct checks. Actual `#print axioms` output must contain only permitted standard Lean axioms. No current axiom result is inferred from the text.

## Remote conservation and publication boundary

At preparation, main is `4422eefa1bb3904b7253f0e0b2dfbf4a517075ea`, tree `b3f8dbb67bbb7717e86f087be3b532f18adea9aa`, with 10829 blobs and a nontruncated tree. The full Issue ledger contains 536 comments; all earlier 535 bodies are unchanged. The intervening B01 publication adds ten documents and modifies two of its own coordination documents. All twelve full texts (96723 bytes) were read and hash-checked. There are no overlapping T19 files, changed existing Lean inputs, changed root controls or deletions.

COORDINATION.md, DEPENDENCY_GRAPH.md and lakefile.lean were read at that immutable head. The complete tree has no AGENTS.md or claims directory. The actual shared claim remains Issue 1. The new archive is intended to add only the four files in this directory and two prior publication receipts under the same NewBatch10 verification prefix. Fresh main/Issue checks, non-force expected-SHA publication and full root/independent immutable readbacks remain mandatory; this preparation record does not itself assert that publication occurred.

A later prepublication refresh at 2026-12-06 02:38:05 UTC observed main `3b9f2fa0d28934f8c4b6eb552f31742acfd9910f`, tree `23f79436d02588e825814bfe39e5cab96a259eac`, with 10837 blobs. Its eight additional B01 archive documents (35817 bytes) were read in full and hash-checked; no existing file changed or disappeared. The complete Issue ledger then contained 537 comments, with all prior 536 bodies unchanged. The preparation baseline above remains a historical observation. The final CAS must use the newly verified current head.

Independent prepublication review also corrected the wording of the two span assumptions and removed an internal executor endpoint from the diagnostic before archival publication. The original diagnostic's byte count and SHA-256 are retained in REVIEW.json. The complete Lean candidates, imports and headers were unchanged.

The two separately archived publication receipts concern the earlier four-document implementation-guide commit `6df50dd7155ca8194d7033299ebcd125454f94de`. The root receipt preserves its exact 1904-byte archival text. The independent receipt is the same JSON object in its previously announced 806-byte archival serialization (two-space indentation and final LF); the reviewer's compact transmitted object was 704 bytes. Neither receipt is new compiler evidence.

**Counts:** complete T19 candidate texts 2; canonical T19 Lean files 0; T19 Lean commands 0; T19 native type/axiom queries 0; completed published B10 names 98; latest joint native scope 96. Theorem 1 remains OPEN.
