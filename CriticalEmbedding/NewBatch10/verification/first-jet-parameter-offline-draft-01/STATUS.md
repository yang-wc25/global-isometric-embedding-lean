# T20 finite vector-family first jets — uncompiled candidate archive

**UNCOMPILED OFFLINE DRAFT.** This directory contains two complete candidate proof texts. Source-level and independent mathematical/API review are complete; no T20 Lean, native type or native axiom command has run. Both canonical `.lean` paths are still absent. Theorem 1 remains OPEN.

## Registration and fixed scope

The exact PJD0–5 contracts were registered in [Issue 1 comment 7450314156](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7450314156), then published in [stage-one commit 2d06e071](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/2d06e071983c8bce106f1a2df065f7a408610197). The root and independent reviewer completed actual five-file postpublication readbacks before the existing two author roles began preparing these texts. [Notice 7450417845](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7450417845) records that transition.

The proposed producer remains `CriticalEmbedding.NewBatch10.hasFDerivAt_firstJet_sum_smul`. The check remains one anonymous affine application. The producer imports exactly FDeriv.Add and Module.FiniteDimension publicly; the check imports only the producer ordinarily. Neither candidate imports T19. The original scalar-atlas and geometric obligations stay with their current owners.

## Exact complete texts

| File | UTF-8 bytes | Git blob SHA-1 | SHA-256 |
|---|---:|---|---|
| `FirstJetParameter.lean.txt` | 2046 | `4818833abfad6aec7f81196f8d8c56f83a492c82` | `1d999c99b9fd0b43880deaed15f02abdfd98bce4aa4356db47b724eb8017a205` |
| `FirstJetParameterChecks.lean.txt` | 2114 | `243d6ae7c5a38936c08a8afe1c08076dd494bea5` | `6b017ac49a09554005233b16c054a407172989d4c69d72fa9a02a9c1da14c9a9` |

Each file ends with one LF and begins with `-- UNCOMPILED OFFLINE DRAFT`. There is one proposed public theorem, one anonymous example, two pending `#print axioms` commands in total, and one pending complete-name `#check`. The commands have no output because they have not run.

## Literal frozen declarations

The producer header is 521 bytes without a terminal LF, SHA-256 `a6ad5be9fffeb6597bc62b6c5b074fdf61ad631bb09218be807af9a9b131a524`:

```lean
theorem hasFDerivAt_firstJet_sum_smul {X F ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (g : ι → X → F) (x : X) (hg : ∀ i, DifferentiableAt ℝ (g i) x)
    (c₀ : ι → ℝ) :
    HasFDerivAt
      (fun c : ι → ℝ ↦
        ((∑ i, c i • g i x), fderiv ℝ (fun y ↦ ∑ i, c i • g i y) x))
      (LinearMap.toContinuousLinearMap
        (Fintype.linearCombination ℝ (fun i ↦ (g i x, fderiv ℝ (g i) x))))
      c₀
```

The anonymous header is 572 bytes without a terminal LF, SHA-256 `883867709388922d2807c496260fc7d85979b02f4fc5ecd0ef5e87e8c8f0499c`:

```lean
example {X F ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (g : ι → X → F) (u₀ : X → F) (x : X)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hu₀ : DifferentiableAt ℝ u₀ x)
    (hspan : Submodule.span ℝ
      (Set.range fun i ↦ (g i x, fderiv ℝ (g i) x)) = ⊤)
    (c₀ : ι → ℝ) :
    Function.Surjective
      (fderiv ℝ (fun c : ι → ℝ ↦
        (u₀ x + (∑ i, c i • g i x),
          fderiv ℝ (fun y ↦ u₀ y + ∑ i, c i • g i y) x)) c₀)
```

The root and independent reviewer matched both headers literally against the published plan. Neither text adds a global section variable, extra class premise, named helper or axiom. The producer assumes no finite dimensionality or completeness of X/F. Its finite coefficient space is enough to make the synthesis map continuous.

## Argument preserved by the candidates

For each coefficient array c, the producer first computes the actual material derivative at x of the finite function sum. Both components then equal the value of one continuous linear synthesis Q at that same c. The proof identifies the whole coefficient function J with Q and applies `Q.hasFDerivAt` at the arbitrary supplied c₀.

The observer first proves that the actual finite perturbation is differentiable at x. It uses hu₀ to split the material derivative of background plus perturbation. Only after this step does it remove the background jet as a constant in the coefficient variable. The producer gives the actual outer derivative Q, and the joint-span premise proves this same Q surjective.

Empty indices and trivial spaces remain included. The producer also permits infinite-dimensional X or F. The consumer retains its full joint-span premise; it does not assert finite generation of an arbitrary infinite-dimensional jet space. Supplied pointwise differentiability does not establish a jointly smooth global bundle family.

## Review evidence and native work still pending

`REVIEW.json` embeds the independent reviewer's exact 2407-byte compact JSON (no final LF), SHA-256 `0603a15b6795c864cbd69b4a337786ea8d242f6267203bc0c89b0580de450f33`. That review actually reread six fixed Mathlib source files, 118170 bytes. The complete larger reuse/ownership/import inventory is already published in the stage-one commit.

The first selected proof-level native focus is producer lines 33–36, where Lean must elaborate finite-sum and constant-smul material derivatives. Further focus is producer lines 43–46, where the same pair of sums becomes the continuous synthesis value. The observer uses the generated `HasFDerivAt.fun_sum` with named arguments u, A and A', then depends on product/addition and CLM coercions for the material/parameter rewrites. The entire files are uncompiled; these locations are review priorities, not compiler diagnostics.

Both submitted candidates were complete on first receipt and remain unchanged. There has been no T20 compiler attempt. A lexical scan without proof placeholders and a static mathematical review do not establish Lean acceptance or an axiom closure.

## Executor and actual gates

The latest original-executor probe started at 2026-12-06 03:01:21 UTC and returned by 03:01:26 UTC with HTTP 502 before process creation. No replacement environment was created. Public diagnostics retain the original error's byte count and SHA-256 while omitting its internal connection endpoint. Current remote source has not been synchronized locally.

T18 postpublication round 3 remains UNKNOWN. On recovery, inspect old session 84598 and its original receipt, logs, process and object state before retrying or overwriting anything. The last complete observed local foreign-source synchronization remains `f0c850cff2b84692d17d762f44a7e0209e06e466` (2151 files).

After that inspection and exact current-source/control synchronization, the root prepares canonical files and runs under `/workspace/shared/critical-lean-build.lock`, with one Lean thread:

```text
lake build Mathlib.Analysis.Calculus.FDeriv.Add Mathlib.Topology.Algebra.Module.FiniteDimension
lake env lean -j 1 -DwarningAsError=true -o .lake/build/lib/lean/CriticalEmbedding/NewBatch10/FirstJetParameter.olean CriticalEmbedding/NewBatch10/FirstJetParameter.lean
lake env lean -j 1 -DwarningAsError=true -o .lake/build/lib/lean/CriticalEmbedding/NewBatch10/FirstJetParameterChecks.olean CriticalEmbedding/NewBatch10/FirstJetParameterChecks.lean
lake build CriticalEmbedding.NewBatch10.FirstJetParameterChecks CriticalEmbedding
```

Keep each actual command, source snapshot, timestamps, exit status and raw output, including failures. Read the whole printed producer type and the actual anonymous elaboration. Read actual `#print axioms` output and accept only permitted standard Lean axioms. These steps remain future work.

## Main conservation and counts

The fresh preparation observation at 2026-12-06 03:12:19 UTC has main `2d06e071983c8bce106f1a2df065f7a408610197`, nontruncated tree `84600eaf0151d7bb7c6d7e6962e080f4645615a5`, 10848 blobs, and the complete 541-comment Issue ledger. All previous 540 bodies are unchanged. The only new comment is this leaf's phase-one publication notice. The two canonical paths and all new archive paths are absent in that baseline.

This packet is intended to add six files under NewBatch10 verification: these two texts, STATUS.md, REVIEW.json, and the previous stage-one root/independent publication receipts. It preserves all existing source, controls and other owners' paths. Publication still requires a fresh main/Issue check, expected-SHA non-force update and full independent readbacks.

The separately archived stage-one receipts preserve the exact root 2422-byte text and the independent reviewer's actual compact 1040-byte transmission without a final LF. At that earlier publication, complete candidate count was zero. These later two texts do not change that historical observation.

**Current recorded counts:** T20 complete uncompiled texts 2; canonical T20 files 0; actual T20 Lean/type/axiom commands 0; T19 uncompiled texts 2 and no canonical files or native results; completed B10 published names 98; most recent joint native scope 96. Theorem 1 remains OPEN.
