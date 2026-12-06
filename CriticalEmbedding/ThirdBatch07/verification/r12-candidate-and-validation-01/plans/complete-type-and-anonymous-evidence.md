# Checking the printed type and a retained consumer proof

This is an evidence plan for the frozen ThirdBatch07 sources. It records no new Lean run. A successful strict elaboration of a full anonymous consumer checks its binders, conclusion and proof term. A public `#print axioms` in that file reports the axioms of the public theorem that the command names. A record can establish both facts while the pretty printer abbreviates the displayed type.

## Read the existing record first

Inspect the saved stdout/stderr bytes of each actual strict invocation. Preserve its SHA-256, the source blob, command, exit code, input identities and target declaration. Review the complete type block from the relevant `#check @name` through its final conclusion, separately from the axiom record and any unrelated diagnostics. UI clipping is resolved by reading the raw file. A pretty-printer placeholder such as U+22EF `⋯`, a cut-off tail or an incomplete log leaves the complete type display unverified. A singular source annotation or a passing axiom query cannot fill that gap.

Use a display-only supplement if an unabridged display is required and the original raw display is incomplete. For an imported public producer this supplement only imports its already built module and queries the same constant. Local `pp.all true` and a sufficiently large `pp.maxSteps` apply to the type query. The pinned default is 5000 expression visits, after which Lean may still print `⋯` even with `pp.all`. Record the actual options and inspect the new raw block for residual omissions, a complete end and the intended declaration. Keep the axiom query under separate local options `pp.all false` and `pp.universes false` so that names are readable and the matching rule stays exact.

R10, R11 and R12 already contain a retained private theorem and an explicit axiom query for it. Their actual strict receipts determine whether those checks have passed. If only their type display is incomplete, add only a type-display query. A query-only diagnostic may load the exact already built module, locate that specific private constant in the imported environment, and render its `ConstantInfo.type` under the same complete-print criteria. Record the resolved kernel name. The check must report a missing constant as such. It must never silently query a different constant, re-elaborate the proof, create a mirror solely to rerender a type, or use this diagnostic access as a mathematical cross-module API.

## When the consumer proof itself needs an axiom record

The pinned elaborator handles `example` under `withoutModifyingEnv`. The anonymous proof has no persistent declaration to query afterwards. For the nine separate pending consumers, preserve the existing description of actual evidence as strict elaboration of the complete anonymous example plus any actual axiom report for the named public producer.

When an additional axiom record for that proof term is required, make a diagnostic copy of the exact recorded consumer source under a new review-only module path. Keep its imports, original namespace, local instances, notations, parameters and proof application. Change only its single top-level `example` declaration label to `private theorem audit_consumer_witness`. Append the private axiom query in the same namespace. If an unabridged public type query is also outstanding, put its locally scoped pretty-printer options in this same diagnostic. Keep a byte-level record of all diagnostic insertions. Removing those insertions and exactly reversing the label change must reconstruct the entire original source and its Git blob and SHA-256. The public producer source and the original independent consumer source stay frozen.

Run the prepared diagnostic once against the gate-qualified dependency oleans when authorized. For example, for a staging root S the physical file could be `S/CriticalEmbedding/ThirdBatch07/AuditEvidence/Q1.lean`. With the Lake package environment selected from the real repository, the command shape is

```text
lake env lean -j1 -DwarningAsError=true --root=<absolute-S> <absolute-S>/CriticalEmbedding/ThirdBatch07/AuditEvidence/Q1.lean
```

The path relative to the resolved root sets the main module to `CriticalEmbedding.ThirdBatch07.AuditEvidence.Q1`. In the Q1 consumer the original declaration namespace is `CriticalEmbedding.ThirdBatch07.TerminalQuadraticIndependentChecks`. The private proof's exact kernel name would therefore be

```text
_private.CriticalEmbedding.ThirdBatch07.AuditEvidence.Q1.0.CriticalEmbedding.ThirdBatch07.TerminalQuadraticIndependentChecks.audit_consumer_witness
```

For each other file derive the two parts independently from its actual diagnostic file path and its retained source namespace. Log and verify the exact main module, source path and corresponding kernel name. The present independent runner resolves source paths beneath the actual repository root. An isolated staging invocation needs the correct root and input mapping before that runner could be reused for it.

Save the diagnostic bytes, both source identities, before/after hashes of its transitive project inputs and three pinned configurations, the exact command, shared lock identity, actual start/end/exit and raw output digest. Require one real matching `#print axioms` answer for the exact private name, with the reported dependency set contained in `{propext, Classical.choice, Quot.sound}`. Match the complete record, including a possible empty set. Record any foreign name, missing answer or truncation. A passing result is an axiom check of the retained private witness with the same consumer statement and proof text. It does not retroactively assign a name or a separate axiom receipt to the original erased example. Existing accepted public gate results and the later supplementary evidence remain distinguishable.

## Pinned implementation references

These paths are under `/workspace/scratch/6c2fc578a50e/toolchain/lean-4.35.0-linux/src/lean`.

| Source and line | Behavior checked |
| --- | --- |
| `Lean/Elab/MutualDef.lean:1196` | The example path checks the declaration inside `withoutModifyingEnv`. |
| `Lean/PrettyPrinter/Delaborator/Options.lean:15`, `:19`, `:179`, `:199` | `pp.maxSteps`, `pp.all`, proof and deep-term display controls. |
| `Lean/Shell.lean:155`, `:353` | The CLI accepts `-R` / `--root` as the root for deriving the input module name. |
| `Lean/Util/Path.lean:146` | The real input file must lie under the resolved root. Removing the root and extension yields the dotted main module. |
| `Lean/PrivateName.lean:29` | `mkPrivateNameCore` prefixes the full user name with `_private.<mainModule>.0`. |
| `Lean/Elab/Print.lean:293`, `:300`, and `Lean/Message.lean:276`, `:838` | The axiom command resolves its argument, calls `collectAxioms` on that constant and emits its name and actual dependency list. |
