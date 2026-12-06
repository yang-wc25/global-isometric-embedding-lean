# AH40 candidate 01: complete proof texts, native acceptance pending

This is a substantive **UNCOMPILED** attempt under [claim 7458518432](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7458518432). The phase-one DAG and exact interfaces were actually published at `c6953b1cf3c0248e4258628adcf4c069f5687f1d` and independently read back in full before these proof bodies were written.

## Exact candidate texts

| File in this archive | UTF-8 bytes | SHA-256 | Frozen header |
|---|---:|---|---:|
| [SecondHost.lean.txt](SecondHost.lean.txt) | 5217 | `a744341d6ef20779e381b0dbd2b1c9a0191e558c88b2670f8ad023b4a97f7c08` | 1259 bytes, unchanged |
| [NativeConsumer.lean.txt](NativeConsumer.lean.txt) | 6491 | `6e3a462bdf082daacb075df383b3433d0c1b7a43aeb419ad62c38010cabfd9e6` | 4724 bytes, unchanged |

Each source begins with an explicit uncompiled marker. The files are archival text, not imported `.lean` modules. They have not been elaborated, compiled or queried for axioms. Their text contains one public declaration and one anonymous application, but **zero new accepted public results**. No canonical source, global aggregator, Lake file or other owner's file is added by this attempt.

The producer implements AH40.1–4 in a single proof. It identifies `Q v` with the existing coefficient functional on the coordinate outer product, uses the finite product supremum norm and two actual operator bounds, obtains `m ≤ scale` from the given physical witness, and normalizes the original `Q`. The original set is included in the unit test at `t/m`; the measure and exponent remain the supplied ones. Positivity of `m` is unconditional under the explicit positive `b,M`; a lower bound on a form's coefficient norm is proved only after its actual witness is supplied.

The anonymous application implements AH40.5 by calling AH38 once and the new producer once. The same `d,U₀,H,Ψ,z₀` precede the metric, and the same `U,W,X,ψ,δ,ν,T,μ,C₀,ε,N` are carried into the conclusion. It retains the original unit bound and supplies it directly to the added estimate. Its local `maxHeartbeats 800000` and `maxSynthPendingDepth 4` are source options, not records of an executed budget; no linter is disabled.

## Static reviews and precise remaining risks

The proof and reuse roles each read the opposite source, and the independent auditor read both immutable blobs in full. Their three exact JSON review bodies are included. All confirmed the frozen signatures and found no definite mathematical defect. Root separately read both blobs and seven exact Mathlib source bodies, 243213 bytes, recorded in [mathlib-api-intake.json](mathlib-api-intake.json). These are source checks, not compiler tests.

The remaining risks are concrete: definition reduction through `L,χ,q,F,scale`, the inferred finite function norm instances, quadratic-form scalar/comp equality, and the consumer's existential/conjunction destructuring through dependent `let` bindings. The independent review records an old diagnostic on a different AH38 declaration header; it is historical evidence only. **There is no observed AH40 elaboration failure and no basis for changing the frozen header in advance.**

All claimed proof execution remains pending. The first native attempt must compile the exact inputs in the original environment, preserve any actual error, and distinguish a parsing/elaboration error from infrastructure failure. A required signature change, if one arises, must be explicitly registered and reviewed rather than concealed.

## Execution evidence and continuation

[executor-observations.json](executor-observations.json) records the original entry's capability-query failures before process creation. The latest archived manual check is at 2026-12-06 14:10:41 UTC. It has no native command exit code. No Lean or Lake process was started, no second executor was created, and no scheduled polling or automatic wakeup was used. Internal routing addresses are omitted from these public summaries. Both later `pwd` observations retain the original tool-error byte length and SHA-256. The 13:41:23 record preserves only the earlier structured observation.

The last actual successful native operation was the original metadata/index synchronization to `b304a112` at 13:37:21.720677 UTC. The physical workspace has not subsequently been observed. On recovery, root must first inspect the actual workspace/logs/toolchain and synchronize the latest main under the shared lock without overwriting other contributors. The author and independent-prefix strict gates, real explicit and default Lake builds, complete type and standard-axiom checks remain mandatory.

The archive also carries the actual root and independent post-CAS receipts for the **previous phase-one** publication, its actual publication-comment readback, and the two earlier pre-CAS votes. These are clearly different events. None is relabeled as a post-CAS readback of this later attempt.

P05.02.a still supplies the actual full determinant Hessian and physical bounds; Q02.04 and B07/C11 still supply the coefficient/sampling/measurability identification. AH39, B10 and original-team ownership remain unchanged. No extra assumptions are inserted into Theorem 1, which remains **OPEN**. Continue native closure when the original entry becomes available, and continue complementary reuse analysis while it is unavailable.

## Fresh-main preservation and rejected duplicate work

Before this archive, B10 advanced main to `4399197c02501ab2f9bf7fa7001a93bbd31d182c`, parent `c6953b1c`, adding 26 UTF-8 documents and evidence files (193208 bytes). Root and the independent reviewer each read all 26 bodies; the complete trees preserve the old 11303 leaves, all AH40 inputs and all controls. This archive is based on that fresh main. The two foreign-update receipts retain the exact readback scope.

[Existing polarization inputs](REUSE_DECISION.md) records a targeted follow-up reuse check. The actual B03 physical direction and existing Mathlib/Installation APIs suffice for the identified use; no further producer or new ownership claim is created. It explicitly retains the full determinant and Taylor-factor obligations.
