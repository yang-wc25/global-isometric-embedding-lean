# AH39: moving stress charts to fixed coordinates — native acceptance

This release records the existing B01 AH39 scope: one public producer and exactly three registered anonymous consumers. The final six canonical source files passed their recorded native gates. The global critical-dimension Theorem 1 remains OPEN. Publication itself is verified by separate actual post-CAS readbacks; a prepared packet or this native audit is not a post-publication receipt.

The compiled base is main 49493bf32840d0c663167144b54f886ea71cbeb4, tree 8ea179cf66ebe82615c7f11523b543ccbed0d24c. Original claims are Issue #1 comments 7448951142, 7449805655 and 7450803116; the new native-acceptance renewal is 7457888802. This package stays under CriticalEmbedding/NewBatch01/StressChartTransport/. It does not alter another owner's files, shared definitions, Lake configuration or manifest.

## Mathematical result and consumers

Fixed.lean proves CriticalEmbedding.NewBatch01.fixed_row_data_of_moving_stress_chart. Set J_p=j_p0^(-1)j_p and Bfix(p)=B(p) o J_p^(-1). If B and J are smooth on the specified open O containing p0, its five conclusions are the central row equality, smoothness of Bfix on O, the identity Bfix(p)(J_p q)=B(p)q, equality of the actual mixed-stress right kernels for every p and covector, and the central derivative formula

    DBfix(p0)[v]q = DB(p0)[v]q - B(p0)(DJ(p0)[v]q).

The statement retains four type universes and ten caller typeclasses; in particular it adds neither finite-dimensionality nor completeness for Y. The fixed-model S and tangent model V retain their registered assumptions. Its complete Lean type and actual standard-axiom list are preserved in public-query.log.

Consumer.lean (A1) uses the central surjectivity input and AH30 to construct the smooth kernel chart c and Riesz pencil family L, identifying its kernels with the original moving pencil. NativeConsumer.lean (A2) transports the given central corank and normal-surjectivity inputs into AH38 and transports the entire dependent proposition NativeOut along the equality of kernel-valued families. This preserves H, its corank-two subtype target, the marked point, Psi, the prescribed-metric Gram unit-covector family and the same-ball sublevel estimate for every specified Haar measure. SchurConsumer.lean (A3) consumes AH32 on the same c,L and retains the negative B0 DJ correction in the material derivative.

These are local results with the hypotheses visible in their registered statements. They do not supply an absolute dimension threshold, the actual global installation or convergence, or the final embedding for arbitrary closed manifolds and arbitrary prescribed metrics.

## Final source change and exact scope

The four final statement heads measure 1159, 1534, 4208 and 2721 bytes. A1's originally registered 1530-byte anonymous head gained four leading underscores on unused proof binders. Its quantified type is alpha-equivalent, and its premises and conclusion are unchanged. Obsolete leading UNCOMPILED status comments were removed from the four historical drafts. A2's only further source change replaces its unique final line by:

    have hfinal : NativeOut Km := Eq.mp (congrArg NativeOut hK) hfamily
    change NativeOut Km
    exact hfinal

The same hK, hfamily, Eq.mp and full motive remain; no premise, witness, import, resource option or quantifier was added or weakened. The two producers in A2 still occur once each. There is no fourth consumer or extra public wrapper. All.lean imports the public producer; Checks.lean imports All and the three anonymous consumers, and queries the public theorem.

## Actual final gates

All 17 final commands have native_exit_code=wrapper_exit_code=0, no control errors and unchanged recorded source/pin/artifact guards. The packs preserve exact argv, working directories, recorded Lean environment fields, clock observations, input maps, output identities and the complete combined stdout/stderr log for each native command. Eight direct mathematical source compilations use lean -j 1 -DwarningAsError=true and have empty raw logs.

| Gate | Actual seconds |
| --- | ---: |
| Fixed author | 5.590222317 |
| NativeConsumer author | 5.400412452 |
| Consumer author | 3.843462467 |
| SchurConsumer author | 17.707714495 |
| Fixed review | 3.296173174 |
| NativeConsumer review | 5.003998465 |
| Consumer review | 3.639887492 |
| SchurConsumer review | 17.113982273 |
| All author / Checks author | 1.808441633 / 1.733433364 |
| All review / Checks review | 1.653970086 / 1.871698695 |
| Fresh public query, review prefix | 1.553956952 |
| Fresh AH30/AH32/AH38 queries | 2.118278210 |
| Explicit joint Lake build | 40.810105530 |
| Default Lake build | 3.336121757 |
| Fresh public query, Lake prefix | 10.188550536 |

The explicit joint build completed 3234 jobs; the default build completed 2608. Their logs contain 164 and 7 existing module-interop warning lines respectively. These are not relabeled as warning-free strict builds. The default root imports Target and is not by itself validation of AH39; the explicit joint gate separately built the six new modules.

The two fresh full public queries are byte-identical, 2428 bytes. Actual #print axioms on the public theorem and each of the three named predecessors returned only propext, Classical.choice and Quot.sound. The six final canonical files contain no sorry, admit or custom axiom declaration. Anonymous examples were compiled as registered; no new named wrappers were introduced merely to query them.

## Independent prefixes and review

The author and review prefixes were each freshly seeded with the same 704 published dependency files and zero AH39 outputs. Every consumer's actual first-namespace import resolution was bound to its own newly generated Fixed object. The six author/review objects are pairwise byte-identical. The Lake objects are different: each is 104 bytes larger. output-identity-review.md records the observed package metadata difference without claiming equality of three artifact sets.

The independent reviewer read all 34 final receipts/logs, totaling 7082383 bytes, recalculated 115 distinct materialized source/control paths and 923 guarded artifact paths, checked ten resolved package HEADs against the manifest, and inspected the complete query outputs. independent-native-review.json is the literal 7929-byte PASS_AH39_NATIVE_AND_SOURCE vote. This is an independent review of two actual root-run compile streams, not a claim that the reviewer ran another compiler.

## Recovery, failures and limits

The original exec_command entry became usable again at 12:04:48 UTC. The prior workspace files were then absent. The official Lean 4.35.0 archive, SHA256 7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d, was verified and unpacked into this window's path. Actual Lean/Lake versions are 4.35.0 / 5.0.0-src+eb6cafb, with Lean commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc.

Private repository commit and complete tree objects were reconstructed and checked against their exact Git identities. Only needed source files were materialized; the remaining tracked entries are skip-worktree. This is not a full local checkout or all-repository source scan. Ten actual resolved HEADs match the manifest; globalEmbedding currently resolves a symbolic main HEAD to its pin, so no claim of ten detached HEADs is made. Guards cover the recorded project sources, controls, pinned worktrees and project/prefix olean families, not hashes of every transitive Mathlib artifact.

The v4 observation runner was admitted by actual Python AST inspection and four sequential FIFO/regular-file tests, with parent and all children exiting zero. Their original descriptor flags were unchanged. This admits the observer behavior only; it is not Lean proof evidence. The raw runner, fixtures, receipts and independent observer vote are retained.

Six preceding recovery commands are also preserved. restored-lake-env-01, restored-cache-01 and restored-dependencies-01 succeeded; the latter completed 3233 jobs in 437.753185868 seconds. restored-fixed-author-01 exited 1 because its fresh output parent directory was absent, and produced no Fixed object. After creating the directory under the shared lock, restored-fixed-author-02 compiled the same historical source successfully. The frozen Recovery03 diagnostic completed all 11 stage markers and ended with 756130 heartbeats remaining, but ten pure logging tactics triggered the strict unused-tactic linter: its actual native/wrapper result remains 1. It is not a successful production gate.

Old session 62332 remains UNKNOWN. This recovery did not recover its original log or exit status, does not establish physical-host continuity and does not retroactively classify that old command. The newly successful final gates use distinct labels and actual fresh receipts.

The GitHub account API limit interrupted uploads after 12:36 UTC; the same original connection successfully read main again after 13:03. No alternate account, bypass or new execution environment was used. The final sources were not called published during that interruption.

## Evidence format and continuing work

native-evidence.json and recovery-evidence.json are UTF-8 envelopes containing deterministic gzip/base64 of a lossless line-deduplicated UTF-8 file pack. Each raw member records its original relative path, byte count, SHA256, Git blob identity and ordered line indices; joining the referenced lines recovers every byte, including final newlines and empty logs. The encoding stores complete original receipts, not summaries or reconstructed expected outputs. EVIDENCE_INDEX.json lists the members. verify_evidence.py verifies all bytes and can display a chosen raw member without executing it. Readable copies of the complete public/dependency queries and joint/default/diagnostic logs accompany the packs.

The recovery pack also retains exact restored source bundles, source/prefix freezes, runner fixtures, orchestration scripts and historical draft bytes. The large complete Git metadata snapshot is identified separately in the manifest; its published commits/trees remain the authoritative source. It is not falsely described as included in a pack. Actual old post-CAS receipts for 49493bf are carried verbatim as previous-publication-root.json and previous-publication-independent.json.

input-reuse-map.md identifies the next geometric input checks and their existing owners. No generic smooth-chart wrapper, new claim or extra AH39 consumer is created here. The absolute dimension threshold, same actual globally installed map, all-order correction/convergence, embedding and exact prescribed metric of the original Theorem 1 remain outstanding. Completing this local release is not a stopping condition.
