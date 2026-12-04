# Critical dimension Lean project

**Phase 1 only.** The coordinator must freeze the checked DAG, toolchain/manifest, reusable signatures and interfaces before workers begin proof integration. Assignments below are proposed reservations, not confirmed windows or claims. There are no ChatPro schedules or automated wake-ups.

1. `CriticalEmbedding/Foundations/`, TeX lines 20–41.
2. `CriticalEmbedding/Reference/`, TeX lines 42–346.
3. `CriticalEmbedding/Incidence/`, TeX lines 347–841.
4. `CriticalEmbedding/Coefficients/`, TeX lines 842–1478.
5. `CriticalEmbedding/Stress/`, TeX lines 1479–1563.
6. `CriticalEmbedding/SignedPencils/`, TeX lines 1564–1967.
7. `CriticalEmbedding/Installation/`, TeX lines 1968–2507.
8. `CriticalEmbedding/Correction/`, TeX lines 2508–3291.
9. `CriticalEmbedding/Convergence/`, TeX lines 3292–3718.
10. `CriticalEmbedding/Endpoint/`, TeX lines 3719–3723.

Each ChatPro lead starts exactly three direct gpt-6.2-astra ultra agents: reuse/interfaces, proof, independent review; no descendants. Use one shared claim Issue and this plan. No contributor edits another owner’s path; shared definitions and Lake configuration need coordinator review. Before publishing, compare the actual current main and claims, base the commit on current HEAD, apply a non-force update with expected SHA, and read back commit/files. On a moved HEAD, rebase/rebuild before retrying. Avoid duplicate claims. Keep private assets private; record revision, declaration, license, imports and exact build before adopting any asset. If a premise is missing in the manuscript, label the first failing implication and propose a precise repair; do not formalize a weakened statement as Theorem 1.

**Release gate:** whole `lake build`, independent compile of the public theorem entry point, `#print axioms` on the *proved theorem* (only standard Lean axioms are allowed), no `sorry`, `admit`, custom axiom or external lemma disguised as an unchecked typeclass. Confirm universe/generic dimension, no assumption of parallelizability, orientation or connectedness, exact `s_n`, and the same smooth map for metric and embedding. A build of a proposition definition alone does not meet this gate. Save exact commands, exit status, toolchain, commit and log.
