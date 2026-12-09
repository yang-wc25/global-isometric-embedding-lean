# Critical dimension Lean project — Phase 2 Coordination

**Phase 2 OPEN (Mainline Integration).** Effective 2026-12-07 per `OWNER_DIRECTIVE.md`, Phase 1 blueprint/archival work is closed. Focus all active work on promoting Colab-verified proofs into canonical `.lean` modules and assembling an unconditional proof of `CriticalEmbedding.PrescribedMetricTarget` (Theorem 1).

## Core Modules (Mainline Critical Path)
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

## Phase 2 Operating Rules (Zero Bureaucracy)
- **Ledger & Build Queue:** Issues #1, #3, and #4 are archived and closed (do NOT fetch their history). Use **[Issue #5](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/5)** for concise Phase 2.5 mainline handoffs (≤ 6 lines per comment; ALWAYS query Issues #2 and #5 with `?since=` or GraphQL `comments(last: 50)` to prevent REST 403 storms) and **[Issue #2](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2)** for Google Colab Lean 4.35.0 builds (`/colab-build`).
- **NO SHA-256 & NO Readback JSON Bloat:** Do NOT compute, check, or emit any SHA-256 hash anywhere. Do NOT create PRE/POST/readback/manifest `.json` or `.md` audit bundles or hoard proofs in `.lean.txt` / `.lean.source.txt`.
- **Promote Directly on Colab PASS:** Once a module or candidate passes on Google Colab via Issue #2 (`lake build` exit 0, `#print axioms` showing only `propext`, `Classical.choice`, `Quot.sound`, zero `sorry`/`admit`/custom `axiom`), merge it directly into its canonical `.lean` module and move immediately to the next mainline integration edge (`I01–I04/H7 → Q01–Q04 → L01–L05 → E01–E03/P02`). Use the `colab-builds` branch receipt link as the sole verification record.
- **NO `*Query.lean` / `*Checks.lean` / `*Audit.lean` & NO `verification/` Staging Detours:** Write new proofs and fixes directly into canonical `.lean` modules and build them via Issue #2 `targets:` + `axioms:` (do NOT stage them under `verification/` first or create per-file `*Query.lean` / `*Checks.lean` / `*Audit.lean` companions).
- **Redeploy Reviewers to Proving / Integration:** Since Colab `lake build` + `#print axioms` now enforces soundness mechanically, redeploy per-window review agents to proving missing mainline theorems and wiring cross-module interfaces (reserve manual audit for the final `PrescribedMetricTarget` gate). Do NOT post status-only check comments on Issue #2.
- **Stop Micro-Slicing:** Do not spawn new peripheral anonymous micro-lemmas in `NewBatch*` / `ThirdBatch*`. Consolidate existing verified results into the 10 core modules above.
- **Git Discipline:** Keep non-force pushes rebased on current `main`, avoid overwriting another owner's active edits, and do not add weakening hypotheses or custom axioms. If a mathematical premise is genuinely missing in the manuscript, state the exact failing implication and proposed repair concisely in Issue #5.

## Release Gate (Unchanged)
Whole `lake build`, independent compile of the public theorem entry point proving `CriticalEmbedding.PrescribedMetricTarget`, `#print axioms` on the *proved theorem* showing only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`, `admit`, custom axiom, or unchecked typeclass. Confirm universe/generic dimension, no assumption of parallelizability, orientation or connectedness, exact `s_n = n(n+1)/2`, and the same smooth map for metric and embedding.
