# Third batch 08: a bounded Diophantine bad set

This is the complementary arithmetic input to existing Correction node Q02.03, at fixed manuscript lines 2846–2851. It is not a replacement for the root dependency graph, the physical ratio pushforward, or the sampling construction. The root graph and public endpoint remain unfrozen.

## Source and ownership

- Intake main: d168aac74c00c613596481203a011b8d9bff09c8, complete 12137-entry tree.
- Manuscript: global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d; TeX blob c823daa54a9eac94ac2c2fc5926082c84ab415ab.
- Registration: https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7460520651 .
- Only CriticalEmbedding/ThirdBatch08/ is owned by this new window. Correction/, NewBatch08/, and all other existing owners remain untouched.
- Exactly three direct gpt-6.2-astra ultra agents: reuse, proof, audit. No descendants, branches, schedules, or automated wakeups.
- The initial 601 comments and four later third-batch registrations were checked. AGENTS.md and claims/ do not exist in the intake tree.

## Frozen public signatures

Namespace: CriticalEmbedding.ThirdBatch08. The names below describe the real bad set; no successful sample or numerical conclusion is a premise. They are signatures in this document, not declarations with missing proof bodies.

```lean
def boundedRatioBadSet (R : ℕ) (ε : ℝ) : Set ℝ :=
  Set.Icc (-(R : ℝ)) (R : ℝ) ∩
    {r | ∃ j : ℕ, 0 < j ∧ ∃ i : ℤ,
      |(j : ℝ) * r - (i : ℝ)| < ε / (j : ℝ)^2}

theorem measurableSet_boundedRatioBadSet (R : ℕ) (ε : ℝ) :
    MeasurableSet (boundedRatioBadSet R ε)

theorem volume_boundedRatioBadSet_le (R : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    volume (boundedRatioBadSet R ε) ≤
      ENNReal.ofReal (4 * (2 * (R : ℝ) + 3) * ε)
```

A consumer on a genuine measure space can combine this exact set with a stated inequality `μ.map r ≤ K • volume`. This does not manufacture the actual geometric pushforward or its scale exponent. Passing from this bounded event to the full bad event additionally requires the actual ratio to lie in the window almost everywhere.

## Refinement of Q02.03

| Local obligation | Input | Output |
| --- | --- | --- |
| T8-A.1 | Real continuity; countable unions | Borel measurability of the exact bad set for all real ε |
| T8-A.2 | Window membership, j≥1, ε≤1 | Every offending integer lies in [−(R+1)j,(R+1)j] |
| T8-A.3 | T8-A.2; integer interval cardinality; real interval volume | Denominator-j contribution at most 2(2R+3)ε/j² |
| T8-A.4 | Existing Mathlib sum_Ioo_inv_sq_le with k=0 | Uniform finite reciprocal-square sum bound 2 |
| T8-A.5 | T8-A.3–4; countable measure monotone convergence | The displayed volume bound |
| Consumer | T8-A.1/5; the actual pushed-forward measure domination | Probability of this same bounded failure event |

The finite numerator menu is an overestimate, so overlapping intervals are handled by subadditivity. The proof includes negative numerators and every positive denominator. For ε=0 the set is empty; for R=0 it is a subset of a null singleton. The strict inequality is the failure of the manuscript's nonstrict lower floor.

For j≥1, |i|≤jR+1≤(R+1)j. There are at most (2R+3)j such integers. Each real interval has length 2ε/j³. Summing gives 2(2R+3)ε times a reciprocal-square sum bounded by 2. The alternative elementary inequality j⁻²≤2(j⁻¹−(j+1)⁻¹) verifies the constant independently; the implementation should reuse the pinned Mathlib bound instead of duplicating it.

## Reuse and remaining mathematical obligations

The existing lakefile already pins Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 and globalEmbedding 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b on Lean 4.35.0. No package is added. Mathlib supplies Real.volume_Ioo, Int.card_Icc_of_le, sum_Ioo_inv_sq_le, countable/finite subadditivity, and the map-measure APIs. Prior JanetCartan, parallelizable, and sphere-eversion evidence remains governed by root REUSE.md; no endpoint or source from those projects is substituted.

B06's quadratic irrational is a single fixed Diophantine point, B07's density adapters require actual density data, and B03's finite local lemma requires marginal probabilities. None proves this real-line bound. Original Correction Q02.03 retains ratio transversality, the contracted-domain transverse volume, and the actual pushforward estimate C_P h^(−σ). Q02.05 retains the actual graph, coordinate events, and one joint draw for both widths.

## Verification and publication gates

Only the local signatures and refinement above are frozen; no shared interface is frozen by this packet. Implement DiophantineBadSet.lean and IndependentChecks.lean after this record. Verify the exact frozen heads, meaningful boundary/measure consumers, strict native Lean, explicit Lake targets and the root target, and actual #print axioms. Retain every attempted command and its observed exit status. No sorry, admit, custom axiom, or unchecked typeclass may enter.

At phase-one publication, there are zero production Lean files and zero theorem compilations in this window. A successfully queried Lean version is not a proof build. The full Theorem 1 remains open. Publication is through the latest main, expected_sha and force=false, with immutable full readback. Work continues after each auxiliary result.

