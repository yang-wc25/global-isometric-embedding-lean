# R6 consumer: the same complex pivot chart is real smooth

This adds one anonymous consumer to the existing R6 dependency chain. The exclusive future source path is `CriticalEmbedding/ThirdBatch01/AnalyticPivotRealChecks.lean`. It introduces no public declaration, no alternate chart, and no new geometry or dimension theorem. The existing R6 producer and its two complex boundary consumers remain unchanged. The original Coefficients and Stress owners retain their chart covers, projective witnesses, dimension estimates, actual jets and common elections.

## Frozen complete file header

The complete header is 1727 UTF-8 bytes, with SHA-256 `e9d9a780bbb8eb94bf11af714369a2dd9038c359d9ede69234ff1f13a1af5e29`. It specializes R6 to complex scalars, changes its two regularity conclusions to real smoothness, and preserves the same source, target, coordinate formulas and every exact-rank cutoff identity. At this stage the header has no proof body.

```lean
module

import CriticalEmbedding.ThirdBatch01.MovingRegisterAnalyticPivot
import Mathlib.Analysis.Calculus.ContDiff.Defs

open CriticalEmbedding.ThirdBatch01 Matrix Set
open scoped ContDiff Matrix.Norms.Frobenius

example {M N : Type*}
    [Fintype M] [Fintype N] [DecidableEq M] {r : ℕ}
    (i : Fin r ↪ M) (j : Fin r ↪ N) :
    let Aspace := Matrix M N ℂ
    let S := selfAdjointMatricesSubmodule (1 : Matrix M M ℂ)
    let T := selfAdjointMatricesSubmodule (1 : Matrix (Fin r) (Fin r) ℂ)
    let E := (1 : Matrix M M ℂ).submatrix (Equiv.refl M) i
    let Z := LinearMap.ker ((registerFormPullback E).domRestrict S)
    let C := fun A : Aspace => A.submatrix id j
    let L := fun A : Aspace => (A.submatrix i j)⁻¹ * E.transpose
    let U := {x : Aspace × S | (x.1.submatrix i j).det ≠ 0}
    let V := {w : Aspace × Z × T | (w.1.submatrix i j).det ≠ 0}
    ∃ e : OpenPartialHomeomorph (Aspace × S) (Aspace × Z × T),
      e.source = U ∧ e.target = V ∧
      ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ x : Aspace × S,
        (e x).1 = x.1 ∧
        ((e x).2.1.val : Matrix M M ℂ) =
          x.2.val - registerFormPullback E.transpose (registerFormPullback E x.2.val) ∧
        (e x).2.2.val = registerFormPullback (C x.1) x.2.val) ∧
      (∀ w ∈ V,
        (e.symm w).1 = w.1 ∧
        (e.symm w).2.val = w.2.1.val.val +
          registerFormPullback (L w.1)
            (w.2.2.val - registerFormPullback (C w.1) w.2.1.val.val)) ∧
      ∀ k : ℕ, e '' {x : Aspace × S | x ∈ U ∧ x.1.rank = r ∧
        (registerFormPullback x.1 x.2.val).rank ≤ k} =
        {w : Aspace × Z × T | w ∈ V ∧ w.1.rank = r ∧ w.2.2.val.rank ≤ k}
```

## Exact dependencies and proof steps

The proposed anonymous consumer takes arbitrary finite matrix labels and fixed pivot embeddings. Its source and target use the original complex symmetric submodules and the original nested kernel with the Frobenius norm. The calculus uses real scalars on those same spaces. The complete header is frozen above.

| Step | Inputs | Output |
| --- | --- | --- |
| 1. Specialize R6 once | `registerRestrictionAnalyticPivotChart` at `𝕜 := ℂ`, with the given `i` and `j` | One `e`, both set equalities, the two complex analyticity hypotheses, both coordinate formulas, and the image equality for every `k` |
| 2. Restrict scalars | Both complex hypotheses from step 1 and `AnalyticOnNhd.restrictScalars` with `𝕜 := ℝ` | The same forward function is real analytic on `Set.univ`. The same inverse is real analytic on `V`. |
| 3. Read the open target | `e.target = V` from step 1 | Transport the inverse hypothesis from `V` to `e.target`. The open set `e.open_target` supplies `UniqueDiffOn ℝ e.target`. |
| 4. Obtain real smoothness | Both real analytic hypotheses and step 3 | `AnalyticOnNhd.contDiff` gives `ContDiff ℝ ∞ e`. `AnalyticOnNhd.contDiffOn` gives `ContDiffOn ℝ ∞ e.symm e.target`. |
| 5. Reassemble the witness | The very same `e` and the readouts and rank equality from step 1 | The forward readouts hold globally, the inverse formula holds on `V`, and both original exact-rank cutoff sets are preserved for all `k`. |

The scalar restriction must elaborate `NormedSpace ℝ` and `IsScalarTower ℝ ℂ` on `Aspace`, `S`, `T`, `Z` and both product spaces. Mathlib provides `Matrix.frobeniusNormedSpace`, the entrywise scalar tower for matrices, `Submodule.normedSpace`, `Submodule.isScalarTower` and the product instances. The nested kernel uses the submodule instances first on `S` and then on `Z`. The extra calculus import in the candidate header is `Mathlib.Analysis.Calculus.ContDiff.Defs`.

The acceptance check is native elaboration of this one anonymous example at arbitrary `M`, `N` and `r`. The two complex examples at fixed small matrix sizes in `AnalyticPivotChecks.lean` exercise different inputs. Stage one supplies the header and these dependency edges. The proof body and its native result are pending.

## Scope, reuse and acceptance

The underlying spaces remain complex matrices, their complex symmetric submodules, and the same nested complex kernel. Only the scalar field of calculus is restricted to the reals. This does not assert that the chart has become a chart on real-valued matrices or on the real locus of a complex projected incidence set. It does not halve real dimension, construct a projectivization, or provide a new parameter election.

The exact Mathlib pin is `56a005855ea17e0b0958f73ec801ae140b0a1679`. The required analytic scalar restriction is already in `Analysis/Analytic/Constructions.lean`. Both analytic-to-smooth implications are in `Analysis/Calculus/ContDiff/Defs.lean`; `ContDiff` supplies the infinity notation scope. Existing matrix, submodule and product scalar towers are used directly. No copied analytic proof or generic wrapper is proposed.

The existing complex R6 consumers check an empty pivot and ordinary transpose at a complex one-by-one matrix. They do not request the real normed-space and scalar-tower instances for the nested kernel or the inverse smoothness on `e.target`. The first failed R6 attempt had an algebraic/normed parent-instance mismatch, so this additional consumer checks a concrete integration risk. The earlier `MovingRegisterHandoff.md` describes these APIs but explicitly does not claim a compiled consumer.

Registration, immutable plan publication and independent full readback precede the proof body. The body is implemented only after the existing R6 producer and complex consumers have an actual native result. It will invoke R6 once and reuse that same witness throughout. Acceptance requires an actual Lake build of this explicit consumer, with its unchanged full source and actual output retained; existing R6 full-type and axiom checks remain part of the release evidence. The current shared native command remains unchanged. No extra native queue, branch, team or scheduled task is created. Theorem 1 remains open.

## Implementation sequencing update after the plan readback

The root and independent reviewer fetched the complete plan at `bd96b4002e9908c6f53c4d659eb5de3fd60c1cb7` and verified the identical 1727-byte header. To use the shared-lock wait productively, the candidate proof may now be drafted and reviewed in the intake directory before the queued R6 command finishes. This updates the earlier implementation timing sentence for an intake candidate only. The canonical sources and submitted native command remain frozen. Promotion of the new consumer into the canonical tree waits for that command to finish, and its actual validation requires its R6 dependency. The complete mathematical header, one-witness proof graph and acceptance criteria remain unchanged. An uncompiled candidate is recorded as such.

## Native acceptance of the real smoothness check

Build 05 rejected the 2194-byte consumer at line 46 when instance search for `e.open_target.uniqueDiffOn` failed to find `ContinuousSMul ℝ` on the nested product. The accepted 2444-byte file preserves the complete 1727-byte header. Its proof body supplies the open-set argument through a local helper on abstract real normed spaces with `Type _`, then applies it to the same inverse and its open target.

Build 07 accepted that anonymous example with exit code 0 in 25.475 seconds (2562 jobs). All 24 source digests matched at start and finish, and the log contains no warnings or errors. For the same chart `e`, Lean checked `ContDiff ℝ ∞ e` and `ContDiffOn ℝ ∞ e.symm e.target`, both coordinate formulas, and the exact image equality for every rank cutoff `k`. The accepted source has SHA-256 `d004fbbde93d13cdf03b7a115650fd2780aed9ed0607f169ea20332512bad7cb`. The release record in `verification/analytic-pivot-native-records.json` carries the full 953-byte build log with SHA-256 `4212a1bb95a9cde0188ec78f13f3e0d70c60a90799eefcec825182282b41746e`.
