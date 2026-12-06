# R6.F family check on an open parameter domain

Issue #1 comment 7465702482 registers one anonymous consumer of the existing R6 chart. The intended file is `CriticalEmbedding/ThirdBatch01/AnalyticPivotFamilyChecks.lean`. The accepted producer and real smoothness check are in commit `0d15805485ff565dbad158b764bee1d405d503a8`. The issue review through comment 7465663199 covered 891 comments before registration. This plan precedes the proof. Completed native checks for R6.F at registration total zero.

## Application to a C04 material chart

In manuscript lines 1322–1335 the matrix being restricted depends on the basic data. A marked material point and its auxiliary parameters may have joint coordinates only on an open domain. For example, `CriticalEmbedding.Coefficients.Continuation.contDiffOn_affineGlobalChartJets` in `Coefficients/Continuation/AffineGlobalJetFamily.lean` proves smoothness on `univ ×ˢ U` for the chosen material chart `U`. That source was fully read at `d7e43854f46adb41acd43ab09fa7796da2901e01`, blob `d7084685f34e275f2b420ab9b7d16e5aad1feedc`; it is an application reference, not an import of this consumer. An actual register read from such a family can use this check once its owner supplies its matrix readout and proves `ContDiffOn ℝ ∞ A O`. The values of the total Lean function `A` outside `O` are available for evaluating the forward formula. All regularity and inverse assertions use the domains in the statement.

Here a single parameter `p` carries all the chosen basic data. Both directions retain that `p` even when other parameters have the same matrix value. The two selected index embeddings remain fixed. The fiber variable is an ordinary symmetric complex matrix, with real differentiation on the host. The host may be infinite dimensional or incomplete. The formula uses ordinary transpose throughout.

## Frozen anonymous consumer header

The following complete header has 1863 UTF-8 bytes, Git blob `80812296fff0737f9aa9bd7b9220110d1731b8b4` and SHA-256 `e44d52a531e5d2d9ffa008d41429e831b8986695dc57290368f6bb5de777172a`. The final newline belongs to the header.

```lean
module

import CriticalEmbedding.ThirdBatch01.MovingRegisterAnalyticPivot
import Mathlib.Analysis.Calculus.ContDiff.Comp

open CriticalEmbedding.ThirdBatch01 Matrix Set
open scoped ContDiff Matrix.Norms.Frobenius

example {P M N : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Fintype M] [Fintype N] [DecidableEq M] {r : ℕ}
    (i : Fin r ↪ M) (j : Fin r ↪ N)
    (O : Set P) (hO : IsOpen O)
    (A : P → Matrix M N ℂ) (hA : ContDiffOn ℝ ∞ A O) :
    let S := selfAdjointMatricesSubmodule (1 : Matrix M M ℂ)
    let T := selfAdjointMatricesSubmodule (1 : Matrix (Fin r) (Fin r) ℂ)
    let E := (1 : Matrix M M ℂ).submatrix (Equiv.refl M) i
    let Z := LinearMap.ker ((registerFormPullback E).domRestrict S)
    let C := fun p : P => (A p).submatrix id j
    let L := fun p : P => ((A p).submatrix i j)⁻¹ * E.transpose
    let U := {x : P × S | x.1 ∈ O ∧ ((A x.1).submatrix i j).det ≠ 0}
    let V := {w : P × Z × T | w.1 ∈ O ∧ ((A w.1).submatrix i j).det ≠ 0}
    ∃ e : OpenPartialHomeomorph (P × S) (P × Z × T),
      e.source = U ∧ e.target = V ∧
      ContDiffOn ℝ ∞ e (O ×ˢ univ) ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ x : P × S,
        (e x).1 = x.1 ∧
        ((e x).2.1.val : Matrix M M ℂ) =
          x.2.val - registerFormPullback E.transpose (registerFormPullback E x.2.val) ∧
        (e x).2.2.val = registerFormPullback (C x.1) x.2.val) ∧
      (∀ w ∈ V,
        (e.symm w).1 = w.1 ∧
        (e.symm w).2.val = w.2.1.val.val +
          registerFormPullback (L w.1)
            (w.2.2.val - registerFormPullback (C w.1) w.2.1.val.val)) ∧
      ∀ k : ℕ, e '' {x : P × S | x ∈ U ∧ (A x.1).rank = r ∧
        (registerFormPullback (A x.1) x.2.val).rank ≤ k} =
        {w : P × Z × T | w ∈ V ∧ (A w.1).rank = r ∧ w.2.2.val.rank ≤ k}
```

## Dependencies and five proof obligations

| Obligation | Reuse and mathematical output |
| --- | --- |
| 1. Real regularity of the original chart | Take one witness from `registerRestrictionAnalyticPivotChart (𝕜 := ℂ) i j`. Follow the accepted `AnalyticPivotRealChecks.lean` argument with `AnalyticOnNhd.restrictScalars`, `AnalyticOnNhd.contDiff`, and `AnalyticOnNhd.contDiffOn` on the open target using `IsOpen.uniqueDiffOn`. This supplies global real smoothness of that matrix chart and inverse smoothness on its target. |
| 2. Open pivot domain on the host | For each fiber type define the evaluation of the base register by `(p,v) ↦ (A p,v)`. On `O ×ˢ univ` it is smooth by `ContDiffOn.comp` and `ContDiffOn.prodMk`. Apply `ContinuousOn.isOpen_inter_preimage` to its continuity on that open set and the relevant matrix-chart source or target. This yields exactly `U` or `V`, including empty domains. |
| 3. Inverse maps over the same parameter | Use `(p,Q) ↦ (p,(e (A p,Q)).2)` and `(p,v) ↦ (p,(e.symm (A p,v)).2)`, where `e` is the original R6 witness. Its global forward base identity and its inverse base identity on the target identify both lifted compositions with `e.left_inv` and `e.right_inv` on the named sets. Its coordinate identities yield the two displayed formulas, including the inverse correction by the readout of `z`. |
| 4. Smoothness of the family chart | Pair the parameter projection with the evaluated forward fiber on `O ×ˢ univ`. For the inverse use `ContDiffOn.comp` on `V`; evaluation maps this exact set to the original target by pivot membership. Product and projection smoothness give the required forward and inverse regularity, and their restrictions supply the continuity fields of the open partial homeomorphism. |
| 5. Two directions for every rank cutoff | Consume the original R6 image equality for the same `k`. In the forward direction apply it to `(A p,Q)`. In the reverse direction a target at `p` gives an original-chart witness `(a,Q)` whose image is `(A p,w)`. The original forward base identity implies `a = A p`, so `(p,Q)` is the family witness. This preserves both exact-rank premises and the same `p`, without separately rebuilding the rank comparison or assuming that `A` is injective. |

The dependency order is 1 → 2, then 1 and 2 → 3 and 4, then 3 and the original R6 image equality → 5. The determinant alone suffices for the chart inverses. Exact rank enters obligation 5.

## Held constraints and existing owners

If an original held predicate is `W p Q`, its transformed test on the target is `W p (z + p_L(D − p_C(z)))`, with `p_H(Q) = Hᵀ Q H` and all matrices taken at the same `p`. A prescribed family `Q(p)` traces a graph in these coordinates. Fiber freedom, transversality and codimension after imposing that graph or the held equations require the actual C04 data. The original owners retain the material register and its joint regularity proof, held equations and nonzero stress, real-locus and rank-stratum dimension bounds, countable covers, and the common raw parameter choice.

Fixed Mathlib `Bundle.Trivialization.pullback` in `Topology/FiberBundle/Constructions.lean` already constructs the topological pullback of a supplied bundle trivialization by a continuous bundled map. Its source is a bundle total space. R6.F checks the two concrete ordinary-product coordinate maps, local smoothness and the actual pullback-rank threshold along a map given smooth only on `O`. B01’s `submersionPredicateChart` handles a predicate chart and `analyticAt_submersionPredicate_host` checks a real analytic model on its host. NewBatch05 UT11 and UT20 handle smoothness of material lifts and comparisons of actual pulled-back bundle kernels. R6.F calls the published matrix chart and introduces zero public mathematical declarations.

## Targeted native verification after phase one

The first gate is one invocation of `lake build CriticalEmbedding.ThirdBatch01.AnalyticPivotFamilyChecks` against the pinned project. The second gate is a pure Lean query in `CriticalEmbedding/ThirdBatch01/verification/AnalyticPivotFamilySignatureQuery.lean`, run with `lake env lean` on that path. Derive the query from the actual accepted candidate file by changing only the declaration introducer from anonymous `example` to a privately named theorem and appending its full-type `#check` and `#print axioms` commands. Record identical theorem binders and proof-body bytes before running the query. A private name makes Lean’s axiom report refer to the checked family proof itself. The earlier R6 axiom report concerns the matrix chart.

Retain the source and query hashes, pinned inputs, actual commands, exit statuses, complete outputs and the printed private proof’s dependencies. Run both gates on the root’s existing serialized native lane; the Lake target follows only its declared import closure. These gates concern this anonymous check. The original Theorem 1 assembly still requires the concrete C04 and endpoint inputs.

## Execution and acceptance after environment restoration

The two planned gates are complete for the unchanged frozen header. `analytic-family-lease-02-build-02` ran `lake build CriticalEmbedding.ThirdBatch01.AnalyticPivotFamilyChecks` and actually exited 0; `analytic-family-lease-02-query-01` ran the planned `lake env lean -j1` query and actually exited 0. The original 6605-byte candidate failed once in the recovery build at the last `congrArg Prod.snd`: its product source was inferred as the host product. The only repair explicitly fixes that projection's source to `Matrix M N ℂ × Z × T`. The final 6646-byte canonical source still starts with all 1863 frozen header bytes.

The supplied accepted-source digest for the existing query generator came from the actual successful build receipt. The generator was then run for the first time, producing the 6932-byte private query. Reversing its one declaration rename and removing its 253-byte trailer recovers the entire canonical source. The 1641-byte telescope/conclusion and 4783-byte proof body are identical. Actual output is a readable full type with zero ellipses and exactly `[propext, Classical.choice, Quot.sound]`.

The first recovery failure, both successful commands, all 76 source entries across the three immutable snapshots, original and recovery runners, source guards and package pins are preserved in [the native archive](verification/analytic-family-native-records.json). [The release manifest](verification/analytic-family-release-manifest.json) distinguishes these results from the original `analytic-family-lease-01`, whose historical outcome remains UNKNOWN. That old waiting receipt was not rewritten. The recovery used the same lock, checked the predecessor evidence again after acquisition, and explicitly released it after the final input guard. There were no extra default, All or unrelated kernel reruns for this consumer. This is acceptance of the single R6.F anonymous consumer; Theorem 1 is still open.
