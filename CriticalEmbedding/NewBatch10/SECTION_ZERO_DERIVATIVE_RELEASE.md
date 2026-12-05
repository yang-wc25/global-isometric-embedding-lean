# T14 release: the intrinsic derivative of a section at a zero

The single theorem `CriticalEmbedding.NewBatch10.sectionVerticalDerivativeAtZero_eq` passed the actual strict Lean check, independent observer and explicit Lake build in round 2 on 5 December 2026. It compares the two coordinate derivatives of the same differentiable section at the same zero after returning both to the original fiber. No connection or globally chosen frame is supplied as an input. [Producer](SectionZeroDerivative.lean) · [Independent consumer](SectionZeroDerivativeChecks.lean)

## Exact result and reusable boundary

For two genuine atlas trivializations `e` and `e'` containing `x`, the result is

~~~lean
(e.symmL 𝕜 x).comp
    (mvfderiv I (fun b ↦ (e (TotalSpace.mk' F b (s b))).2) x) =
  (e'.symmL 𝕜 x).comp
    (mvfderiv I (fun b ↦ (e' (TotalSpace.mk' F b (s b))).2) x)
~~~

The field is any `NontriviallyNormedField`; the source is charted and the supplied vector-bundle atlas is C¹. The section is required to be differentiable at this point and to satisfy `s x = 0`. Both maps have target `E x`, the actual fiber. The source model and model fiber are normed, while the actual fibers require only their topology, additive commutative monoid and module structures. There is no additional `IsManifold`, boundaryless, finite-dimensional, complete, metric, orientation or compactness hypothesis. The checked type prints all 17 typeclass binders and has no ellipsis. The single anonymous consumer proves that bijectivity of the two coordinate derivatives is equivalent, giving the chart independence needed for nondegenerate zeros. It adds no named declaration.

Reference L15–L21 retains the actual transverse section, relative orientation, finite zero set, homotopy and intersection-count producers. This theorem does not construct those objects or prove a local index. The unrestricted prescribed-metric embedding theorem remains open. [Scope and dependency plan](SectionZeroDerivativePlan.md) · [Original Reference leaves](../Reference/LEAF_OBLIGATIONS.md)

## Registration and exact sources

The claim is [Issue comment 7446739119](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7446739119). Before either Lean file existed, the 9960-byte plan prefix was frozen with Git blob `083966bb2fd84bc4591e0c0b60cb0cb9851b6549`. The root and the same three direct workers independently checked the complete signature and ownership. The two pre-registration wording corrections concerned L24 ownership and the coordinate convention in a boundary example; the Lean header was unchanged. The registration main was `228db5b7bac1a11cc653fa677eb3756f5f41fd6e`, after 458 comments and 1886 exact external source/control matches. The full posted claim was read back and matched verbatim.

| File | Verified Git blob |
| --- | --- |
| `SectionZeroDerivative.lean` | `7fb2a520115f6e639464caeda1707d614b0155ca` |
| `SectionZeroDerivativeChecks.lean` | `2f60717ed122fc122f8ee0038968694e21e47a9c` |
| `verify_section_zero_derivative.py` | `a46688b33f50a8265b86638e4ee661107a7c4762` |
| Registered plan including its later registration appendix | `487d1f92b8f7697c17a5d97e9e955a87cd15dd2f` |

The pinned direct Mathlib entry, `Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable`, has source blob `6ebd345b1c7c178610256fda863ec6448dead6cf`. The project keeps Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and GlobalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`; no dependency configuration was changed.

## Actual verification and retained failure

Round 2 acquired the shared compiler lock at 22:33:23.268716 UTC and finished at 22:33:53.182865 UTC. The root alone ran the four commands, with `LEAN_NUM_THREADS=1`. Both native elaborations used `-j 1 -DwarningAsError=true`.

| Gate | Actual result |
| --- | --- |
| Pinned Mathlib prerequisite | Exit 0; 2504 jobs; 5.550 seconds |
| Strict producer | Exit 0; 10.267 seconds; zero warnings |
| Strict observer with one full type, one native axiom query and one anonymous consumer | Exit 0; 4.551 seconds; zero warnings |
| Explicit new observer plus unchanged public root | Exit 0; 2610 jobs; 9.532 seconds |

The actual public theorem's native axiom closure is exactly `[propext, Classical.choice, Quot.sound]`. All seven project/control inputs, all three verification files and the pinned Mathlib entry retained their hashes. Both source snapshots and the runner snapshot match the executed files. These are cached dependency builds, not a clean rebuild of the repository. The final Lake log retains seven existing module-system warnings; the prerequisite and strict logs have none. [Successful raw evidence](verification/section-zero-derivative-2026-12-05/round-2/receipt.json)

Round 1 passed the 2504-job prerequisite build and failed only the producer's rewrite of the CLM evaluation derivative: the expanded function and composed-function forms did not match the rewrite pattern. No observer or final Lake command ran in that attempt. The error-recovery `sorryAx` printed there is not accepted proof evidence. Round 2 replaces only that local rewrite with an explicit simplification of the theorem being applied. The complete signature, other proof steps and observer remain unchanged. The failed receipt, raw output and original source snapshots remain archived. [First attempt](verification/section-zero-derivative-2026-12-05/round-1/receipt.json)

T14 adds one public theorem and no definition. Including this separately verified scope, the checked B10 inventory is 94 distinct names: 77 theorems, including four earlier named checks, and 17 definitions. The historical I1 joint-import receipt remains scoped to its original 91 names; neither it nor the older aggregates is silently expanded. Publication and complete readback must be recorded separately from the compiler result.
