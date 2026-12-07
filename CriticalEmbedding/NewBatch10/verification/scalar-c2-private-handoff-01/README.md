# Finite C2 scalar critical image: private source handoff

**UNCOMPILED.** This package preserves complete private proof candidates and their exact source reviews. It adds no canonical Lean file, public declaration, new claim, executed query or accepted theorem.

The final source contract is:

```lean
private theorem plane_scalar_critical_endpoint {E : Type*}
    [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
    (hdim : Module.finrank Real E = 2) {s : Set E} {f : E -> (Fin 1 -> Real)}
    (hf : forall x, s x -> ContDiffAt Real 2 f x)
    (hcrit : forall x, s x -> fderiv Real f x = 0) :
    volume (Set.image f s) = 0
```

The same map f and original target volume occur throughout. The source may carry any real norm. The subset may be empty or nonmeasurable. Ambient pointwise C2 is essential; replacing it by smoothness only within the critical subset is not permitted.

## Content and revision

| File | Role |
|---|---|
| Nonflat-01.lean.txt | Original two-private-theorem draft; two known explicit-ring argument omissions remain visible. |
| Nonflat-02.lean.txt | Both calls now read Module.finrank_fin_fun Real. All other bytes and both declaration heads are unchanged. |
| ScalarCritical-01.lean.txt | Original exact assembly, preserved with the same two defects. |
| ScalarCritical-02.lean.txt | Four twice-flat lemmas, two nonflat lemmas, and their same-map union; seven private declarations. |
| ScalarCriticalAudit-02.lean.txt | The same seven proofs with seven complete-signature requests and seven individual axiom requests. |
| AuthorHandoff.md | Seven-node dependency order, local chart and measure reasoning, and the exact instantiation of the preceding open-domain contract. |
| dependency-increment.json | Four-module source increment, exact pins and all twenty ordered import edges to the new or previously inventoried sources. |

The complete 7,807-byte twice-flat candidate from commit 81ce55f846916a89a064fc4bdc0a5c3a1af677c4 is retained as one contiguous unchanged substring of each combined candidate. The nonflat branch fixes the second Hessian direction, uses one implicit chart and its C1 inverse, and invokes the equal-dimensional Jacobian theorem on an endomorphism of the original scalar line. The final private lemma splits the original subset by its actual Hessian being zero or nonzero and uses a finite union of outer-null images.

Both original change-request tickets and all revised source-review tickets are preserved. Source reconstruction is reversible and checked in V8. No Python or Lean parser has processed these files in this round. These facts do not assert that elaboration succeeds.

## Scope and ownership

This is a concrete private source handoff for the existing C2NonflatSardHandoff. The original owner retains positive-rank slicing, the local-chart implementation and complete Sard assembly. Prior coordination comments [7464889078](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7464889078), [7465563191](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7465563191) and [7468912345](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7468912345) remain authoritative. This package does not register a competing public producer or transfer those nodes. The private helpers provide concrete proof material to that handoff.

No existing source, claim, frozen validation input, Lake configuration, root control or other owner's path is changed. The earlier uncompiled T29 and S1 scopes and the 107 historically accepted B10 public names remain separate.

## Dependencies and validation boundary

The eight direct imports of the nonflat draft consist of six sources in the old 2,813-module T29 inventory and two additional roots. Following only the new roots reaches four additional modules in total, 44,718 source bytes. Their twenty direct edges have been checked against complete pinned source headers; eighteen edges terminate in the old source inventory and two in the increment. The union of the old inventory and this increment has 2,817 modules. That number is not asserted to be the minimal closure of this candidate, and it says nothing about current physical compiled artifacts.

Mathlib stays pinned to 56a005855ea17e0b0958f73ec801ae140b0a1679 and globalEmbedding to 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b. Existing Lake dependencies already name those repositories; no dependency entry is changed.

QueryContract.md describes pending observations. There is no fresh native spec, freeze, source layout or lock opportunity for this candidate. The latest original-environment metadata check failed before process creation. Existing actual historical data-only supply observations remain historical; their missing complete physical receipt bodies are not reconstructed from their hashes.

The exact paper Theorem 1 remains OPEN. T29 and S1 remain unaccepted; old S1 session 86928 remains UNKNOWN. This archive is continued work, not a completion or stopping condition.
