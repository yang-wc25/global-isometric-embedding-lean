# Exact span of normal sphere symbols

## Fixed reads and ownership

The latest main inspected is `d72d50c1e0dbab451d9f6cdaeb0eae8a5c752aee`. The inventory covers all 382 comments of Issue 1 through `7444999451`. M6a (`7444801314`) owns density of the actual coordinate star algebra. M6b (`7444943238`) owns the coordinate-word function and its operator identities. No separate claim for an exact linear span by the mixed words `star Wβ * Wα` appeared in this inventory. Original window 6 owns its generic compactness and limit theorems, and B04 H5 already handles finite normal coefficient-space sums.

B03 has now published CP21 in `8b64fcae5097893c918758075c4a1e99a55d1535`, as reported in `7444999027`. The immutable producer `CriticalEmbedding/CompactParametrix/LpMultiplierAdjoint.lean` was read in full at blob `4c92f11e771071e5bcf9ba3817c8b6b28e71c19a`; its checks were read at blob `43060abbb32f3a71b0e27a3a9fbdfe5fd10d30c4`. The public identifier is `CriticalEmbedding.CompactParametrix.adjoint_holderL_mul`. This settles the external prerequisite for the separate M6c adjoint bridge. The present span calculation needs only M6a and M6b.

## Proposed production boundary

`SphereNormalSymbolSpan.lean` would import `CriticalEmbedding.NewBatch04.SphereCoordinateWords` and `CriticalEmbedding.NewBatch04.SphereCoordinateDensity`. The following two declarations in `CriticalEmbedding.NewBatch04` would introduce no additional definition.

```lean
theorem sphereCoordinates_adjoin_eq_span_normalSymbols (m : ℕ) :
    (StarAlgebra.adjoin ℂ (Set.range (sphereCoordinate m))).toSubalgebra.toSubmodule =
      Submodule.span ℂ (Set.range
        (fun p : List (Fin m) × List (Fin m) =>
          star (sphereCoordinateWord p.1) * sphereCoordinateWord p.2))

theorem sphereNormalSymbolSpan_dense (m : ℕ) :
    (Submodule.span ℂ (Set.range
      (fun p : List (Fin m) × List (Fin m) =>
        star (sphereCoordinateWord p.1) * sphereCoordinateWord p.2))).topologicalClosure = ⊤
```

The ambient algebra in both signatures is `C(ComplexUnitSphere m, ℂ)` with its supremum-norm topology. `Submodule.dense_iff_topologicalClosure_eq_top` converts the second conclusion into `Dense` of the underlying set when choosing approximants. Both signatures include dimension zero; the coordinate index then has no elements, both words must be empty, and the continuous functions on the empty sphere form a subsingleton.

## Dependencies and proof

Let `s = Set.range (sphereCoordinate m)`, `P = Submonoid.closure (s ∪ star s)`, and `R` be the exact range of symbol pairs displayed above. `StarAlgebra.adjoin_eq_span` in pinned Mathlib `Algebra/Star/Subalgebra.lean:495` rewrites the left side of the first target to `Submodule.span ℂ (P : Set _)`. The remaining finite-word statement is the set equality `(P : Set _) = R`. It can stay private.

* **A generated product has a word pair.** Use `Submonoid.closure_induction` (`Algebra/Group/Submonoid/Basic.lean:161`) with motive `fun f _ => f ∈ R`. A coordinate `z_j` has witness `([], [j])`. For `f ∈ star s`, `Set.mem_star` gives `star f ∈ s`; a coordinate witness there and `star_star` identify `f` as `star z_j`, with pair `([j], [])`. The unit has pair `([], [])`. Products of pairs `(β,α)` and `(δ,γ)` have witness `(β ++ δ, α ++ γ)`. Expand the already defined `sphereCoordinateWord` with `List.map_append` and `List.prod_append`. Since the actual symbol algebra is commutative, `star_mul` and commutative multiplication reorder the four factors exactly.
* **Every word pair belongs to the submonoid.** Use list induction to show at once that `W_a ∈ P` and `star W_a ∈ P`. For a single generator use `Submonoid.subset_closure` and `Set.star_mem_star.mpr` for its conjugate. The empty word gives `1`, and `P.mul_mem` handles the cons case; on the conjugate word `star_mul` reverses the factors. A final `P.mul_mem` gives `star Wβ * Wα ∈ P`. This argument uses algebraic closure under multiplication, so no topological closure or norm assumption enters the exact set equality.
* **Pass to the supremum-norm closure.** Rewrite by the first theorem. The submodule carrier and the carrier of the actual `StarAlgebra.adjoin` are definitionally the same set. `Submodule.topologicalClosure_coe` (`Topology/Algebra/Module/Basic.lean:173`) and `StarSubalgebra.topologicalClosure_coe` (`Topology/Algebra/StarSubalgebra.lean:76`) both yield its ordinary set closure. Taking the carrier of M6a's `sphereCoordinates_starAlgebra_dense m` proves that this closure is the full space. This directly consumes the previously proved sphere-specific Stone–Weierstrass conclusion.

Later, two `Submodule.span_induction` steps may lift the exact mixed-word operator identities and H5 compact difference to the two symbol spans. M6a and the second target here provide approximating continuous symbols for the existing compact-error limit theorem. Those operator and limit proofs have their own dependencies and lie downstream of the two proposed span statements.

This draft contains no production Lean file or new Issue claim. The intended verification after registration is strict compilation, a real Lake build, and exact native checks for these two signatures.
