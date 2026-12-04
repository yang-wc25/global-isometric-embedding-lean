# C01.2–3 · principal minors, unique completion and sparse linear subspaces

Phase-one proof companion for manuscript lines 925–944. All types and identifiers below refer to the pin `56a005855ea17e0b0958f73ec801ae140b0a1679` of Mathlib. The implementation is `Checks/PrincipalPivot.lean`, Git blob `58e64a038d945a184bc5738519049d691f0e1377`. The direct command `lean -j 1 CriticalEmbedding/Coefficients/Checks/PrincipalPivot.lean` exited 0 on 2026-12-04 at 15:37:47 UTC with Lean 4.35.0. Each of `existsPrincipalPivot`, `eqOfPivotRows` and `sparseFinrankBound` printed exactly `[propext, Classical.choice, Quot.sound]` in the `CriticalEmbedding.Coefficients.Phase1Check` namespace. The snippets below state the mathematical interfaces independently of the internal helper names; column selection is inlined in the checked pivot theorem.

Use a field K and the ordinary transpose. The argument works with zero rows or columns and in characteristic two. The application takes K=ℝ or ℂ. For `A : Matrix (Fin v) (Fin v) K` and `i : Fin r ↪ Fin v`, the three arrays are `A.submatrix id i` (selected columns), `A.submatrix i id` (selected rows), and `A.submatrix i i` (principal block). Using literal submatrices avoids a moving choice of coordinates for the complement.

## 1. Select independent coordinate columns

The column-selection step supplies this finite-matrix interface:

```lean
{K : Type*} → [Field K] → {u v : ℕ} →
(D : Matrix (Fin u) (Fin v) K) →
  ∃ i : Fin D.rank ↪ Fin v,
    LinearIndependent K (fun k => D.col (i k)) ∧
    Submodule.span K (Set.range (fun k => D.col (i k))) =
      Submodule.span K (Set.range D.col)
```

Apply `Submodule.exists_fun_fin_finrank_span_eq K (Set.range D.col)`. It produces a linearly independent family f indexed by the finrank of the column span, with each f k an actual column and span equal to the full column span. `Matrix.rank_eq_finrank_span_cols` transports this index to `Fin D.rank`. For each k select an index j k with `D.col (j k) = f k`. If j k=j l then f k=f l, hence k=l by `LinearIndependent.injective`. Package j as an embedding and rewrite the two properties. Duplicate physical columns of D cause no difficulty. This proves existence of an index set without any input minor hypothesis.

The rectangular bookkeeping helper for either this step or completion is

```lean
{K : Type*} → [Field K] → {u v k : ℕ} →
(C : Matrix (Fin u) (Fin k) K) → (D : Matrix (Fin u) (Fin v) K) →
  Submodule.span K (Set.range D.col) ≤
    Submodule.span K (Set.range C.col) →
  ∃ X : Matrix (Fin k) (Fin v) K, D = C * X
```

For each j, column D.col j lies in the span of C.col. Apply `(Submodule.mem_span_range_iff_exists_fun K).mp` to obtain a coefficient function xⱼ with ∑ₖ xⱼ(k) • C.col k = D.col j. Assemble X k j=xⱼ(k); prove the matrix equality by extensionality at (a,j), evaluation of the finite sum, `Matrix.mul_apply` and commutativity in K. This also proves the rectangular factorization for k=0.

## 2. Derive the principal block's invertibility

```lean
{K : Type*} → [Field K] → {v : ℕ} →
(D : Matrix (Fin v) (Fin v) K) → D.transpose = D →
  ∃ i : Fin D.rank ↪ Fin v, (D.submatrix i i).det ≠ 0
```

Let r=D.rank, choose the index from §1 and write C=D[:,i], R=D[i,:], A=D[i,i]. Use §1 to obtain D=C X. Evaluating this equality in the selected rows gives R=A X. This is an entrywise finite-sum identity; no inverse or invertibility claim has been used. Symmetry gives R=Cᵀ. The rows of Cᵀ are the independent chosen columns, so `LinearIndependent.rank_matrix` and `Fintype.card_fin` give (Cᵀ).rank=r. Thus

```lean
r = R.rank = (A * X).rank ≤ A.rank ≤ r
```

where the inequalities use `Matrix.rank_mul_le_left` and `Matrix.rank_le_width`. Convert full rank of square A to the desired determinant by the following chain:

1. `Matrix.mulVec_surjective_iff_rank_eq_card` gives `Function.Surjective A.mulVec`.
2. `Matrix.mulVec_surjective_iff_isUnit` gives `IsUnit A`.
3. `(Matrix.isUnit_iff_isUnit_det A).mp` gives `IsUnit A.det`; use `IsUnit.ne_zero`.

The manuscript's quotient-by-the-radical argument has the same coordinate content. The map `D.mulVecLin` has kernel the radical, and its column space is its range. Independent generating columns select a coordinate complement modulo that kernel. For a chosen vector x supported on the pivot column indices, the equation A x=0 means the pairing of the resulting coordinate combination with every representative of that quotient basis is zero; nondegeneracy on the quotient kills the combination. The rank proof above implements this using only finite matrices.

## 3. Unique completion at a given pivot

The reconstruction lemma works for an arbitrary square matrix on a specified invertible principal pivot:

```lean
{K : Type*} → [Field K] → {v r : ℕ} →
(M : Matrix (Fin v) (Fin v) K) → (i : Fin r ↪ Fin v) →
(M.submatrix i i).det ≠ 0 → M.rank ≤ r →
  M = (M.submatrix id i * (M.submatrix i i)⁻¹) * M.submatrix i id
```

Write C,R,A as in §2. Apply `Matrix.rank_of_det_ne_zero` to A. Restricting rows of C gives A, and restricting columns of M gives C, so `Matrix.rank_submatrix_le` yields r=A.rank≤C.rank≤M.rank≤r. The column span of C is included in that of M. Equal finranks by `Matrix.rank_eq_finrank_span_cols` upgrade this inclusion to equality by `Submodule.eq_of_le_of_finrank_eq`. Now obtain M=C X with the rectangular helper. Reading pivot rows gives R=A X. For `hA : IsUnit A.det`, `Matrix.nonsing_inv_mul_cancel_left A X hA` gives X=A⁻¹ R. Substitute in M and reassociate by `Matrix.mul_assoc`. On the unselected block the formula is exactly the vanishing Schur complement.

The result for symmetric matrices follows with their pivot rows as the only recorded values:

```lean
{K : Type*} → [Field K] → {v r : ℕ} →
(D E : Matrix (Fin v) (Fin v) K) → D.transpose = D → E.transpose = E →
(i : Fin r ↪ Fin v) → (D.submatrix i i).det ≠ 0 →
D.rank ≤ r → E.rank ≤ r → D.submatrix i id = E.submatrix i id → D = E
```

The two principal blocks agree by evaluating the common pivot rows at i. The two selected column arrays agree because each is the transpose of the corresponding row array. Applying the reconstruction formula twice gives D=E. If all selected rows vanish at a column j, the final factor R has zero column j, hence so does D. With row j supported in its closed star, the nonzero columns lie in the union of the r pivot stars, of cardinality ≤r(Δ+1).

For the nonlinear set of symmetric rank-r sparse witnesses, use the finitely many pivot charts and this reconstruction as a rational parametrization by ≤r(Δ+1) entries. The additional dimension step uses the real/complex image-dimension machinery from the blueprint. Its conclusion does not follow merely by applying a linear-subspace dimension theorem to that nonlinear set.

## 4. A linear space of bounded rank

```lean
{K : Type*} → [Field K] → {v r Δ : ℕ} →
(star : Fin v → Finset (Fin v)) →
(L : Submodule K (Matrix (Fin v) (Fin v) K)) →
(∀ j, (star j).card ≤ Δ+1) →
(∀ D ∈ L, D.transpose = D ∧ D.rank ≤ r ∧
  ∀ j k, k ∉ star j → D j k = 0) →
Module.finrank K L ≤ r * (Δ+1)
```

Take the finite set of s∈range(r+1) for which some D∈L has rank s. It contains 0. Its maximum s is attained by D₀∈L; `Finset.max'_mem` and `Finset.le_max'` give s≤r and the stronger universal rank bound s on L. Use the pivot of §2 for D₀, transported along D₀.rank=s; call the resulting embedding i. Using r in place of s here would require a principal r-minor that may not exist.

Use the fiber type `J := (a : Fin s) × ↥(star (i a))` (a dependent sum). The linear restriction sends H∈L to the function recording exactly these entries. Its Lean constructor can be written locally:

```lean
let π : L →ₗ[K] (J → K) :=
  { toFun := fun H v => H.val (i v.1) v.2.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
```

To prove injectivity via `LinearMap.ker_eq_bot` and `LinearMap.ker_eq_bot'`, suppose π H=0. For each pivot row a, evaluate at ⟨a, k⟩ for k in its star. Off the star H vanishes by hypothesis. Thus **every** pivot row of H is zero. Both D₀ and D₀+H are symmetric members of L, each of rank ≤s, with identical pivot rows. Apply §3 to get D₀+H=D₀. Additive cancellation and `Subtype.ext` give H=0 in L. This argument uses one update in a linear space and works over finite as well as infinite fields.

Finally `LinearMap.finrank_le_finrank_of_injective` bounds finrank K L by finrank K (J → K). `Module.finrank_pi` gives `Fintype.card J`; `Fintype.card_sigma` and the cardinality of a finset subtype identify it with ∑ₐ (star (i a)).card. Bound each summand by Δ+1, then sum to get s(Δ+1)≤r(Δ+1). The degree bound concerns the support envelope; the linear proof even allows an arbitrary finite star family. For the actual graph the closed stars are symmetric and each includes its center.

## Dependencies and scope

These arguments use no smooth election, chosen kernel W, dimension-theoretic stratification, or geometric lower bound on n. The checked file implements column factorization, inlined column selection, principal pivot existence, reconstruction, symmetric uniqueness and sparse-subspace dimension. The separate file `Checks/SparseSupport.lean`, Git blob `9b717ea6cc8100655b077ea2235d510666d0bdb1`, proves `existsPivotCoveringColumns` and `nonzeroColumnCardBound`. It takes the selected pivot rows, compares their row span with the full row span, and places that span in the kernel of evaluation at any coordinate outside the pivot stars. A finite-union cardinality bound gives at most r(Δ+1) nonzero columns. The command `lake build CriticalEmbedding.Coefficients.Checks.SparseSupport` exited 0 at 15:44:02 UTC on 2026-12-04 and printed only `propext`, `Classical.choice` and `Quot.sound` for both results. The nonlinear geometric rank-stratum dimension estimate remains a separate Lean obligation. The pre-proved reusable declarations are in `Mathlib.LinearAlgebra.Dimension.StrongRankCondition`, `Mathlib.LinearAlgebra.Finsupp.LinearCombination`, `Mathlib.LinearAlgebra.Matrix.Rank`, `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`, `Mathlib.LinearAlgebra.FiniteDimensional.Basic`, `Mathlib.LinearAlgebra.Dimension.Constructions` and `Mathlib.Algebra.Module.Submodule.Ker`.

For the transfers to C02–05 use `allowed η T` if a formal generator involves a numerical shift or depends on a fallback pattern. Alternatively use a fixed sparse envelope uniform in η only for upper bounds on a bad set. The numerical class transferred by the CRT step consists of fixed-η small-list minors and the specialized raw fiber estimates. The joint large-rank parameter variation in 1011–1049 is used before specializing and is not supplied by the resulting integral tuple.
