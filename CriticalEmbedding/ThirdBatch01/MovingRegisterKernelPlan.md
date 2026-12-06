# Symmetric kernel and product coordinates on an actual register

Frozen stage-one interface. Implementation starts only after claim and immutable publication readback. This extends TB01.R2/R3 at TeX 1322–1335. The first leaf has already selected the same pivot columns in the actual register. The additional result identifies the whole ambient rank-bad set with a product and counts the dimension of the kernel on symmetric matrices. The two proposed public names are in `CriticalEmbedding.ThirdBatch01`.

## Source and ownership

- `CriticalEmbedding.ThirdBatch01.MovingRegisterRestriction` exports the proof-bearing `RegisterRestrictionAt`, its producer from a given pivot, and an actual full-rank pivot for every rectangular register. It already gives linearity, rank equality and surjectivity on every symmetric rank test.
- Third batch #4 registered G4 in Issue 1 comment 7460530060. Its checked local source `CriticalEmbedding/ThirdBatch04/GramRegularity/Dimension.lean` at blob `d1a84e6596b530958cc61c1f2a21cfec1d733604` exports `CriticalEmbedding.ThirdBatch04.GramRegularity.symmetricMatrix_finrank` for every field and `Fin a`, including dimension zero. It gives exactly `a * (a+1) / 2`. This plan requires that module as an import for the dimension conclusion. Verify its presence and exact content at the eventual integration revision before adding that import. ThirdBatch04 retains its triangular dimension calculation; its private unordered-pair coordinates are unnecessary here.
- The matrix space is Mathlib's existing `selfAdjointMatricesSubmodule (1 : Matrix M M K)` from `Mathlib.LinearAlgebra.Matrix.SesquilinearForm` (lines 633–637). Membership is ordinary transpose symmetry, over all fields. Mathlib's `Matrix.reindexLinearEquiv` and `Matrix.isSymm_reindex_iff` carry it between `M` and `Fin (Fintype.card M)`; specialize #4's actual G4 once after this change of index. Use `Module.finrank_prod` and `LinearEquiv.finrank_eq` for the kernel count. No triangular basis or dimension computation is repeated.
- `lequivProdOfRightSplitExact` and `Submodule.prodEquivOfIsCompl` already provide general splitting theorems. The statements below keep the exact two coordinate formulas and the product of rank-bad sets. The original `T.rankCharts` and affine-Gram codimensions of ThirdBatch04 stay with their owners.
- C3 is excluded. Third batch #5 claimed its compact-mark result in Issue 1 comment 7461022390.

## Proposed public interfaces

The group of variables is shared by both declarations. Only `M` needs decidable equality for the ordinary identity matrix inside its symmetric submodule. There is no choice of an external basis for the actual image. The first interface uses the already established `RegisterRestrictionAt A i j` to respect any fixed pivot charts already chosen by the caller. The second produces its own pivot through `existsRegisterRestriction` and has no registration, rank or symmetry assumptions on `A`.

```lean
variable {K M N : Type*} [Field K] [Fintype M] [Fintype N] [DecidableEq M]

theorem registerSymmetricKernelCoordinates (A : Matrix M N K) {r : ℕ}
    (i : Fin r ↪ M) (j : Fin r ↪ N) (h : RegisterRestrictionAt A i j) :
    let S := selfAdjointMatricesSubmodule (1 : Matrix M M K)
    let T := selfAdjointMatricesSubmodule (1 : Matrix (Fin r) (Fin r) K)
    let Z := LinearMap.ker ((registerFormPullback A).domRestrict S)
    let C := A.submatrix id j
    ∃ (L : Matrix (Fin r) M K) (e : S ≃ₗ[K] Z × T),
      L * C = 1 ∧
      (∀ Q : S, ((e Q).2 : Matrix (Fin r) (Fin r) K) =
        registerFormPullback C (Q : Matrix M M K)) ∧
      (∀ (z : Z) (D : T), (e.symm (z,D) : Matrix M M K) =
        (z.1 : Matrix M M K) + registerFormPullback L (D : Matrix (Fin r) (Fin r) K)) ∧
      (∀ k : ℕ, e '' {Q : S | (registerFormPullback A (Q : Matrix M M K)).rank ≤ k} =
        (Set.univ : Set Z) ×ˢ {D : T | (D : Matrix (Fin r) (Fin r) K).rank ≤ k})

theorem registerSymmetricKernelFinrank (A : Matrix M N K) :
    Module.finrank K (LinearMap.ker ((registerFormPullback A).domRestrict
      (selfAdjointMatricesSubmodule (1 : Matrix M M K)))) +
        A.rank * (A.rank + 1) / 2 =
      Fintype.card M * (Fintype.card M + 1) / 2
```

## Dependency edges and application

1. **K1.** Unpack the fixed `RegisterRestrictionAt`. Let `p` be the restriction to the actual columns on symmetric matrices and `s(D)=Lᵀ D L`. The existing section identity gives `p.comp s=id`. By the principal submatrix identity and `A=C*B`, the kernel of `p` equals the displayed kernel of the pullback along the original `A`. In the reverse direction the literal formula is `Aᵀ Q A=Bᵀ (Cᵀ Q C) B`.
2. **K2.** Set `g=(id-s.comp p).codRestrict Z`, so `g` fixes `Z` pointwise. Reuse `LinearMap.isCompl_of_proj` and `LinearMap.equivProdOfSurjectiveOfIsCompl` in `Mathlib.LinearAlgebra.Projection` (lines 56 and 489). The second declaration has the forward action `(g Q,p Q)` by definition. Its inverse on `(z,D)` is `z+sD`, proved by applying the forward equivalence to that sum. The fixed section makes all operations valid in characteristic two. The first-batch `NewBatch01/AnalyticSubmersion.lean` used the same standard equivalence in a real coordinate completion. Here the kernel comes from `A` and both actual coordinate identities are part of the conclusion. Use the already proved rank equality with the second coordinate to verify the displayed image identity for all natural thresholds. This is the first public declaration.
3. **K3.** Elect the rank-size pivot of `A` once, apply K2, take dimensions of the resulting product, and apply #4 G4 to its second factor. For `S`, use `Fintype.equivFin M` to transport G4 along matrix reindexing. This is the second public declaration.
4. **K4.** Suggested independent consumers are the zero register in characteristic two and an invertible square register with zero symmetric kernel. Check both full signatures and axiom closures under the pinned Lean/Mathlib runtime. Source, signature, claim and build gates are separate; this document contains no proof implementation.

The product isomorphism is fixed at a given register and pivot. It transports all rank thresholds simultaneously. A family-level differentiability statement, bounded inverses, and the intrinsic rank-stratum dimension are outside these interfaces.

## Publication provenance and exclusive source paths

On 2026-12-06 the root and independent reviewer both fetched the complete G4 source from immutable main commit `4de6e08e7730b58b10643f4c2e6af3dbc7e8c3ca`; its Git blob is exactly `d1a84e6596b530958cc61c1f2a21cfec1d733604`. The earlier local-source provenance above is historical, not a substitute for this published dependency.

`MovingRegisterKernel.lean` will contain only the first new public theorem, `registerSymmetricKernelCoordinates`, and private supporting constructions. `MovingRegisterKernelDimension.lean` will import it and G4 and contain only the second new public theorem, `registerSymmetricKernelFinrank`. `KernelChecks.lean` is reserved for the independent full-type, axiom and actual boundary consumers. All three paths are within `CriticalEmbedding/ThirdBatch01/`. No new proof body exists at registration. The first-packet source hashes and public heads are frozen.
