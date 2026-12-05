# Continuous rectangular sphere Toeplitz operators on finite sums and Hilbert tensors

## Object and ownership

The manuscript at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 1698–1707, passes from scalar multiplication errors to finite matrix symbols. The proposed input is an actual bundled `F : C(ComplexUnitSphere m, Matrix I J ℂ)` with arbitrary finite row and column types. The product has the pointwise order `F z * G z`; a map from the `K` fiber to the `J` fiber is applied first, and the map from `J` to `I` second. The sphere Hardy space uses its existing hypothesis `hm : 0 < m`. Empty row, intermediate and column types are allowed.

The main commit inspected was `11083a2da31f38a2bfd40eb43c0009b0eda7e1db`; the Issue 1 scan covered 408 comments through `7445443473`. Original window 6's handoff `7441337559` assigns the concrete continuous-symbol application to B04. B04's prior H5 includes finite *polynomial* matrix coefficients on the normalized coefficient Hardy space. B03's CP16 claim `7442251168` uses B04's published block compactness to lift scalar compactness through a finite Euclidean tensor factor. M6e `7445246773` is the scalar continuous sphere operator result. The ledger and the inspected B04, original P02, and B03 producer trees contained no actual continuous rectangular matrix-symbol specialization on the sphere Hardy space.

| Reusable producer | Fixed Git blob at the inspected main | Exact contribution |
|---|---|---|
| `NewBatch04/MatrixBlocks.lean` | `7a8d44e820ddf2c8b4cb52fe486e35b9890ae26b` | `blockOperator`, `blockOperator_apply` and `blockOperator_comp_sub_compact` already handle rectangular finite matrices of CLMs, multiplication order, and entrywise compactness. |
| `NewBatch04/MatrixPolynomial.lean` | `fca48bb2ad96da1c428d3cddefb96855266093f4` | `matrixNormalPolynomial_compact` is the previous finite polynomial result on coefficient Hardy space. |
| `CompactParametrix/TensorEuclidean.lean` | `957b32e631e20c8c3f31d26bb76e2dd63df7a1ba` | CP15 gives `tensorEuclideanEquivPiLp`, its genuine Hilbert isometry, pure tensor coordinates and completeness. |
| `CompactParametrix/TensorCompact.lean` | `5e4f8ba97ba1a73b2a246783726a80b1dd09dafa` | CP16 uses the CP15 isometry followed by `PiLp.continuousLinearEquiv` to transport compactness through coordinate conjugation. Its `isCompactOperator_mapL_euclidean` covers a single tensor map, while the rectangular varying symbol below uses the published general block theorem. |

The existing B04 M6e function `sphereToeplitz_continuous_defect_compact` has verified source SHA-256 `0d7d937ec02224e513e186ce0a3ebfd7ea4a8111e192f892d844705f392308b4`. The original window 6 live file `P02/UnitaryStableSymbol.lean` produces a continuous function to the unitary group of CLMs on a Euclidean model; fetching that path at the inspected main returned HTTP 404. Its eventual consumer may take its matrix entries in the standard orthonormal basis. Neither candidate leaf depends on publication of that file or on a choice of an external unitary symbol.

## Leaf 1. Compress the actual matrix entries and prove the rectangular product law

Proposed `SphereMatrixToeplitz.lean` imports the verified `SphereContinuousSymbolCompact`, `MatrixBlocks`, and the pinned matrix topology. Use plain legacy `import` since the concrete scalar compactness module is legacy. In namespace `CriticalEmbedding.NewBatch04` introduce one operator and two theorems:

```lean
variable {m : ℕ} {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def sphereMatrixToeplitz (hm : 0 < m) (F : C(ComplexUnitSphere m, Matrix I J ℂ)) :
    (J → SphereHardySpace hm) →L[ℂ] (I → SphereHardySpace hm) :=
  blockOperator (fun i j => sphereToeplitz hm
    ⟨fun z => F z i j, F.continuous.matrix_elem i j⟩)

theorem sphereMatrixToeplitz_apply (hm : 0 < m) (F : C(ComplexUnitSphere m, Matrix I J ℂ))
    (v : J → SphereHardySpace hm) (i : I) :
    sphereMatrixToeplitz hm F v i =
      ∑ j : J, sphereToeplitz hm
        (⟨fun z => F z i j, F.continuous.matrix_elem i j⟩ : C(ComplexUnitSphere m, ℂ)) (v j)

theorem sphereMatrixToeplitz_comp_sub_compact (hm : 0 < m)
    (F : C(ComplexUnitSphere m, Matrix I J ℂ))
    (G : C(ComplexUnitSphere m, Matrix J K ℂ)) :
    IsCompactOperator
      ((sphereMatrixToeplitz hm F).comp (sphereMatrixToeplitz hm G) -
        sphereMatrixToeplitz hm
          (⟨fun z => F z * G z, F.continuous.matrix_mul G.continuous⟩ :
            C(ComplexUnitSphere m, Matrix I K ℂ)))
```

Each scalar entry is continuous by `Continuous.matrix_elem` and the bundled rectangular product is continuous by `Continuous.matrix_mul` in `Mathlib.Topology.Instances.Matrix`. The row evaluator is the existing `blockOperator_apply`. For the product use `blockOperator_comp_sub_compact` directly. Fix `i,k`. Extensionality on sphere points and `Matrix.mul_apply` give the equality of actual continuous functions `(FG)ᵢₖ = ∑ j, Fᵢⱼ * Gⱼₖ`; here each subscript stands for its continuous scalar entry. The CLM `sphereToeplitz hm` preserves the finite sum. Consequently the entrywise condition is exactly compact congruence of the two sums indexed by `j`. Use the existing `compactCongruent_sum Finset.univ`, feeding it `sphereToeplitz_continuous_defect_compact hm Fᵢⱼ Gⱼₖ` for each intermediate index. All matrix and operator types preserve source, target and composition order. No other matrix approximation argument is needed.

## Leaf 2. Transport to the actual completed finite Hilbert tensor

Proposed `SphereTensorToeplitz.lean` uses plain imports of `SphereMatrixToeplitz` and CP15's `CriticalEmbedding.CompactParametrix.TensorEuclidean`. Use `open scoped TensorProduct`. One local coordinate equivalence for each index family is sufficient. For `L = SphereHardySpace hm` let

```lean
let e (A : Type*) [Fintype A] :
    L ⊗[ℂ] EuclideanSpace ℂ A ≃L[ℂ] (A → L) :=
  (tensorEuclideanEquivPiLp ℂ L A).toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : A => L))
```

This is the CP15 Hilbert isometry followed by the standard continuous linear equivalence from the finite ℓ²-coordinate model to the ordinary product. The sup product and Hilbert tensor have equivalent topologies; the first map alone is isometric. The existing sphere Hardy completeness and `completeSpace_tensorEuclidean` supply completeness of the tensor model whenever a later Fredholm consumer needs it.

```lean
def sphereTensorToeplitz (hm : 0 < m) (F : C(ComplexUnitSphere m, Matrix I J ℂ)) :
    (SphereHardySpace hm ⊗[ℂ] EuclideanSpace ℂ J) →L[ℂ]
      (SphereHardySpace hm ⊗[ℂ] EuclideanSpace ℂ I)

theorem sphereTensorToeplitz_comp_sub_compact (hm : 0 < m)
    (F : C(ComplexUnitSphere m, Matrix I J ℂ))
    (G : C(ComplexUnitSphere m, Matrix J K ℂ)) :
    IsCompactOperator
      ((sphereTensorToeplitz hm F).comp (sphereTensorToeplitz hm G) -
        sphereTensorToeplitz hm
          (⟨fun z => F z * G z, F.continuous.matrix_mul G.continuous⟩ :
            C(ComplexUnitSphere m, Matrix I K ℂ)))
```

Define the operator by `(e I).symm.toContinuousLinearMap.comp ((sphereMatrixToeplitz hm F).comp (e J).toContinuousLinearMap)`. For the product defect, apply `(e I).injective` pointwise, cancel `e J` against its inverse at the middle composition, and use `map_sub`. The result is exactly `(e I).symm ∘ (finite product defect) ∘ e K` as a function. Transport Leaf 1 compactness with `IsCompactOperator.comp_clm` and `IsCompactOperator.clm_comp`. This is the published CP16 coordinate method, specialized to the actual operators from Leaf 1.

The minimum depends only on M6e and `MatrixBlocks` for Leaf 1, then on Leaf 1 and CP15 for Leaf 2. The draft has five candidates, split 3 + 2 for separate strict compilation, Lake builds and exact native audits. For a later actual unitary-symbol parametrix, the additional steps are the identity-symbol compression, evaluation of the original unitary operator family and its inverse in a common basis, and the two orders of this compact product theorem. Original window 6 already supplies the Fredholm conversion. This note records a proposal before claim registration and compilation.

## Phase-one registration scope

Root and the original independent reviewer read the complete plan before the four proposed production paths existed. The fresh publication baseline is 51681b9c78719bddd0a582f88438f776152a0541; its full 134-file readback and entire parent-child tree diff are verified. The Issue scan covers all 411 comments through 7445492793. No new matching producer was found. The original three direct agents continue. This plan is frozen before Issue registration and before production begins.

Both leaves, five public declarations across two sources, are being registered now. Actual symbol identity and unitary-family evaluation remain later obligations; no generic block compactness, approximation or Fredholm/index producer is claimed here.
