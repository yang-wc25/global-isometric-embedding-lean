# The continuous exterior symbol of the actual Hardy–Koszul operator

## Fixed sources and scope

At main `f7259096ee141996594fd06b59638a3c67a1639f` the recursive tree was complete (8,377 entries). Issue 1 contained 417 comments through 7445698006. The fixed-ref file reads for both CP23 paths, `CompactParametrix/LpPullback.lean` and `LpPullbackChecks.lean`, returned HTTP 404. Its sole producer remains B03 claim 7445340693. A10c's three specializations in `ANTIPODAL_PULLBACK_PLAN.md` still fit the registered signature and await a complete published producer readback.

The original P02 live file `UnitaryStableSymbol.lean` defines `symbolSpace n s := EuclideanSpace ℂ (Fin n ⊕ Fin s)`, `symbolSignUnitary` and `exists_unitary_stable_symbol_of_kClass_zero`. That last theorem gives a continuous function on the actual sphere to unitary CLMs and an antipodal law. The file returned HTTP 404 at the same fixed main. Its polar family in manuscript lines 1660–1674 acts on the stabilizing representation. The operator in lines 1739–1750 acts on the exterior algebra, and lines 1771–1781 use the two on separate finite factors. They have different dimensions in general. The published P02 sources and the P02 producer directory contain no continuous matrix family for the exterior Koszul operator. The new concrete bridge proposed here has no import of the unpublished P02 family. It should only enter production after a separate claim.

| Fixed producer | Git blob at f7259096 | Actual reuse |
|---|---|---|
| CompactParametrix/ExteriorMatrix | e6a70ff4e87b1ce5e141a947d639007d47cdb664 | `exteriorContract_toMatrix_eq_wedge_conjTranspose` identifies contraction matrix with the conjugate transpose of the creation matrix. |
| CompactParametrix/ExteriorAdjoint | 6d56fb380324d9c200c64e91584033fef07d7fc4 | `exteriorHilbertOperator_toMatrix` identifies the actual blade coordinates with the standard Euclidean coordinates. |
| CompactParametrix/TensorEuclidean | 957b32e631e20c8c3f31d26bb76e2dd63df7a1ba | `tensorEuclideanEquivPiLp_tmul_apply` evaluates at the actual finite index. |
| NewBatch04/HilbertKoszul | e2c9a2aa969dbb2f027199e370ec6a0c0de4bc4d | `hilbertKoszulDelta`, `hilbertKoszulDelta_adjoint` and `hilbertKoszulDirac` fix the two coefficient/fiber orders. |
| NewBatch04/SphereCoordinateShift | f54fb170c4cb32635f211d6f4a7a4c2134de16cd | `sphereToeplitz_coordinate_intertwines` gives the holomorphic-coordinate shift for the specific polynomial coefficient unitary. |
| NewBatch04/SphereNormalSymbols | 5c163eae9310d541a32fa76a00d2fd694b15928c | `sphereToeplitz_normalMonomial_intertwines hm [j] []` gives the adjoint shift for the conjugate coordinate by simplification. |

M7a/b are separately claimed in 7445550202; their local production statements supply `sphereMatrixToeplitz_apply` and `sphereTensorToeplitz`. The two files were absent at the fixed main. No source publication or verification of this draft's candidates is implied.

## Smallest concrete dependency graph

Use the namespace `CriticalEmbedding.NewBatch04`, `open CriticalEmbedding.CompactParametrix`, and `open scoped TensorProduct`. In the signatures below `S m := ComplexUnitSphere m`, `B m := Finset (Fin m)`, `H hm := SphereHardySpace hm`, and `U hm := sphereHardyCoefficientUnitary hm` are document abbreviations. No additional Hilbert model is needed.

### A. One M7-facing tensor row formula

Put this single theorem into `SphereTensorToeplitzCoordinates.lean`, plain import of the existing legacy M7b. Keep its proof outside the frozen producer. The statement is valid for arbitrary finite row and column types.

```lean
theorem sphereTensorToeplitz_coordinate_apply {m : ℕ} (hm : 0 < m)
    {I J : Type*} [Fintype I] [Fintype J]
    (F : C(S m, Matrix I J ℂ))
    (x : H hm ⊗[ℂ] EuclideanSpace ℂ J) (i : I) :
    tensorEuclideanEquivPiLp ℂ (H hm) I (sphereTensorToeplitz hm F x) i =
      ∑ j : J, sphereToeplitz hm
        (⟨fun z => F z i j, F.continuous.matrix_elem i j⟩ : C(S m, ℂ))
        (tensorEuclideanEquivPiLp ℂ (H hm) J x j)
```

M7b's local coordinate map is CP15 followed by `PiLp.continuousLinearEquiv 2 ℂ _`. Repeat that expression as a proof-local `e` with no reference to the producer's private name. Change the left hand side to `e I ((e I).symm (sphereMatrixToeplitz hm F (e J x))) i`, cancel by `e.apply_symm_apply`, then use M7a's existing row formula. This gives the missing public observation of an M7 tensor without re-proving any matrix compactness.

### B. Two declarations identify the actual continuous exterior symbol with D

Use legacy `SphereKoszulSymbol.lean` importing A, `SphereNormalSymbols`, `HilbertKoszul`, and their CP14 producers. Define the continuous family even at m=0; the Toeplitz identification uses hm>0. For each j write `W j := LinearMap.toMatrix (exteriorBladeBasis m) (exteriorBladeBasis m) (exteriorCreate j)` as a local abbreviation.

```lean
def sphereKoszulSymbol (m : ℕ) : C(S m, Matrix (B m) (B m) ℂ)
-- pointwise: ∑ j : Fin m, (z.val j • (W j).conjTranspose
--                                + star (z.val j) • W j)

theorem sphereTensorToeplitz_koszul_intertwines {m : ℕ} (hm : 0 < m)
    (x : H hm ⊗[ℂ] ExteriorHilbert m) :
    let V := TensorProduct.congrIsometry (U hm)
      (LinearIsometryEquiv.refl ℂ (ExteriorHilbert m))
    V (sphereTensorToeplitz hm (sphereKoszulSymbol m) x) =
      hilbertKoszulDirac m (V x)
```

Finite entry continuity follows from `continuous_matrix`, coordinate continuity, continuity of conjugation and finite sums. The matrix coefficients are actual constants in the ordered blade basis. CP14's global contraction = conjugate-transpose identity fixes the convention for the first summand. The second summand is complex conjugation of the coordinate times creation.

To prove equality on all x, use tensor induction or linear-map extensionality on pure tensors. On x = v ⊗ ω, use the CP15 coordinate map for the coefficient Hardy factor; `TensorProduct.congrIsometry_apply` and the pure-tensor formula identify V with U ⊗ id. To compare coordinates after applying V to the M7 output, use the proof-local identity
`coordsCoeff (V y) s = U hm (coordsSphere y s)` for all y. Tensor induction proves this by `tensorEuclideanEquivPiLp_tmul_apply`, linearity in scalars and addition. Apply A to the sphere side and expand each continuous entry as a sum of constant complex multiples of `sphereCoordinate m j` and `star (sphereCoordinate m j)`. Linearity of the actual `sphereToeplitz hm` and of U distributes the sum. M5 and the singleton/empty M6c identity identify the two resulting scalar operators. On the coefficient side unfold D, use `hilbertKoszulDelta_adjoint`, `TensorProduct.mapL_tmul` and CP15. Match the remaining finite coefficient sums by CP14's `exteriorHilbertOperator_toMatrix` and Mathlib's `LinearMap.toMatrix_mulVec_repr`. Equivalently, specialize pure tensors further to v ⊗ Euclidean.single t 1 via the actual finite Euclidean orthonormal basis. No compact error occurs in this identification.

## Two subsequent consumers

1. After P02's actual polar producer is published, take its existential U at H = EuclideanSpace ℂ (Fin m) once and set J = Fin n ⊕ Fin s. Pinned Mathlib `Analysis/CStarAlgebra/Matrix.lean` provides `Matrix.toEuclideanCLM : Matrix J J ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ J)`. Its inverse supplies the actual matrix of the same U(z), preserves products, the identity and star. For entry continuity one can use the explicit coefficient `((U z : _ →L[ℂ] _) (EuclideanSpace.single j 1)) i` and the standard orthonormal basis. Combining M7 with unitary identities also needs compression of the constant identity symbol. It follows entrywise from `sphereToeplitz_coordinateWord_intertwines hm []` and injectivity of U hm; remove off-diagonal zeros with linearity. A10c covariance + the actual P02 antipodal law handles the stabilizing sign action after CP23. This consumer is separate from the exterior identification.
2. For the manuscript's two compositions take product indices `J × B m`. The two full symbols are `F(z) ⊗ₖ 1` and `1 ⊗ₖ sphereKoszulSymbol m z`. Their pointwise products in the two orders agree by `← Matrix.mul_kronecker_mul`, `mul_one`, `one_mul`. M7's two ordered compact defects then yield the compact commutator by subtraction. Passing from those full product-index compressions to the manuscript's two actual amplified operators needs the coordinate comparison with the identity on the unused finite factor. The subsequent D⁺ restriction must preserve the ordered even/odd domains and codomains via the existing CP/K8 parity projections. This part is a distinct downstream step. The original Fredholm/trace/index producers retain the index argument.

## Final phase-one registration

The root and original independent reviewer checked all three exact candidate signatures, the full fixed dependencies and the ordered exterior matrices. At fresh main f7259096ee141996594fd06b59638a3c67a1639f the ledger had 418 comments through 7445751160. Both proposed source paths remained absent. Only K10a (the single tensor-coordinate observation) and K10b (the exterior symbol definition and exact Dirac intertwining) are released by the next root Issue registration. The original reuse_bridge direct agent owns both; no new agent is created.

For m=1 and blade order (empty, singleton), G(z) is [[0,z],[conj(z),0]]. Thus its even-to-odd compression is the adjoint shift and has the already proved positive vacuum kernel. Both summands belong inside the same finite sum. G is unrelated to the separate stabilizing polar unitary family in the original window 6 producer; no replacement or identification of that family is authorized.

The local M7a/b producers now have actual strict, Lake and fresh native checks and independent review: SphereMatrixToeplitz source SHA-256 34bc08be70eb08db456f0a54b9561c52a13585e101cdceda3096c12ba728521b, SphereTensorToeplitz 5aa38a1066a958bdc6f3cd809684b89d8dd8fea99ffa934e233908fd2538f30d. Their five declarations are in the separately registered twelve-name successor; this three-name dependency consumer is excluded from that successor. Its publication must include already published M7 dependencies. The actual CP23 paths remain absent at f7259096; A10c covariance is still deferred and is not part of K10.
