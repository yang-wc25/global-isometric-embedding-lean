# Identity compression and a specified parametrix for continuous inverse matrix symbols

The pinned manuscript at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 1703–1707, takes the Toeplitz compression of the inverse symbol as a two-sided inverse modulo compact operators. Together with the original Fredholm criterion (lines 1710–1718), the relevant output is an actual Fredholm operator. The pair of symbol inverses can be rectangular between distinct finite index types. Only the identities of the two pointwise matrix products are required. In particular the inverse is specified by the original continuous family `G`; it need not be chosen by a Fredholm argument.

## Published ownership and reuse

Main was `f7259096ee141996594fd06b59638a3c67a1639f` at the read. The Issue 1 inventory contained 417 comments through `7445698006`. Window 6's handoff `7441337559` covers concrete Hardy/Toeplitz applications; its generic Fredholm/parametrix interface was published in its first package (`7441399228`). At the fixed main, `CriticalEmbedding/SignedPencils/P02/FredholmParametrix.lean` was retrieved at Git blob `a23e50f57e9dcadbad73e528a900025e5de3dd5a`. Its `CriticalEmbedding.SignedPencils.P02.fredholm_of_compact_parametrix` accepts a bounded operator `T : E →L[ℂ] F`, an actual `S : F →L[ℂ] E`, the left and right compact identity errors, and complete complex Hilbert spaces `E,F`. It returns `T.IsFredholm`. B03 CP15 `TensorEuclidean.lean` was retrieved at blob `957b32e631e20c8c3f31d26bb76e2dd63df7a1ba`, and M6b `SphereCoordinateWords.lean` at blob `bd0b7b462efbf03ad50709fc7db07006874edd4a`.

The local M7a/b producers were both verified through strict compilation, Lake and native 3+2 checks. Their `SphereMatrixToeplitz` source was not published at the fixed main inspected (HTTP 404); the proposed leaves consume those fixed local sources and would publish after M7a/b. The original window 6 live `UnitaryStableSymbol.lean` also returned HTTP 404 at that main. The proposed statements quantify over actual continuous mutually inverse matrix symbols, so this source is unnecessary. Later specialization of a particular unitary CLM family requires its continuous entries in a common basis and identification of its adjoint entries with the pointwise inverse.

The inspected actual source trees and Issue claims had no prior producer for these concrete identities and defects. The separate three candidates in `SPHERE_KOSZUL_SYMBOL_PLAN_DRAFT.md` are `sphereTensorToeplitz_coordinate_apply`, `sphereKoszulSymbol` and `sphereTensorToeplitz_koszul_intertwines`; their source and APIs are outside this plan.

## Leaf 1. Identity matrix symbols on the two existing spaces

Proposed `SphereToeplitzIdentity.lean` uses plain `import CriticalEmbedding.NewBatch04.SphereTensorToeplitz`. It has two public theorems and no new public definition. Use the existing namespace `CriticalEmbedding.NewBatch04` and tensor notation. The displayed `[DecidableEq I]` is the input to Mathlib's ordinary identity matrix, available on every finite type by classical decidability. This permits empty indices and does not impose positive fiber rank.

```lean
theorem sphereMatrixToeplitz_one {m : ℕ} (hm : 0 < m) (I : Type*) [Fintype I] [DecidableEq I] :
    sphereMatrixToeplitz hm (1 : C(ComplexUnitSphere m, Matrix I I ℂ)) =
      ContinuousLinearMap.id ℂ (I → SphereHardySpace hm)

theorem sphereTensorToeplitz_one {m : ℕ} (hm : 0 < m) (I : Type*) [Fintype I] [DecidableEq I] :
    sphereTensorToeplitz hm (1 : C(ComplexUnitSphere m, Matrix I I ℂ)) =
      ContinuousLinearMap.id ℂ (SphereHardySpace hm ⊗[ℂ] EuclideanSpace ℂ I)
```

Take the empty list in `sphereToeplitz_coordinateWord_intertwines hm []`. The empty sphere word and `holomorphicWord_nil` are the respective identities. Injectivity of the same `sphereHardyCoefficientUnitary hm` gives `sphereToeplitz hm 1 v = v` for every `v`; this scalar fact may stay private. In the published row formula `sphereMatrixToeplitz_apply`, the diagonal continuous entry of the constant identity matrix is the constant scalar one, and the others are the zero function by `ContinuousMap.ext` and `Matrix.one_apply_eq/ne`. Use the scalar identity, `map_zero`, and `Finset.sum_eq_single i`. The second theorem unfolds `sphereTensorToeplitz`, rewrites by the first, and cancels the CP15 equivalence with its inverse pointwise. The coordinate equivalence occurs definitionally in the M7b operator: this proof does not need to expose or rename M7b's private helper.

## Leaf 2. The prescribed inverse and the actual Fredholm consequence

Proposed `SphereToeplitzParametrix.lean` uses plain imports of `CriticalEmbedding.NewBatch04.SphereToeplitzIdentity` and the published `CriticalEmbedding.SignedPencils.P02.FredholmParametrix`. Three public theorems and no new public definitions. Let the variables in all three signatures be:

```lean
variable {m : ℕ} {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable (hm : 0 < m) (F : C(ComplexUnitSphere m, Matrix I J ℂ))
  (G : C(ComplexUnitSphere m, Matrix J I ℂ))
variable (hGF : ∀ z, G z * F z = 1) (hFG : ∀ z, F z * G z = 1)
include hGF hFG
```

Each theorem binds `hm F G hGF hFG` explicitly, including both symbol equalities in the last theorem where the proposition itself only mentions `F`.

```lean
-- parameters hm F G hGF hFG as above
theorem sphereMatrixToeplitz_inverse_defects_compact :
    IsCompactOperator ((sphereMatrixToeplitz hm G).comp (sphereMatrixToeplitz hm F) -
      ContinuousLinearMap.id ℂ (J → SphereHardySpace hm)) ∧
    IsCompactOperator ((sphereMatrixToeplitz hm F).comp (sphereMatrixToeplitz hm G) -
      ContinuousLinearMap.id ℂ (I → SphereHardySpace hm))

theorem sphereTensorToeplitz_inverse_defects_compact :
    IsCompactOperator ((sphereTensorToeplitz hm G).comp (sphereTensorToeplitz hm F) -
      ContinuousLinearMap.id ℂ (SphereHardySpace hm ⊗[ℂ] EuclideanSpace ℂ J)) ∧
    IsCompactOperator ((sphereTensorToeplitz hm F).comp (sphereTensorToeplitz hm G) -
      ContinuousLinearMap.id ℂ (SphereHardySpace hm ⊗[ℂ] EuclideanSpace ℂ I))

theorem sphereTensorToeplitz_isFredholm_of_inverse_symbols :
    (sphereTensorToeplitz hm F).IsFredholm
```

First use `ContinuousMap.ext` to identify the two bundled rectangular product symbols defined in M7a/b with the relevant constant identity functions. These equalities use `G.continuous.matrix_mul F.continuous` and `F.continuous.matrix_mul G.continuous` in their original orders. Apply `sphereMatrixToeplitz_comp_sub_compact` twice and rewrite the two identity compressions by Leaf 1. Do the same for `sphereTensorToeplitz_comp_sub_compact`. On the tensor targets use the ordinary Mathlib `ContinuousLinearMap.sub` instance with the concrete source and target spelled out when elaborating the statement, as required by M7b's verified diagnostic. A private reducible local alias of this existing instance suffices.

For the last assertion install the existing sphere Hardy completeness by identifying it with `(spherePolynomialLp hm).range.topologicalClosure` and then CP15's `completeSpace_tensorEuclidean ℂ (SphereHardySpace hm) J` and its `I` counterpart. Both are local proofs of existing completeness. Apply the published `fredholm_of_compact_parametrix` directly to the actual `T_F, T_G` and the two tensor errors just obtained, in the left/right order shown. This application is on the Hilbert tensor model. The ordinary finite product carries the supplied sup-product norm and has its own concrete two compact defects from the first statement.

The minimum is two identity theorems, two theorems returning both defects of the specified inverse on the respective models, and one use of the published Hilbert Fredholm criterion. The only symbol assumptions are pointwise two-sided inversion and the positive sphere dimension already present in the analytic model. The proposed declarations await registration and native verification.

## Final preimplementation scope

The root and original reviewer independently read the five exact signatures and the fixed Fredholm producer. Root downloaded the complete fixed FredholmParametrix file, compared every byte and its Git blob against the source, and recorded FREDHOLM_PARAMETRIX_REUSE.json. All 418 previously observed comments through 7445751160 plus the root's K10 registration 7445780956 were checked; the two identity/parametrix production paths were still absent. The last inspected main before this preparation was f7259096ee141996594fd06b59638a3c67a1639f.

The original proof direct agent is assigned M8a's two identity statements and M8b's two specified compact-defect pairs and one concrete Fredholm consequence. The generic Fredholm theorem, the chosen stable polar family, its inverse-family production and the equivariant index remain with their existing producers. No new abstract parameter inverse or generic Fredholm theory is introduced. These five sources' declarations are excluded from the already verified A10/M7 twelve-name scope and can publish only after their M7 dependencies are published.

The actual pre-registration refresh is 8baf34cc64f130b669be3ecf58c183cb5f5efed0. The root verified 1202 foreign source/control Git blobs and all 700 published owned paths. The only existing foreign Lean changes are B01 Gram-coefficient compatibility repair files, outside these imports; CP23 adds its unique Lp pullback producer and checks. Root controls and pins are unchanged. The exact five proposed signatures and dependency ownership are unchanged.
