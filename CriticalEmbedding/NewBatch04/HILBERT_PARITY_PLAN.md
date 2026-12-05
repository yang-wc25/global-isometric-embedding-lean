# Exterior parity on the completed Hardy–Koszul space

## Scope and ownership

The candidate concerns the exterior grading in manuscript lines 1740–1747 and the assertion that the constant harmonic vector is even in line 1764. Its operator on the actual Hilbert tensor is the identity on the Hardy factor and the exterior algebra action of the negative identity on the second factor. On a blade indexed by `s` it acts by `(-1 : ℂ)^s.card`. The separate group involution in lines 1745–1747 acts on both factors and commutes with the differential. That calculation and the equivariant index are downstream.

The issue body and all 373 comments through 7444853368 were inspected. B03 reserved the finite exterior parity coordinates and the original action on those coordinates in 7443077531 (CP18), and the actual parity range projection in 7443389655 (CP19). Its explicit handoff 7444711135 assigns the concrete B04 kernel/parity interface to B04 and the index to original window 6. B04's 7444410132, 7444515495 and 7444617356 retain original window 6's parity/Fredholm/index responsibility. The original window's 103 local P02 sources include the algebraic `parityExteriorAction_eq_sign` and `parityExteriorAction_sq` in `ExteriorCharacterClosure.lean`, the exterior trace, and the Fredholm restriction and harmonic-line index interfaces. The proposed six declarations all have the B04 `HardyKoszulSpace` or its genuine vacuum in their type. The concrete six names have no producer in either the inspected public tree or the live original-window P02 and B03 source directories. Root can register this specific handoff after refreshing the ledger.

The B03 CP18/19 fixed commit is `7c9e53c85b32a9cd14019ade16807e8ee0967d7a`. The four reference sources retrieved at that commit have the following Git blobs, independently matched against the working tree.

| Module in `CriticalEmbedding.CompactParametrix` | Git blob | Role in the handoff |
|---|---|---|
| `ExteriorParity` | `434beb0f917b529a953f5039a078718e5821c74a` | Genuine parity sectors indexed by the parity of the blade cardinality. |
| `ExteriorParityTransport` | `4203ddbdf9197cb989076dcf46517d0f0cc5a429` | `exteriorParityInclusion_action` identifies the original parity-sector action with the full `exteriorHilbertOperator (ExteriorAlgebra.map (-id)).toLinearMap` on its range. |
| `ExteriorParityProjection` | `538f8504fec8b3b316c4a4cd036624760ace8940` | `sum_exteriorHilbertDegreeProjection_parity_eq_starProjection` identifies the actual range projection. It supplies the existing sector interpretation for future restrictions. |
| `ExteriorScalar` | `9ee82c0ffa86b9145b753b8b6d5b21aad8f16c03` | `exteriorPower_map_neg_id` gives the scalar on each actual exterior power, including degree zero. |

## Proposed six public declarations

The production module `CriticalEmbedding.NewBatch04.HilbertKoszulParity` has exactly two direct imports.

```lean
module

public import CriticalEmbedding.NewBatch04.HilbertVacuum
public import CriticalEmbedding.CompactParametrix.ExteriorScalar
```

`HilbertVacuum` brings in the complete B04 tensor space, its differential and its vacuum, along with CP14 through `HilbertKoszul`. The module-form source `ExteriorScalar` supplies `exteriorPower_map_neg_id`. The pinned CP18/19 files `ExteriorParityTransport` and `ExteriorParityProjection` use legacy imports without a `module` header. The earlier `ContinuationAll` query exposed the incompatibility with public imports from a module-form source. These files document the handoff independently of the production import graph. In particular, the second factor in `hilbertKoszulParity` is literally the operator on the right of `exteriorParityInclusion_action`; original window 6 can cite that existing CP18 identity and the CP19 range projection from its compatible consumer.

Use namespace `CriticalEmbedding.NewBatch04`, open `CriticalEmbedding.CompactParametrix` and the `TensorProduct` scope, and install `hardyKoszulSpace_complete` locally as in `HilbertKoszul`. The object below uses exactly the full-fiber CLM on the right of CP18's already published transport equation.

```lean
def hilbertKoszulParity (m : ℕ) : HardyKoszulSpace m →L[ℂ] HardyKoszulSpace m :=
  TensorProduct.mapL (ContinuousLinearMap.id ℂ (HardySpace m))
    (exteriorHilbertOperator
      (ExteriorAlgebra.map (-(LinearMap.id : Module.End ℂ (Fin m → ℂ)))).toLinearMap)

theorem hilbertKoszulParity_adjoint (m : ℕ) :
    (hilbertKoszulParity m).adjoint = hilbertKoszulParity m

theorem hilbertKoszulParity_square (m : ℕ) :
    (hilbertKoszulParity m).comp (hilbertKoszulParity m) =
      ContinuousLinearMap.id ℂ (HardyKoszulSpace m)

theorem hilbertKoszulParity_delta (m : ℕ) :
    (hilbertKoszulParity m).comp (hilbertKoszulDelta m) =
      -((hilbertKoszulDelta m).comp (hilbertKoszulParity m))

theorem hilbertKoszulParity_dirac (m : ℕ) :
    (hilbertKoszulParity m).comp (hilbertKoszulDirac m) =
      -((hilbertKoszulDirac m).comp (hilbertKoszulParity m))

theorem hilbertKoszulParity_vacuum (m : ℕ) :
    hilbertKoszulParity m (hardyKoszulVacuum m) = hardyKoszulVacuum m
```

## Proof dependencies and sign checks

1. Write `A = ExteriorAlgebra.map (-LinearMap.id)` and `U = exteriorHilbertOperator A.toLinearMap` locally. For a blade `s`, express the genuine `exteriorBladeBasis m s` as the coercion of `(Pi.basisFun ℂ (Fin m)).exteriorPower s.card` on `Set.powersetCard.ofCard rfl` by `ExteriorAlgebra.basis_eq_coe_basis`. Rewrite `A` on this degree using `← exteriorPower.coe_map` and `exteriorPower_map_neg_id`. The resulting column is the same basis vector multiplied by the real sign `(-1 : ℂ)^s.card`. For `LinearMap.toMatrix`, `LinearMap.toMatrix_apply` and basis representation give the diagonal matrix of those signs; `Matrix.diagonal_conjTranspose` fixes it. CP14 `exteriorHilbertOperator_adjoint_of_toMatrix` applied to this single operator twice gives `U.adjoint = U`. Then `TensorProduct.adjoint_mapL` with the identity on Hardy gives the first tensor theorem. CP19 already interprets the projections onto the two signs.
2. `ExteriorAlgebra.map_comp_map` and `ExteriorAlgebra.map_id` give `A (A ω) = ω`, since the negative linear identity composed with itself is the identity. Transport by `exteriorHilbertOperator_apply_equiv` using surjectivity of `exteriorHilbertEquiv`, then apply `← TensorProduct.mapL_comp` and `TensorProduct.mapL_id_id`. Finite-factor completeness is already supplied by the local instance.
3. For the creation operator `W_j`, multiplication preservation of `A` and `ExteriorAlgebra.map_apply_ι` give `A (ι(e_j) * ω) = -(ι(e_j) * A ω)`; transport through the same `exteriorHilbertEquiv`. Taking the actual adjoint of `U.comp W_j = -(W_j.comp U)` gives `C_j.comp U = -(U.comp C_j)`, by `ContinuousLinearMap.adjoint_comp`, `map_neg`, `U.adjoint = U`, and CP14 `exteriorHilbertOperator_adjoint_creation`. Negating this equality gives the orientation needed for `U.comp C_j`. Use tensor extensionality on `x ⊗ₜ v`, `TensorProduct.mapL_tmul`, `hilbertKoszulDelta_tmul`, `map_sum` and `TensorProduct.tmul_neg` to obtain the exact oddness of the bounded differential. All preceding fiber calculations can stay private.
4. Apply the same adjoint operation to the proved oddness of the differential and use self-adjointness of `hilbertKoszulParity`. This gives oddness of the adjoint differential; adding the two identities gives oddness of `hilbertKoszulDirac = δ + δ†`. The steps are equalities of bounded operators, so they hold on the entire complete space.
5. Unfold `hardyKoszulVacuum`, apply `TensorProduct.mapL_tmul` and `exteriorHilbertOperator_apply_equiv`, then use `A.map_one`. This yields sign +1 directly on the actual constant vacuum for every dimension. At `m = 0`, the sole blade is empty, its sign is +1, and the differential sum is empty.

The unique normalized derivative, compact square, kernel, original parity traces, and generic Fredholm/index results remain separate inputs or later consumers. The proposed source and its six-target audit await registration and actual Lean verification.
