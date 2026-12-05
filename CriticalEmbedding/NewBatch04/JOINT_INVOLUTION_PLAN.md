# Two sign actions on the actual Hardy–Koszul tensor

Manuscript lines 1740–1747 distinguish the exterior grading from the diagonal group action. K8 supplies the exterior grading `Γ = 1 ⊗ Λ(−id)` and its anticommutation with `δ` and `D`. The proposed K9 supplies the action `Θ = τ_H ⊗ Λ(−id)` on the same space, where `τ_H` multiplies the normalized Hardy coefficient in degree `k` by `(-1 : ℂ)^k`. Both factors change sign across the differential, so `Θ` commutes with it. Both factors fix the vacuum.

## Fixed-source reuse and ownership

Checked main `a78925621a872a7cc10eb515455729c00f09db8e` and all 388 Issue 1 comments through `7445140602`. B03's `7444711135` identifies the two actions separately and reserves the concrete group/kernel connection for B04. K8's `7444943238` claims only `Γ` and its six public interfaces, with the joint action downstream. Searches of the published project Lean sources and the live original P02 (103 Lean files) and B03 CompactParametrix (40 Lean files) trees found no definition of a parity multiplier on the B04 `HardySpace` or the concrete joint `Θ`. B03's `ExteriorScalar` and CP18/19 describe the exterior representation, and a B03 consumer tests compactness of an existing Hardy commutator. P02's exterior parity action and its `FredholmSignSectors`, `FredholmInvolution` and `FredholmTraceSector` concern the representation and restriction/index calculus. Those existing interfaces stay with their producers.

## K9a: coefficient involution

`HardyDegreeInvolution.lean` would use `module` and `public import CriticalEmbedding.NewBatch04.HardyModel`. Its seven declarations, all in `CriticalEmbedding.NewBatch04`, require no positive-dimensional hypothesis.

```lean
def hardyDegreeInvolution (m : ℕ) : HardySpace m →L[ℂ] HardySpace m :=
  weightedDiagonal (fun a : HardyIndex m => (-1 : ℂ) ^ degree a) 1 zero_le_one
    (fun a => by simp)

theorem hardyDegreeInvolution_apply {m : ℕ} (x : HardySpace m) (a : HardyIndex m) :
  hardyDegreeInvolution m x a = (-1 : ℂ) ^ degree a * x a

theorem hardyDegreeInvolution_single {m : ℕ} (a : HardyIndex m) (z : ℂ) :
  hardyDegreeInvolution m (lp.single 2 a z) = lp.single 2 a ((-1 : ℂ) ^ degree a * z)

theorem hardyDegreeInvolution_norm_le (m : ℕ) : ‖hardyDegreeInvolution m‖ ≤ 1

theorem hardyDegreeInvolution_adjoint (m : ℕ) :
  (hardyDegreeInvolution m).adjoint = hardyDegreeInvolution m

theorem hardyDegreeInvolution_square (m : ℕ) :
  (hardyDegreeInvolution m).comp (hardyDegreeInvolution m) = ContinuousLinearMap.id ℂ (HardySpace m)

theorem hardyDegreeInvolution_shift {m : ℕ} (j : Fin m) :
  (hardyDegreeInvolution m).comp (hardyShift j) = -((hardyShift j).comp (hardyDegreeInvolution m))
```

`weightedDiagonal_apply`, `_single`, and `_norm_le` are in `L2Operators.lean`. The weights have norm one by `norm_pow`, `norm_neg`, `norm_one`. For self-adjointness use the coefficient test in `DegreeProjections.lean:67`: `adjoint_inner_right (lp.single 2 a 1) x`, then `lp.inner_single_left` and conjugation of the real sign. For the square, `ContinuousLinearMap.ext` and `lp.ext` reduce to squaring the sign; `neg_one_pow_eq_or ℂ (degree a)` gives the two elementary cases. For the shift use `lp.ext_continuousLinearMap` at `p=2` as in `HardyModel.lean`, `hardyShift_single`, `hardyDegreeInvolution_single`, `degree_raise` and `pow_succ`. The new exponent is `degree a + 1`. The scalar shift weight is the already proved coefficient of `hardyShift j`. For `m=0` there is only the degree-zero coefficient, so `τ_H = 1` and the `j : Fin 0` statement is vacuous.

## K9b: commuting joint operator

`HilbertKoszulJointInvolution.lean` would publicly import `HardyDegreeInvolution` and `HilbertKoszulParity`, both module-form. As in K8, `open CriticalEmbedding.CompactParametrix` and install `hardyKoszulSpace_complete` as a local instance. The second tensor factor below is the exact full-fiber action appearing in K8. Seven proposed public declarations suffice, including commutation with the grading, which permits the group action to restrict to its eigenspaces.

```lean
def hilbertKoszulJointInvolution (m : ℕ) : HardyKoszulSpace m →L[ℂ] HardyKoszulSpace m :=
  TensorProduct.mapL (hardyDegreeInvolution m)
    (exteriorHilbertOperator
      (ExteriorAlgebra.map (-(LinearMap.id : Module.End ℂ (Fin m → ℂ)))).toLinearMap)

theorem hilbertKoszulJointInvolution_adjoint (m : ℕ) :
  (hilbertKoszulJointInvolution m).adjoint = hilbertKoszulJointInvolution m

theorem hilbertKoszulJointInvolution_square (m : ℕ) :
  (hilbertKoszulJointInvolution m).comp (hilbertKoszulJointInvolution m) =
    ContinuousLinearMap.id ℂ (HardyKoszulSpace m)

theorem hilbertKoszulJointInvolution_parity (m : ℕ) :
  (hilbertKoszulJointInvolution m).comp (hilbertKoszulParity m) =
    (hilbertKoszulParity m).comp (hilbertKoszulJointInvolution m)

theorem hilbertKoszulJointInvolution_delta (m : ℕ) :
  (hilbertKoszulJointInvolution m).comp (hilbertKoszulDelta m) =
    (hilbertKoszulDelta m).comp (hilbertKoszulJointInvolution m)

theorem hilbertKoszulJointInvolution_dirac (m : ℕ) :
  (hilbertKoszulJointInvolution m).comp (hilbertKoszulDirac m) =
    (hilbertKoszulDirac m).comp (hilbertKoszulJointInvolution m)

theorem hilbertKoszulJointInvolution_vacuum (m : ℕ) :
  hilbertKoszulJointInvolution m (hardyKoszulVacuum m) = hardyKoszulVacuum m
```

| Proof edge | Source and calculation |
| --- | --- |
| `Θ = AΓ = ΓA` | Keep `A := TensorProduct.mapL (hardyDegreeInvolution m) (ContinuousLinearMap.id ℂ (ExteriorHilbert m))` local. `TensorProduct.mapL_comp` and the identity laws prove both factorizations with the actual K8 `Γ`. The scalar identity acts on the opposite tensor factor. |
| Self-adjoint involution and grading commutation | `TensorProduct.adjoint_mapL`, `mapL_comp`, and `mapL_id_id` give `A†=A`, `A²=1` by K9a. Use the public `hilbertKoszulParity_adjoint` and `_square`, then `AΓ=ΓA`. This reuses K8 without accessing its private exterior matrix calculations. |
| The Hardy-factor lift anticommutes with `δ` | Test `Aδ = −δA` by `TensorProduct.ext'` and `hilbertKoszulDelta_tmul`. In each term `TensorProduct.mapL_tmul` leaves the exterior contraction unchanged. `hardyDegreeInvolution_shift` supplies the minus on the Hardy vector. `TensorProduct.neg_tmul` and `Finset.sum_neg_distrib` extract it. |
| `Θδ=δΘ`, then `ΘD=DΘ` | Combine `Aδ=−δA` with K8 `hilbertKoszulParity_delta` and `Θ=AΓ`. Taking the genuine adjoint of `Θδ=δΘ` gives commutation with `δ†` by `ContinuousLinearMap.adjoint_comp` and self-adjointness of `Θ`. Add the two identities using the definition `D=δ+δ†`. This applies on the whole complete tensor space. |
| Vacuum and sector handoff | K7c identifies the vacuum as the constant Hardy single with the empty exterior blade. K8 `hilbertKoszulParity_vacuum` fixes it; the Hardy single is fixed by the degree-zero sign. Thus `Θ` fixes the actual vacuum, also in dimension zero. Commutation with `Γ` permits later use of P02's `signSector` and `signRestriction` in a legacy-compatible consumer. |

The production import graph requires no legacy P02 or CP18/19 module: K9a needs only `HardyModel`, and K9b needs K8's module-form public facts plus K9a. The finite sign sectors, Fredholm trace, and index are later consumers. A sphere-side identity with pullback by the antipodal map would additionally require the actual measure-preserving rotation, its induced L² operator, invariance of the closed Hardy space, and equality under the published spherical unitary. That identity and any corresponding conjugacy of continuous Toeplitz symbols remain future work.

This draft records proposed interfaces. Their first implementation must follow root registration and exact native declaration checks. The draft introduces no producer or compilation claim.
