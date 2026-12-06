# Complex square scores on a prescribed stress subspace

One prospective anonymous check carries the actual square evaluations of a specified real bilinear-form family to the complex dual of the stress space and then to the dual of any given complex subspace. The nominated labels are the same on both sides. The equality of individual functionals is stated independently of the real spanning premise.

## Exact candidate header

```lean
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Dual.BaseChange

open scoped TensorProduct

example {W X J : Type*}
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [AddCommGroup X] [Module ℝ X]
    (H : W →ₗ[ℝ] LinearMap.BilinForm ℝ X) (β : J → X)
    (S : Submodule ℂ (ℂ ⊗[ℝ] W)) :
    let L : ℂ →ₗ[ℂ] LinearMap.BilinForm ℂ ℂ :=
      LinearMap.toSpanSingleton ℂ (LinearMap.BilinForm ℂ ℂ) (LinearMap.mul ℂ ℂ)
    let HC : (ℂ ⊗[ℝ] W) →ₗ[ℂ] LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] X) :=
      (LinearMap.BilinForm.tensorDistrib ℝ ℂ).comp
        (TensorProduct.AlgebraTensorModule.map L H)
    let βC : J → ℂ ⊗[ℝ] X := fun j => (1 : ℂ) ⊗ₜ[ℝ] (β j)
    let qR : J → Module.Dual ℝ W := fun j => (H.flip (β j)).flip (β j)
    let qC : J → Module.Dual ℂ (ℂ ⊗[ℝ] W) := fun j => (HC.flip (βC j)).flip (βC j)
    (∀ j, qC j = Module.Dual.baseChange ℂ (qR j)) ∧
      (Submodule.span ℝ (Set.range qR) = ⊤ →
        Submodule.span ℂ (Set.range qC) = ⊤ ∧
          Submodule.span ℂ (Set.range fun j => S.dualRestrict (qC j)) = ⊤)
```

## Source interfaces

1. **Evaluate the actual form.** The specified `L z` is multiplication in ℂ scaled by `z`. `TensorProduct.AlgebraTensorModule.map_tmul` sends `z ⊗ w` to `L z ⊗ H w`. With the two label inputs `1 ⊗ β j`, `LinearMap.BilinForm.tensorDistrib_tmul` returns `(H w (β j) (β j)) • (L z 1 1)`, which is `z * (qR j w : ℂ)` by `Complex.real_smul` and commutativity. This is ordinary complex bilinear evaluation in both slots. [Map on pure tensors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/TensorProduct/Tower.lean#L181-L190) · [Bilinear forms on two pure tensors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/BilinearForm/TensorProduct.lean#L108-L119)
2. **Identify the functional.** `Module.Dual.baseChange_apply_tmul` evaluates the target as `(qR j w) • z`. Agreement of the two complex-linear functionals at every `1 ⊗ w` suffices by `hW.algHom_ext`, where `hW := TensorProduct.isBaseChange ℝ W ℂ`. Pure-tensor evaluation and this first identification work for any real row space. [Dual scalar extension](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Dual/BaseChange.lean#L41-L48) · [Generator extensionality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/IsTensorProduct.lean#L368-L392)
3. **Transport the given real span.** `E := hW.dual.equiv` identifies `ℂ ⊗[ℝ] Module.Dual ℝ W` with the complex dual of `ℂ ⊗[ℝ] W`. The finite-dimensional real hypothesis supplies the finite and free instances used by `IsBaseChange.dual`. By `IsBaseChange.equiv_tmul`, `E (1 ⊗ qR j) = hW.toDual (qR j)`; its value on `1 ⊗ w` is `↑(qR j w)` by `hW.toDual_comp_apply`. Step 2 and the same generator test therefore identify it with the actual `qC j`. Apply `Submodule.baseChange_span (R := ℝ) ℂ (Set.range qR)` and `Submodule.baseChange_top` to the real hypothesis. The pure score tensors span the full tensor dual. `Submodule.map_span` along `E.toLinearMap` gives the first complex span. [Dual comparison](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Dual/BaseChange.lean#L69-L134) · [Equivalence on a pure tensor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/IsTensorProduct.lean#L396-L410) · [Base change of top and span](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/TensorProduct/Tower.lean#L847-L864)
4. **Restrict to the supplied complex subspace.** `Subspace.dualRestrict_surjective (W := S)` makes the image of the full complex dual equal to `⊤` by `Submodule.map_top` and `LinearMap.range_eq_top_of_surjective`. Apply `Submodule.map_span` and identify the image of the labeled range by `Set.range_comp'`. For `s : S` the restricted functional is exactly `HC (s : ℂ ⊗[ℝ] W) (βC j) (βC j)` by `Submodule.dualRestrict_apply`. Equivalently one can map the tensor span directly through the surjection `S.dualRestrict.comp E.toLinearMap`. [Map of a span](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Span/Basic.lean#L73-L75) · [Dual restriction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Dual/Lemmas.lean#L498-L505) · [Restricted evaluation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Dual/Defs.lean#L323-L332)

The three imports were checked against the public source import graph at Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. In particular the bilinear-form tensor-product module brings in `Dual.Lemmas` and `FiniteDimensional.Defs`. The header imposes no finiteness of `J` or `X`, independence or spanning of the vectors `β j`, symmetry or injectivity of `H`, or real descent for `S`. The needed spanning premise concerns precisely the specified **unmasked square functionals**. A surviving label subfamily can be substituted when the original producer supplies this premise for that subfamily. The actual held kernel identification, erasure bound, choice and count of survivors and geometric incidence estimate remain with SignedPencils P01.04.b and its dependencies. [Original dependency](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/808c645bc5e823720b2b890875630906ad3ab32d/CriticalEmbedding/SignedPencils/PROOF_BLUEPRINT.md#L274-L276) · [Election handoff](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/ba435ad3c1dc87394be85d8b3d03207254fa402e/CriticalEmbedding/ThirdBatch06/CubicExistingElectionReuse.md)

This phase-one statement is registered as T306.SQ1 in Issue #1 comment 7463815818. The reserved source is ComplexSquareScoreChecks.lean, with one anonymous check and zero new public declarations. The complete declaration is published and fully read back before any proof body is written. No native elaboration accompanies this specification.
