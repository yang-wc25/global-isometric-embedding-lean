# Whole-plane freezing on the original complexified terminal labels

Proposed path `CriticalEmbedding/ThirdBatch06/WholePComplexReadingsChecks.lean`. One anonymous check. The same complex right family is used on both sides. The left-hand side is equality of the complete table used by `frozenWitnessJointFiber`; the right-hand side evaluates the actual bilinear family on every original terminal generator, with no mask factor. [Fixed manuscript, lines 1605–1615](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1605-L1615) · [Physical reading specification](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/ba435ad3c1dc87394be85d8b3d03207254fa402e/CriticalEmbedding/ThirdBatch06/PhysicalCubicConsumerPlan.md)

## Exact anonymous signature

```lean
import Mathlib.LinearAlgebra.Complex.Module

open scoped TensorProduct

example {X S ρ ν J : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup S] [Module ℂ S]
    (P : Submodule ℝ X) (β : J → P)
    (hβ : Submodule.span ℝ (Set.range β) = ⊤)
    (H : S →ₗ[ℂ] LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] X))
    (b : ν → ℂ ⊗[ℝ] X) (A B : ρ → S) :
    let PC := P.baseChange ℂ
    let F : S →ₗ[ℂ] (ν → Module.Dual ℂ PC) :=
      LinearMap.pi fun t => PC.dualRestrict.comp (H.flip (b t))
    F.compLeft ρ A = F.compLeft ρ B ↔
      ∀ (a : ρ) (t : ν) (j : J),
        H (A a) (b t) ((1 : ℂ) ⊗ₜ[ℝ] (β j : X)) =
          H (B a) (b t) ((1 : ℂ) ⊗ₜ[ℝ] (β j : X))
```

## Dependencies for the proof

| Step | Data and existing declarations | Result |
| --- | --- | --- |
| 1. Recover the real ambient span | Apply `Submodule.span_range_subtype_eq_top_iff P (fun j => (β j).property)` to the family j↦(β j:X) and hβ, taking the forward implication. | With s = range(j↦(β j:X)), span ℝ s = P. |
| 2. Identify the same generators after extension | In the ambient space apply `Submodule.baseChange_span (R := ℝ) ℂ s` to Step 1 and use `Set.range_comp'`. | PC = span ℂ (range(j↦1⊗(β j:X))). Each pure generator belongs to PC, also directly by `Submodule.tmul_mem_baseChange_of_mem`. |
| 3. Evaluate a table equality | Evaluate the equality of `F.compLeft ρ` tables at a, at t, and then at the subtype element of PC given by 1⊗(β j:X) and its membership proof from Step 2. The defining `LinearMap.pi`, flip and `Submodule.dualRestrict_apply` evaluate the original H. | The required unweighted mixed-entry equality for every a,t,j. |
| 4. Recover the entire table | Fix a and t. The two ambient complex-linear functionals are H(A a)(b t) and H(B a)(b t). The label equalities give `Set.EqOn` on the range in Step 2. Use `LinearMap.eqOn_span` at each p:PC via p.property. Extensionality on the two duals, the right family and the row family gives the left-hand side. | Equality of all p-readings, including for nonreal bₜ and for a complex row module having no prescribed real form. |

## Import and scope checks

At Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, the public import closure of `Mathlib.LinearAlgebra.Complex.Module` includes `LinearAlgebra.TensorProduct.Tower` via Matrix.ToLin, Algebra.Module.Projective, TensorProduct.Basis and TensorProduct.Lift. It also includes Span.Basic via Algebra.Algebra.RestrictScalars and Algebra.Algebra.Tower, and Pi, Dual.Defs and BilinearMap via Matrix.ToLin. Complex.Module provides the real algebra instance on ℂ and Basic.Complex.Basic supplies its field. The `TensorProduct` scope supplies both tensor notations. The single direct import covers all declarations used by the four-step proof at this pin. This is a public-source dependency check. [Complex module imports and real algebra](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Complex/Module.lean#L8-L103) · [Submodule.baseChange_span](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/TensorProduct/Tower.lean#L862-L873) · [Subtype span conversion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Span/Basic.lean#L473-L476) · [eqOn_span](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Span/Basic.lean#L849-L854)

The conclusion uses all unweighted terminal labels. Substituting a masked subfamily would require that very subfamily to span P. The signature allows every index type and module dimension, and it uses a given complex H and b. The construction of H from actual real stresses, real measurement descent, restricted Schur surjectivity, choice of b and the selected-label erasure argument remain with SignedPencils P01.01.a and P01.04.a/b. The coordinator refreshes the shared Issue claim table before registering this local consumer. This proposal adds no proof body or claim and has not been elaborated. [Original owner allocation](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/ba435ad3c1dc87394be85d8b3d03207254fa402e/CriticalEmbedding/SignedPencils/PROOF_BLUEPRINT.md#L262-L276)
