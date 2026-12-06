# Actual bilinear readings in the cubic witness

Two anonymous checks are proposed for `CriticalEmbedding/ThirdBatch06/PhysicalCubicChecks.lean`. They consume the CubicTensor declarations at a given row family, right family and label family. The first checks the two tables of lines 1607–1608, the frozen subspace of line 1612, and the scalar witness of line 1615. The second checks the passage from all masked columns to the unmasked columns on the active labels in line 1610. [Manuscript, lines 1605–1615](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1605) · [CubicTensor blueprint](CubicTensorBlueprint.md)

## Exact anonymous signatures

```lean
import CriticalEmbedding.ThirdBatch06.CubicTensor
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Span.Defs

open scoped BigOperators
open CriticalEmbedding.ThirdBatch06

variable {K S X ρ ν J : Type*} [Field K]
  [AddCommGroup S] [Module K S] [AddCommGroup X] [Module K X]

example [Fintype ρ] [Fintype ν]
    (H : S →ₗ[K] LinearMap.BilinForm K X) (P : Submodule K X)
    (β : J → P) (b : ν → X) (m : J → K) (A : ρ → S)
    (Λ : Matrix ρ (ρ × ν) K) :
    let F : S →ₗ[K] (ν → Module.Dual K P) :=
      LinearMap.pi fun t => P.dualRestrict.comp (H.flip (b t))
    let q : J → Module.Dual K S :=
      fun j => (H.flip (β j : X)).flip (β j : X)
    let e : J → ν → Module.Dual K (ν → Module.Dual K P) :=
      fun j t => (Module.Dual.eval K P (β j)).comp (LinearMap.proj t)
    let C := cubicOuterColumns F q e m A
    (∀ Q : S, Q ∈ F.ker ↔ ∀ (t : ν) (p : P), H Q (b t) (p : X) = 0) ∧
      (∀ (a c : ρ) (t : ν) (j : J), C (a, (c, t)) j =
        m j * H (A a) (β j : X) (β j : X) * H (A c) (b t) (β j : X)) ∧
      ∀ j : J, frozenWeightedWitness F q (cubicWitnessWeights e m Λ) A j =
        ∑ a : ρ, ∑ c : ρ, ∑ t : ν,
          m j * H (A a) (β j : X) (β j : X) * H (A c) (b t) (β j : X) * Λ a (c, t)

example (H : S →ₗ[K] LinearMap.BilinForm K X) (P : Submodule K X)
    (β : J → P) (b : ν → X) (m : J → K) (A : ρ → S) :
    let F : S →ₗ[K] (ν → Module.Dual K P) :=
      LinearMap.pi fun t => P.dualRestrict.comp (H.flip (b t))
    let q : J → Module.Dual K S :=
      fun j => (H.flip (β j : X)).flip (β j : X)
    let e : J → ν → Module.Dual K (ν → Module.Dual K P) :=
      fun j t => (Module.Dual.eval K P (β j)).comp (LinearMap.proj t)
    Submodule.span K (Set.range (cubicOuterColumns F q e m A).col) =
      Submodule.span K (Set.range fun j : {j : J // m j ≠ 0} =>
        fun i : ρ × (ρ × ν) =>
          H (A i.1) (β j.1 : X) (β j.1 : X) * H (A i.2.1) (b i.2.2) (β j.1 : X))
```

## Reuse and scope

The `F` in both signatures records the entire restricted covector for each right input. Membership in its kernel tests every point of `P`, even when the given labels do not span it. The scalar equality consumes `cubicWitness_eq_transpose_mulVec` with its ordinary transpose and row-first `Function.uncurry Λ`. The finite sums use `Matrix.mulVec_apply_eq_sum` and `Fintype.sum_prod_type`. Neither check assumes finite-dimensional row or observation spaces or a finite label set. Only the witness sum requires finite row and right indices.

For the span equality each masked column is the scalar multiple by `m j` of the displayed physical column. An active mask is a unit in the field, so `Submodule.span_singleton_smul_eq` preserves that column's span. A zero mask contributes the zero submodule. The whole span is `Submodule.span_range_eq_iSup` over the labels. This applies to an empty active subtype and allows individual active physical columns to vanish. [Pinned span API](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Span/Defs.lean#L331)

In the SignedPencils interfaces, an already supplied `W₀ : Submodule K W` in a held space `W : Submodule K (LinearMap.BilinForm K X)` gives `H := W.subtype.comp W₀.subtype`. For a supplied left-kernel frame the original inclusion is `(kernelForm W C).comp (leftAt W C u).subtype`; right vectors in `rightAt W C u` coerce to `X`. The two independent probes `Checks/Pointwise.lean` and `Checks/WeakReadingLinear.lean` define the same names in `SignedPencilScratch`. Neither is needed as an import. Symmetry holds for manuscript stresses, and the displayed order of the two arguments makes the checks valid for bilinear forms over any field. The choices of frame, right pair, labels and masks, restricted Schur surjectivity, the dimension of the available variation space, and identification of a complexified geometric family are supplied by their existing owners. These are signatures for review before any native verification. [Original pointwise and cubic interfaces](../SignedPencils/Interfaces.md)
