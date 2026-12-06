# Actual cubic columns and the frozen witness

Phase-one proposal for `CriticalEmbedding/ThirdBatch06/CubicTensor.lean`. No production file or new Lean command was created when drafting these headers. Mathematical source: fixed TeX lines 1605–1615, especially the witness equation in line 1615. Matrix algebra is over a commutative field, allowing the manuscript's complexified real pencil and a real instance. Source for the new witness call is the actual registered `FrozenWitness` package, strict source SHA256 `c12fea5e628f45a836b317002f1a35be010ddc63ce98b47127aa7850ba12c6df`.

## Local edges

| Step | Inputs | Result |
| --- | --- | --- |
| T1 | Actual F,q,e,m,A | One matrix C whose j-th column is the masked outer product of the square and frozen linear readings |
| T2 | The same e,m, and the nominated matrix Λ | The actual labelwise dual weights fed to F1, for every frozen table t |
| T3 | T1, T2, F1 | Direct equality of the *whole* nonlinear witness reading with the ordinary transpose of C times the uncurried Λ |
| T4 | T3, Mathlib matrix rank and rank–nullity | Exact kernel dimension of that transpose and equivalence between full column span and the absence of a nonzero witness for that same frozen reading |

## Exact candidate headers

```lean
import CriticalEmbedding.ThirdBatch06.FrozenWitness
import Mathlib.LinearAlgebra.Matrix.Rank

namespace CriticalEmbedding.ThirdBatch06

open scoped BigOperators

variable {K S Y ρ ν J : Type*} [Field K]
  [AddCommGroup S] [Module K S] [AddCommGroup Y] [Module K Y]

def cubicOuterColumns (F : S →ₗ[K] Y) (q : J → Module.Dual K S)
    (e : J → ν → Module.Dual K Y) (m : J → K) (A : ρ → S) :
    Matrix (ρ × (ρ × ν)) J K :=
  fun i j => m j * q j (A i.1) * e j i.2.2 (F (A i.2.1))

def cubicWitnessWeights [Fintype ρ] [Fintype ν]
    (e : J → ν → Module.Dual K Y) (m : J → K) (Λ : Matrix ρ (ρ × ν) K) :
    J → (ρ → Y) → Module.Dual K (ρ → K) :=
  fun j t => ∑ a : ρ,
    (m j * ∑ k : ρ × ν, Λ a k * e j k.2 (t k.1)) •
      (LinearMap.proj a : Module.Dual K (ρ → K))

theorem cubicWitness_eq_transpose_mulVec [Fintype ρ] [Fintype ν]
    (F : S →ₗ[K] Y) (q : J → Module.Dual K S)
    (e : J → ν → Module.Dual K Y) (m : J → K) (A : ρ → S)
    (Λ : Matrix ρ (ρ × ν) K) :
    frozenWeightedWitness F q (cubicWitnessWeights e m Λ) A =
      (cubicOuterColumns F q e m A).transpose.mulVec (Function.uncurry Λ)

theorem cubicWitness_kernel_finrank_and_span_iff [Fintype ρ] [Fintype ν] [Fintype J]
    (F : S →ₗ[K] Y) (q : J → Module.Dual K S)
    (e : J → ν → Module.Dual K Y) (m : J → K) (A : ρ → S) :
    let C := cubicOuterColumns F q e m A
    let W := C.transpose.mulVecLin
    Module.finrank K W.ker + C.rank = Fintype.card ρ ^ 2 * Fintype.card ν ∧
      (Submodule.span K (Set.range C.col) = ⊤ ↔
        ∀ Λ : Matrix ρ (ρ × ν) K,
          frozenWeightedWitness F q (cubicWitnessWeights e m Λ) A = 0 → Λ = 0)

end CriticalEmbedding.ThirdBatch06
```

The linear map `W=C.transpose.mulVecLin` is definitionally the forward linear map of `Matrix.toLin' C.transpose` by Mathlib's `Matrix.toLin'_apply'`; using its forward constructor avoids an otherwise unused typeclass `DecidableEq (ρ × (ρ × ν))` required by the bidirectional equivalence `Matrix.toLin'`. No restriction on the dimension of the row space S or observation space Y enters the conclusion. Zero masks and empty finite label, row, or right index types are allowed. T3 does not require finite J. In the intended r=96 and right-pair case ν=Fin 2, the right side of T4 is 2r².

## Algebra and existing imports

Expand F1's actual expression from `FrozenWitness.lean`, with T2 evaluated at `t=F.compLeft ρ A`. For each j the value is

```
∑ a, (m j * ∑ k, Λ a k * e j k.2 (F (A k.1))) * q j (A a).
```

Distribute the scalar and group terms over `(a,k)`. Each term is precisely `C (a,k) j * (Function.uncurry Λ) (a,k)` by commutativity in K. `Fintype.sum_prod_type` and `Matrix.mulVec_apply_eq_sum` give T3. The mask is incorporated once per column, or equivalently once in its witness weight, and no conjugations occur. Here q is the **unmasked** square reading.

Set I=ρ×(ρ×ν). `W.finrank_range_add_finrank_ker` has right side `finrank K (I → K) = card I`. Mathlib's `Matrix.rank` is defined through the range of `mulVecLin`, and `Matrix.rank_transpose` identifies its dimension with C.rank. Expand the product cardinalities and rearrange them for the first conjunct. For the second, use `Matrix.range_mulVecLin`, `Matrix.mulVec_surjective_iff_rank_eq_card` (or `Matrix.rank_eq_finrank_span_cols` and `Submodule.eq_top_of_finrank_eq`) to identify full span with C.rank=card I. By the preceding dimension identity this is equivalent to `W.ker = ⊥`, using `Submodule.finrank_eq_zero`. `Matrix.ker_mulVecLin_eq_bot_iff` identifies this with vanishing only on the zero vector. For Λ use `Function.uncurry Λ`; conversely any v:I→K is obtained from Λ(a,k)=v(a,k). Apply T3 to that exact Λ in both directions. No generic rank criterion is reproved as a separate public result.

Pinned Mathlib definitions directly checked at `Mathlib/LinearAlgebra/Matrix/ToLin.lean` (339, 343, 389, 417), `Mathlib/Data/Matrix/Mul.lean` (723), and `Mathlib/LinearAlgebra/Matrix/Rank.lean` (411, 568, 591). The real/Hermitian Gram construction of B06 is a different downstream operator. P01.04.b's actual choice of labels and frozen score rank, P01.04.c's four-point witness budget and P04.01's common sphere variation remain with their original producers.

## Checks for a future independent audit

- With ρ=ν=J=Unit over ℂ, take F=q=id, e(z)=i·z, m=1, A=1, Λ=1. The witness is i. Conjugate-transposing C instead gives −i. With the same data and m=0, C and the witness vanish, W.ker has dimension one, and full column span fails.
- For two real rows and one right index/label, take S=ℝ², Y=ℝ, F=first, q=second, e=id, m=−2, and rows (3,1),(5,2). C has ordered entries −6,−10,−12,−20. A witness supported at (a,c)=(0,1) evaluates to −10; swapping the two left indices gives −12.
- Empty row or right index gives an empty matrix-row index I. Then both the span and the no-nonzero-witness criteria hold and their common dimension is zero, including when J is empty. If I is nonempty and J is empty, both criteria fail. No nonemptiness assumptions should be added to the proof.
