# The cubic witness polynomial in the actual row and witness coordinates

**Proposed local leaf `T306.CP1`.** Candidate source path `CriticalEmbedding/ThirdBatch06/CubicPolynomial.lean`, namespace `CriticalEmbedding.ThirdBatch06`. This is a phase-one proposal for one definition and two theorems. Its prerequisite is the published CubicTensor specification at `c5cfc6dbc5e2a188d21c0bc52abc6ddec7a7ffe9`; the proposed implementation requires the actual verified CT producer. No production proof or Lean run is recorded here.

The fixed manuscript defines the two tables at lines 1605–1609 and tests a projective witness at line 1615. For fixed data, this leaf would give the actual scalar witness equation at each label as one coordinate polynomial. The same polynomial must work for every row table and every witness matrix. [Manuscript, lines 1605–1615](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1605)

## Proposed API

```lean
import CriticalEmbedding.ThirdBatch06.CubicTensor
import Mathlib.Algebra.MvPolynomial.Degrees

namespace CriticalEmbedding.ThirdBatch06

variable {K S Y β ν J : Type*} [Field K]
  [AddCommGroup S] [Module K S] [AddCommGroup Y] [Module K Y]
  [Fintype β] [Fintype ν]

noncomputable def cubicWitnessPolynomial (ρ : Type*) [Fintype ρ]
    (b : Module.Basis β K S) (F : S →ₗ[K] Y) (q : J → Module.Dual K S)
    (e : J → ν → Module.Dual K Y) (m : J → K) (j : J) :
    MvPolynomial ((ρ × β) ⊕ (ρ × (ρ × ν))) K

variable {ρ : Type*} [Fintype ρ]

theorem eval_cubicWitnessPolynomial
    (b : Module.Basis β K S) (F : S →ₗ[K] Y) (q : J → Module.Dual K S)
    (e : J → ν → Module.Dual K Y) (m : J → K) (j : J)
    (A : ρ → S) (Λ : Matrix ρ (ρ × ν) K) :
    MvPolynomial.eval
        (Sum.elim (fun ak : ρ × β => b.repr (A ak.1) ak.2) (Function.uncurry Λ))
        (cubicWitnessPolynomial ρ b F q e m j) =
      frozenWeightedWitness F q (cubicWitnessWeights e m Λ) A j

theorem totalDegree_cubicWitnessPolynomial
    (b : Module.Basis β K S) (F : S →ₗ[K] Y) (q : J → Module.Dual K S)
    (e : J → ν → Module.Dual K Y) (m : J → K) (j : J) :
    (cubicWitnessPolynomial ρ b F q e m j).totalDegree ≤ 3

end CriticalEmbedding.ThirdBatch06
```

The polynomial takes the row index type explicitly since the fixed inputs alone do not determine it. The caller provides the basis of the original row space only. The evaluator is the displayed `Sum.elim`, with entries of `Λ` in the same row-first order used by CubicTensor.

## Required polynomial and dependencies

Write $x_{a,s}=X(\mathrm{inl}(a,s))$ for a row-table variable and $z_{a,(c,t)}=X(\mathrm{inr}(a,(c,t)))$ for a witness variable. The indices satisfy $s\in\beta$, $a,c\in\rho$, and $t\in\nu$. For each label $j$ the construction uses two finite sums.

- $L_{j,a}=\sum_s C(q_j(b_s))x_{a,s}$.
- $R_{j,c,t}=\sum_s C(e_{j,t}(F(b_s)))x_{c,s}$.

The proposed definition is the polynomial

$$
P_j=\sum_{a,c,t} C(m_j) L_{j,a} R_{j,c,t} z_{a,(c,t)}.
$$

The unmasked score is $q_j$. The sole mask is the scalar $m_j$, so a zero mask gives the zero polynomial. A basis index, row index or right index may be empty. No finiteness assumption on $J$ is needed to construct $P_j$ or to assert an equality for all $j$. With finitely many labels this gives a finite family of equations.

| Step | Reused declarations | Exact conclusion |
| --- | --- | --- |
| Row and observation coordinates | `Module.Basis.sum_repr`, `map_sum`, `map_smul`, `MvPolynomial.eval_C`, `eval_X`, `eval_mul`, and the evaluator's sum homomorphism | Under the stated evaluator, $L_{j,a}$ is $q_j(A_a)$ and $R_{j,c,t}$ is $e_{j,t}(F(A_c))$. |
| Identification with the actual witness | `T306.CT1` (`cubicOuterColumns`, `cubicWitnessWeights`), `T306.CT2` (`cubicWitness_eq_transpose_mulVec`), `Matrix.mulVec_apply_eq_sum` | Evaluate $P_j$ first as entry $j$ of `(cubicOuterColumns F q e m A).transpose.mulVec (Function.uncurry Λ)`, then identify it by CT2 with the exact public right-hand side. This is the ordinary transpose also over $\mathbb C$. |
| Total degree | `MvPolynomial.totalDegree_C`, `totalDegree_X`, `totalDegree_mul`, `totalDegree_finsetSum_le` | Each of the two row forms and each witness indeterminate have degree at most one, the fixed mask has degree zero, and summing preserves the upper bound three. |

The pinned `Mathlib.Algebra.MvPolynomial.Degrees` imports `Rename`, which publicly imports `Eval`. The finite-basis identity is in `Mathlib/LinearAlgebra/Basis/Defs.lean`, line 258; the finite-sum degree bound is in `Mathlib/Algebra/MvPolynomial/Degrees.lean`, line 557. Both are from Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

## Geometric scope and overlap check

Keep $F,q,e,m$, the basis and the selected right-pair readings encoded in these maps fixed. Only $A$ and $\Lambda$ vary. The two theorems give the equations for a specified witness, including all zero and empty cases. For a projective witness, the caller separately imposes $\Lambda\ne0$. A statement about a changing right pair, the locus with some witness, projective elimination, dimensions of strata or a varying geometric family requires further work from the original P01.04/P01.05 owners. The conclusion uses equality of evaluations over the given field and remains valid over finite fields.

The original SignedPencils P01.04.a–c interfaces cover pair choice, surviving labels, fixed-witness codimension and the four-point parameter count. The checked Coeff/Stress modules cover detector scores and incidence maps. B01 `polynomial_eq_zero_of_sparse_evaluations` accepts an already supplied real polynomial. B10 `totalDegree_bind₁_le` and `pderiv_bind₁` act on already supplied polynomials. The registered B10 T28 `hasFDerivAt_mvPolynomial_eval` would consume this $P_j$ if a later complex-polynomial consumer needs its real derivative. This leaf adds no derivative API. [Original P01 planning](../SignedPencils/PROOF_BLUEPRINT.md) · [B10 T28 specification](../NewBatch10/MvPolynomialEvalPlan.md)

At main `eec8e0561ac6299fbdd98d447f60ca8b032091f7`, the ThirdBatch06 directory lists the CubicTensor blueprint, consumer plan and review. The refreshed Issue #1 ledger through comment `7461612688` contains B10's T28 claim. No matching claim for this fixed physical scalar polynomial was found in that ledger or in the inspected producer sources. The root coordinator still controls any registration and release.
