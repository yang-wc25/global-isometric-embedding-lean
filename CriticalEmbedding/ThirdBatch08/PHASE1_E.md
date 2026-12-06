# Phase-one candidate for a real change of the two ordered physical columns

The proposed producer compares the two existing physical Gram readings and the existing signed-root ratio when the same real change of frame acts on the position and forcing tables. The ratio is preserved if the transition has positive determinant and inverted if the determinant is negative. These are pointwise statements in the internal two-column space of manuscript lines 1944–1957. The proposed files are `CriticalEmbedding/ThirdBatch08/OrientedPhysicalGram.lean` and `CriticalEmbedding/ThirdBatch08/OrientedPhysicalGramChecks.lean`.

## Single public declaration

The full file below fixes the import, namespace, theorem name and complete type. Its 728 UTF-8 bytes, including the final LF, have SHA-256 `00125684e9d8a5eb23551f5070bfff047ffab2d73719c9a2ccb184d6b265ee45`, Git blob `388dce8f6364c4873dbf15b9006107ccc42ccac0`. The final source may place private proof helpers between the namespace and this theorem. The public declaration and all other public names are fixed by this candidate.

```lean
import CriticalEmbedding.NewBatch06.PhysicalPairRestriction

open CriticalEmbedding.NewBatch06

namespace CriticalEmbedding.ThirdBatch08

theorem phaseRowGram_real_change_signed_ratio
    {ι : Type*} [Fintype ι] (X F : Matrix ι (Fin 2) ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (hd : 0 < (phaseRowGram X F).det.re) :
    let P := A.map Complex.ofReal
    let T := phaseRowGram X F
    let T' := phaseRowGram (X * P) (F * P)
    (T' 0 1).im = A.det * (T 0 1).im ∧
      T'.det.re = A.det ^ 2 * T.det.re ∧
      spectralRatio (T' 0 1).im T'.det.re =
        if 0 < A.det then spectralRatio (T 0 1).im T.det.re
        else (spectralRatio (T 0 1).im T.det.re)⁻¹

end CriticalEmbedding.ThirdBatch08
```

Only `[Fintype ι]` is required. The phase contraction sums over $ι$, the $2\times2$ determinant has its standard `Fin 2` instances, and casting real matrix entries uses `Complex.ofReal`. The theorem is propositional and requires no `Nonempty ι`, `DecidableEq ι`, square ambient data, invertibility witness as a bundled linear equivalence, or graph/Hessian argument. The matrix $A$ in both factors is literally the same binder. The transformed and original scalars use the same two named local matrices $T'$ and $T$ throughout.

`PhysicalPairRestriction` is an ordinary legacy import that supplies `phaseRowGram_mul` and the Hermitian proof through `ConjugateInertia`. Through `PhysicalGram → GramTransport → GramEigenvaluePair → SpectralRatio` it also supplies the three existing scalar definitions, sign lemmas and square-root identities. One ordinary import therefore suffices for the intended producer. The branch uses a single `if` expression so either sign can immediately rewrite the computed ratio in a downstream equality or germ. With $\det A\ne0$ its second branch is exactly the negative-determinant case.

## Proof dependency graph

| Node | Depends on | Derivation |
|---|---|---|
| 1. Actual congruence | Existing B06 | Apply `phaseRowGram_mul X F P` once to obtain $T'=P^*TP$. Invoke `phaseRowGram_isHermitian X F` for $T$ and the two imaginary diagonals and conjugate off-diagonal. Both facts already hold independently of the Gram determinant or the new frame determinant. |
| 2. Imaginary entry | Node 1 | Write $A=\left(\begin{smallmatrix}u&v\\ w&z\end{smallmatrix}\right)$. In the $(0,1)$ entry of $P^*TP$ the real coefficients give $uv\Im T_{00}+uz\Im T_{01}+wv\Im T_{10}+wz\Im T_{11}$. This is $(uz-vw)\Im T_{01}$. The two finite sums can be evaluated with `Matrix.mul_apply` and `Fin.sum_univ_two`. `Matrix.IsHermitian.apply` implies $\Im T_{00}=\Im T_{11}=0$ and $\Im T_{10}=-\Im T_{01}$. `Matrix.det_fin_two` identifies the real factor. |
| 3. Real determinant | Node 1 | `Matrix.det_mul` twice and `Matrix.det_conjTranspose` give $\det T'=\overline{\det P}\det T\det P$. `Complex.ofRealHom.map_det A` and the entrywise map identify $\det P=(\det A:\mathbb C)$. Taking the real part yields $(\det A)^2(\det T).\mathrm{re}$. This computation does not need $T$ Hermitian. |
| 4. Common radical and root signs | B06 and real square-root algebra | Put $\delta=\det A$, $a=\Im T_{01}$, $d=(\det T).\mathrm{re}>0$. Factor the new radicand as $\delta^2(a^2+d)$. `Real.sqrt_mul (sq_nonneg δ) _` and `Real.sqrt_sq_eq_abs` give the common radical $\lvert\delta\rvert\sqrt{a^2+d}$. B06 `spectralPlus_pos` and `spectralMinus_neg` give the strict signs and all reciprocal side conditions. |
| 5. Positive and negative transitions | Node 4 | If $\delta>0$, the new ordered signed roots are $(\delta\lambda_+,\delta\lambda_-)$. If $\delta<0$, they are $(\delta\lambda_-,\delta\lambda_+)$. Divide the positive root by the absolute negative root as in `spectralRatio`. The factors cancel in the first case. In the second case one gets $\lvert\lambda_-\rvert/\lambda_+=r^{-1}$. |
| 6. Producer and consumers | Nodes 2, 3, 5 | Substitute the two actual transformed readings for the scalar arguments, select the branch with the given nonzero determinant, and return the three claimed equalities. The independent tests below check the sign, determinant powers and real-transition boundary on actual tables. |

Private helpers for nodes 2 and 3 should take arbitrary real $A$, including singular $A$. At $\det A=0$ both transformed invariants vanish. The strict positivity assumptions and nonzero determinant enter only when identifying a positive-to-negative ratio with its reciprocal alternative. A private scalar root calculation is sufficient for nodes 4–5. There is no additional public congruence theorem or new physical definition.

## Three anonymous checks

The complete bodyless check-file specification below has 1,554 UTF-8 bytes with its terminal LF, SHA-256 `1443159f2eef73a53b6f6022c47980caf7b53bc92b982468071bfd4fb393bbf5` and Git blob `79223c580be4e59d5fc871cc47f5e011fe5efd1d`. `NewBatch06.ContinuationChecks.imaginary_hessian_two_columns` is the existing true-graph fixture. It gives $F=iX$ and $T=\left(\begin{smallmatrix}1&i\\-i&2\end{smallmatrix}\right)$. The first two check bodies must each invoke `phaseRowGram_real_change_signed_ratio` on their own transition and use its ratio conclusion. The separate B06 fixture fixes the original Gram, and direct evaluation supplies the numeric comparison. The third is a complex counterexample and computes directly from the original contraction. A producer axiom query can be made separately by the validation runner.

```lean
import CriticalEmbedding.ThirdBatch08.OrientedPhysicalGram
import CriticalEmbedding.NewBatch06.ContinuationChecks

open CriticalEmbedding.NewBatch06
open scoped Matrix

namespace CriticalEmbedding.ThirdBatch08

example :
    let H : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, Complex.I]
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 0, 1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 0, 1]
    let P := A.map Complex.ofReal
    let T := phaseRowGram (X * P) ((H * X) * P)
    A.det = 2 ∧ T 0 1 = 2 + 2 * Complex.I ∧ T.det.re = 4 ∧
      spectralRatio (T 0 1).im T.det.re = 3 + 2 * Real.sqrt 2

example :
    let H : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, Complex.I]
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 0, 1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let P := A.map Complex.ofReal
    let T := phaseRowGram (X * P) ((H * X) * P)
    A.det = -1 ∧ (T 0 1).im = -1 ∧ T.det.re = 1 ∧
      spectralRatio (T 0 1).im T.det.re = 3 - 2 * Real.sqrt 2

example :
    let H : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, Complex.I]
    let X : Matrix (Fin 2) (Fin 2) ℂ := 1
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 0, 1]
    let T := phaseRowGram X (H * X)
    let T' := phaseRowGram (X * P) ((H * X) * P)
    P.det = 1 ∧ spectralRatio (T 0 1).im T.det.re = 1 ∧
      spectralRatio (T' 0 1).im T'.det.re = 3 + 2 * Real.sqrt 2 ∧
      spectralRatio (T' 0 1).im T'.det.re ≠ spectralRatio (T 0 1).im T.det.re

end CriticalEmbedding.ThirdBatch08
```

For $A_+=\left(\begin{smallmatrix}2&1\\0&1\end{smallmatrix}\right)$ the transformed $T$ is $\left(\begin{smallmatrix}4&2+2i\\2-2i&3\end{smallmatrix}\right)$. Thus the imaginary part scales by $2$, the real determinant by $4$, and the ratio remains $3+2\sqrt 2$. The real part in the test’s entry can be recovered from B06’s existing full congruence, independently of the new imaginary-entry identity. The reflection has determinant $-1$, negative imaginary entry $-1$, and gives $3-2\sqrt 2=(3+2\sqrt 2)^{-1}$. The complex shear has determinant $1$ and changes the identity Gram to the nonreal fixture with ratio $3+2\sqrt 2\ne1$. The scalar values follow directly from `spectralRatio_eq_square`, $d>0$, and $(\sqrt 2)^2=2$. Exact symbolic matrix arithmetic was used to check these numerical values. Formal acceptance requires compilation of the actual files.

## Why the common transition matters

There is a second boundary example, kept here as a mathematical check. For the same fixture $X=\left(\begin{smallmatrix}1&i\\0&1\end{smallmatrix}\right)$, $F=iX$, hold $X$ fixed and multiply only $F$ by $B=\left(\begin{smallmatrix}1&0\\1/2&1\end{smallmatrix}\right)$. The new phase row Gram has off-diagonal $1/2+i$, diagonal $(1,2)$ and determinant $3/4$. The new ratio is $(11+4\sqrt 7)/3$, although $\det B=1$. The new graph $H'=iXBX^{-1}=\left(\begin{smallmatrix}-1/2+i&i/2\\i/2&1/2+i\end{smallmatrix}\right)$ is symmetric, and $\Im H'$ has eigenvalues $1/2,3/2$. Thus positivity of both physical Hessians alone cannot replace the common real transition on both tables.

The sign of $\det A$ here compares two ordered bases of one real two-column space at one point. Either sign is covered. No choice of global orientation of the material manifold, orientability, global frame or parallelization is involved. For a wave application, identify the actual two tables and prove the common real transition on the same opened curve. If its determinant stays positive near the selected point, the two ratio germs agree. A negative determinant gives the reciprocal germ. `phaseRowGram` also has the graph interpretation proved by `sqrtWeightedColumns_gram_eq_phaseRowGram` under the existing physical hypotheses. The spectral formula in the proposed public type is algebraic under the weaker $d>0$; any assertion about the wave’s operator spectrum uses those original physical hypotheses at the call site.

## Pinned dependency anchors and scope

- `NewBatch06/PhysicalPairRestriction.lean` lines 16–19, actual column congruence, Git `95582061c85a68ffdd7bc42492b2d60770e4eae8`. `NewBatch06/ConjugateInertia.lean` lines 20–31, original Gram Hermitian, Git `e8abf62eb17cc38a776a7bbbfb7e163d4430029e`.
- `NewBatch06/PhysicalGram.lean` lines 18–20 and 75–81, definition and graph identification, Git `3edb960d764b1677df311a55251b1e2071cb6867`. `NewBatch06/SpectralRatio.lean` lines 23–44 and 78–98, existing roots, signs and square formula, Git `3b50d716d522684150ce03b75f94220609168e6b`.
- `NewBatch06/ContinuationChecks.lean` lines 27–48, actual complex Hessian fixture, Git `d67f4942dbbc7d7c0f677fb278e4cbb3566e4070`.
- Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679` supplies `Matrix.IsHermitian.apply` in `LinearAlgebra/Matrix/Hermitian.lean` line 63, `RingHom.map_det` / `Matrix.det_conjTranspose` in `LinearAlgebra/Matrix/Determinant/Basic.lean` lines 321/350, and `Real.sqrt_sq_eq_abs` / `Real.sqrt_mul` in `Analysis/Real/Sqrt.lean` lines 188/365.

This candidate lies outside the existing B/C/D and BC.J1 validation inputs. Registration, phase-one publication/readback, authorization, and future empirical verification are separate from this source-level plan.
