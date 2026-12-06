# P04 real contraction coordinates

Fixed paper `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 1941 and 1943–1948. Lean source reviewed at `22fcd03a065211a384c9747eb23875d787b5e384`. This is a phase-one specification for one coordinate lemma in the original SignedPencils P04.01.d chain.

Put the position column first and the varied covector column second. For real positions `Xr,Xi` and covectors `Fr,Fi`, the raw square tables `R00,R01,R10,R11` are `XrᵀFr,XrᵀFi,XiᵀFr,XiᵀFi`. Set

- `C=(R00−R11)+i(R01+R10)=XᵀF`, whose (a,c) entry is f_c(X_a).
- `D=(R00+R11)+i(R01−R10)=XᴴF`, whose (a,c) entry is f_c(conj X_a).
- `Ω=C−Cᵀ` and `T=(2i)⁻¹(D−Dᴴ)`. The manuscript reads the four real matrices as `Re Ω, Im Ω, Im T, Re T`.

Given skew real A,B,J and symmetric real S, set `C=(A+iB)/2` and `D=i(S+iJ)`. Four real raw tables realizing this choice use the following ordering.

| | real covector | imaginary covector |
| --- | --- | --- |
| real position | A/4 − J/2 | B/4 + S/2 |
| imaginary position | B/4 − S/2 | −A/4 − J/2 |

This explicit section gives exactly Ω=A+iB and T=S+iJ, since Cᵀ=−C and Dᴴ=−D. The formulas are real linear in A,B,J,S. Scalar division in the table is pointwise.

## Proposed public surface

File `CriticalEmbedding/ThirdBatch06/ContractionCoordinates.lean`, namespace `CriticalEmbedding.ThirdBatch06`, import `CriticalEmbedding.NewBatch06.PhysicalCompatibilityForms`; `columnsOfRealImag`, `phaseCompatibilityMatrix` and `phaseRowGram` below are the existing `CriticalEmbedding.NewBatch06` declarations.

```lean
noncomputable def contractionReadings {κ : Type*}
    (R : Fin 2 → Fin 2 → Matrix κ κ ℝ) : Matrix κ κ ℂ × Matrix κ κ ℂ

noncomputable def prescribedContractionTables {κ : Type*}
    (A B J S : Matrix κ κ ℝ) : Fin 2 → Fin 2 → Matrix κ κ ℝ

theorem contractionReadings_prescribed {κ : Type*} (A B J S : Matrix κ κ ℝ)
    (hA : A.transpose = -A) (hB : B.transpose = -B)
    (hJ : J.transpose = -J) (hS : S.transpose = S) :
    contractionReadings (prescribedContractionTables A B J S) =
      (columnsOfRealImag A B, columnsOfRealImag S J)

theorem contractionReadings_physical {ι κ : Type*} [Fintype ι]
    (Xr Xi Fr Fi : Matrix ι κ ℝ) :
    contractionReadings
      ![![Xr.transpose * Fr, Xr.transpose * Fi],
        ![Xi.transpose * Fr, Xi.transpose * Fi]] =
      (phaseCompatibilityMatrix (columnsOfRealImag Xr Xi) (columnsOfRealImag Fr Fi),
       phaseRowGram (columnsOfRealImag Xr Xi) (columnsOfRealImag Fr Fi))
```

For a physical variation holding X fixed, substitute the same δF in both physical expressions. The second equality identifies actual contractions, without a freedom hypothesis about δF. To realize targets on a given marked family the original owner must produce all four raw tables simultaneously by its shared residual sphere variation. Applying that producer to the displayed section supplies the actual geometric conclusion.

## Existing declarations

`PhysicalCompatibilityForms.lean` supplies `phaseCompatibilityMatrix = X.transpose * F - F.transpose * X`, `physicalCompatibilityRealForm`, `physicalCompatibilityImagForm`, and `physicalReadingForms_isAlt`. Its entry lemma is private. `ConjugateInertia.lean` supplies `columnsOfRealImag`, `phaseRowGram_isHermitian` and `physicalRealForm_isSymm`. `PhysicalGram.lean` defines `phaseRowGram=(2i)⁻¹•(Xᴴ*F−Fᴴ*X)` and connects it to the same Hessian-weighted Gram under H X = F. `PhysicalPairRestriction.lean` gives `physicalImagForm_isAlt`. `PhysicalHessian.lean` gives `exists_physical_hessian` from strictly positive Gram and zero compatibility. The new formulas introduce none of these constructions again.

Fixed main and Issue #1 through 7460368786 contained the geometric task P04.01.c/d and the above public consumers. No producer or registered auxiliary file with this four-raw-table explicit section was identified. The algebraic signs and a nonreal, nondiagonal example were checked independently. No native Lean compilation of the proposed source has taken place.
