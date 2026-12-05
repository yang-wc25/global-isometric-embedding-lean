# K7c: the actual Hardy–Koszul vacuum

This plan precedes `HilbertVacuum.lean`. It specifies six public declarations
in `CriticalEmbedding.NewBatch04`, with the single direct project import
`CriticalEmbedding.NewBatch04.HilbertKoszul`. No new Hardy or exterior space
is introduced. The vector is the constant coefficient single tensored with
the actual exterior algebra unit, transported by the same B03 blade map.

```lean
def hardyKoszulVacuum (m : ℕ) : HardyKoszulSpace m :=
  lp.single 2 (0 : HardyIndex m) (1 : ℂ) ⊗ₜ[ℂ]
    CriticalEmbedding.CompactParametrix.exteriorHilbertEquiv m 1

theorem hardyKoszulVacuum_eq_tmul_single (m : ℕ) :
  hardyKoszulVacuum m =
    lp.single 2 (0 : HardyIndex m) (1 : ℂ) ⊗ₜ[ℂ]
      EuclideanSpace.single (∅ : Finset (Fin m)) (1 : ℂ)

theorem norm_hardyKoszulVacuum (m : ℕ) :
  ‖hardyKoszulVacuum m‖ = 1

theorem hilbertKoszulDelta_hardyKoszulVacuum (m : ℕ) :
  hilbertKoszulDelta m (hardyKoszulVacuum m) = 0

theorem hilbertKoszulDelta_adjoint_hardyKoszulVacuum (m : ℕ) :
  (hilbertKoszulDelta m).adjoint (hardyKoszulVacuum m) = 0

theorem hilbertKoszulDirac_hardyKoszulVacuum (m : ℕ) :
  hilbertKoszulDirac m (hardyKoszulVacuum m) = 0
```

The adjoint is formed using the already proved `hardyKoszulSpace_complete`
instance, introduced locally as in K5. All six declarations include m=0.
In that case the tensor space still contains its nonzero vacuum, since its
exterior coordinate index is `Finset (Fin 0)`, a singleton.

## Proof edges and reuse

1. Pinned Mathlib's `ExteriorAlgebra.basis_apply_ofCard` and its zero-fold
   exterior product formula identify `exteriorBladeBasis m ∅` with 1.
   B03's existing `exteriorHilbertEquiv_basis` then identifies the second
   factor with `EuclideanSpace.single ∅ 1`. A private empty-blade calculation then gives the public formula
   `hardyKoszulVacuum_eq_tmul_single` for this same actual tensor vector.
   The downstream CP15 coefficient calculation consumes that formula;
   no new generic exterior-basis producer is introduced.
2. `TensorProduct.norm_tmul`, `lp.norm_single` at p=2 and the Euclidean
   single norm give the exact norm one. Nonzero follows when later needed.
3. K5's `hilbertKoszulDelta_tmul` reduces the first annihilation statement
   to its finite sum. The actual exterior contraction kills 1 by
   `CliffordAlgebra.contractLeft_one`; the published exterior operator
   transport sends that zero to zero.
4. K5's genuine adjoint formula reduces the second annihilation statement
   to adjoint shifts on the constant single. H1's
   `hardyShift_adjoint_single_zero` kills each such input. The finite
   tensor sum is therefore zero.
5. The Dirac definition is the sum of those two maps and gives the last
   equality for the same vector.

This leaf proves inclusion of the nonzero vacuum line in the actual
harmonic kernel. It does not assert the reverse inclusion, a formula for
the vacuum projection, total-degree completeness, a Fredholm index, or
the final global embedding theorem. B03 retains the generic Hilbert energy,
exterior grade/parity and tensor producers. Original window 6 retains the
even-to-odd Fredholm/index assembly.

The root owns this production file. The existing independent reviewer
checks all six full types, source hashes, strict output, native axioms
and m=0 semantics. No extra agent or descendant is created. Registration
and a fresh main/claims check are required before writing the Lean file.

Before any production source was written, the planned scope was refined
from five to six names by adding the exact empty-blade coordinate formula.
The root records this refinement with the energy/coordinate claim before
implementation. It changes no existing theorem signature or hypothesis.
