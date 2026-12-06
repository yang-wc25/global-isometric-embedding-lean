# AH39 anonymous consumer — the same AH30 family

This is the phase-one acceptance contract. It has not been elaborated or compiled. It adds no named mathematical declaration. The producer head is frozen in `DAG.md`.

The consumer imports only the new `CriticalEmbedding.NewBatch01.StressChartTransport.Fixed` and the already published `CriticalEmbedding.NewBatch01.MovingPencil.Family`. It uses the same namespace/open declarations as the producer. The explicit universal binder is intentional; all ten typeclass parameters and all four model types are visible. AH30 requires inner-product structures on S and Y; finite-dimensionality is assumed only for S and V. No finite-dimensional or complete Y premise is added.

Complete anonymous head: 25 lines, 1530 UTF-8 bytes including exactly one final LF, SHA-256 `59cbf0197d6d028fd75dbec39ea9d1c053d8c665af6a55d49447fa7e48f301d1`.

```lean
example :
    ∀ {D S V Y : Type*}
      [NormedAddCommGroup D] [NormedSpace ℝ D]
      [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
      (j : D → S ≃ₗ[ℝ] SymmetricSquare V) (B : D → S →L[ℝ] Y)
      (p₀ : D) {O : Set D} (hO : IsOpen O) (hp₀ : p₀ ∈ O)
      (hB : ContDiffOn ℝ ∞ B O) (honto : Function.Surjective (B p₀)),
    let E := fun p : D => ((j p).trans (j p₀).symm).toContinuousLinearEquiv
    let J := fun p : D => (E p).toContinuousLinearMap
    let R := fun p : D => (E p).symm.toContinuousLinearMap
    let Bfix := fun p : D => (B p).comp (R p)
    ContDiffOn ℝ ∞ J O →
      Bfix p₀ = B p₀ ∧
      ∃ (c : KernelAtlasChart Bfix (Bfix p₀).ker p₀)
        (L : D → StrongDual ℝ V →L[ℝ] StrongDual ℝ V →L[ℝ] (Bfix p₀).ker),
        c.domain ⊆ O ∧ c.inclusion p₀ = (Bfix p₀).ker.subtypeL ∧
        c.coordinates = (Bfix p₀).ker.orthogonalProjectionOnto ∧
        ContDiffOn ℝ ∞ L c.domain ∧
        L p₀ = mixedStressRieszPencil (j p₀) (Bfix p₀) ∧
        ∀ p ∈ c.domain, ∀ ξ : StrongDual ℝ V,
          L p ξ = (InnerProductSpace.toDual ℝ (Bfix p₀).ker).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (coordinatePencilOperator (j p₀) ξ (c.inclusion p)) ∧
          (L p ξ).ker = (normedMixedStressPencil (j p) (B p) ξ).ker
```

## Actual call and preservation

1. Apply `fixed_row_data_of_moving_stress_chart` to the literal j, B, p0 and O, followed by the supplied smoothness of J. Retain its actual center equality, smoothness and all-parameter right-kernel equality.
2. Prove `Function.Surjective (Bfix p0)` inside that separate proposition by the center equality and the original honto. Do not rewrite through a dependent chart or pencil witness.
3. Call `exists_smooth_central_kernel_mixedStress_family` exactly once with j(p0), Bfix and the original O. Retain that same c and L and every displayed AH30 field.
4. On each p in that chart and each xi, convert only the last right-kernel equality from the Hilbert spelling to the definitionally identical normed spelling, then compose with the producer's right-kernel equality. No new kernel chart, frame, Riesz transport, phase choice or reference family is constructed.

The center model remains literally `(Bfix p0).ker`. The separate equality `Bfix p0 = B p0` is displayed; the two dependent kernel types are not claimed to be definitionally equal. The available named compatibility theorem has an extra finite-dimensional target parameter, so the intended proof uses the underlying definitional equality locally. If the named theorem is used, its target finite dimension must be derived from honto and finite-dimensional S within the proof.

This is a substantive call into the existing moving-pencil producer. It checks that one chart and one full smooth pencil retain the original moving-coordinate physical right kernels. It does not repeat the AH38 host selection or claim any unproved physical election. The broader AH38 application may use the same row reduction and kernel equality after its existing hypotheses are paid.

All failed source or elaboration attempts, if any, must be retained. Current counts for this new consumer are zero source files, zero elaborations, zero compiler commands and zero completed axiom queries.
