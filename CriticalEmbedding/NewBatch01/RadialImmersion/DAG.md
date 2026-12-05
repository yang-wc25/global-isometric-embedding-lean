# AH20 actual positive-radius Gram host as a split smooth immersion

This proposed leaf extends the existing B01 Gram geometry to the actual
angle-and-radius map. It does not construct a probability law or repeat
B07's Haar/Hausdorff comparison. The pinned paper's angle-and-radius sampling
paragraph is at lines 2807--2829 of blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`.

The only proposed production file is RadialImmersion/Gram.lean and its only
public declaration is `mixedStress_gram_radial_immersion_at`. Root owns this
leaf. No production Lean file has been created at this graph stage.

## Dependencies and proof steps

| Existing asset | Use in this leaf |
|---|---|
| AH11 `mixedStress_gram_unit_readings` | Actual positive Gram scalar, unit normalization, original pencil kernel and every original quadratic reading. |
| AH14 projective readout formula | Reuse the same literal pi, xi and nu; the new ambient readout adds sqrt(G). The AH14 analytic-only theorem is not imposed on smooth perturbed slices. |
| Mathlib smooth composition, inverse, square root and scalar multiplication | Smoothness of the actual radial map and its explicit ambient left inverse at the selected positive radius. |
| Actual reference germ Psi composed with sigma equals id | Pull it along the second projection and combine it with the positive-radius neighborhood to obtain the new inverse germ. |
| Mathlib derivative chain rule and germ congruence | Split derivative and injectivity for the same actual radial map. No derivative invertibility is assumed. |
| Existing linear mixedStressAngularPencil and quadratic map_smul | Preserve the original kernel and display the exact r-squared factor for arbitrary Q. |

The identity Lambda(chi(t,z))=(t,Psi(sigma z)) holds for every positive t
and every z, independently of the local smoothness hypotheses. The latter
hypotheses are needed only at the selected pair (r,u). Both input maps need
C-infinity at those points; analyticity is not required. Radius zero is
excluded explicitly, and no assertion about a physical sampling density,
material-uniform area constant, corank producer or independent labels is
made. The domain of the immersion is the actual product real-line times Z.

## Frozen proposed public signature

```lean
variable {V S W P Z : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem mixedStress_gram_radial_immersion_at
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W)
    (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (G : QuadraticForm ℝ (StrongDual ℝ V)) (hG : G.PosDef)
    (σ : Z → P) (Ψ : P → Z) (u : Z) (r : ℝ) (hr : 0 < r)
    (hσ : ContDiffAt ℝ ∞ σ u) (hΨ : ContDiffAt ℝ ∞ Ψ (σ u))
    (hleft : Ψ ∘ σ =ᶠ[𝓝 u] id) :
    let ξ := fun w => e (1, σ w)
    let ν := fun w => (Real.sqrt (G (ξ w)))⁻¹ • ξ w
    let χ := fun w : ℝ × Z => w.1 • ν w.2
    let π := fun ζ : StrongDual ℝ V => ((e.symm ζ).1)⁻¹ • (e.symm ζ).2
    let Λ := fun ζ : StrongDual ℝ V => (Real.sqrt (G ζ), Ψ (π ζ))
    (∀ t : ℝ, 0 < t → ∀ z : Z, Λ (χ (t,z)) = (t, Ψ (σ z))) ∧
      ContDiffAt ℝ ∞ χ (r,u) ∧ ContDiffAt ℝ ∞ Λ (χ (r,u)) ∧
      (Λ ∘ χ =ᶠ[𝓝 (r,u)] id) ∧
      (fderiv ℝ Λ (χ (r,u))).comp (fderiv ℝ χ (r,u)) =
        ContinuousLinearMap.id ℝ (ℝ × Z) ∧
      Function.Injective (fderiv ℝ χ (r,u)) ∧
      G (χ (r,u)) = r ^ 2 ∧
      (mixedStressPencil j C (χ (r,u))).ker = (mixedStressPencil j C (ξ u)).ker ∧
      ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
        Q (χ (r,u)) = (r ^ 2 * (G (ξ u))⁻¹) * Q (ξ u)
```

Independent interface review and Issue registration precede implementation.
The future direct source/query, independent source/query and aggregate Lake
gates remain pending. Nothing here is counted as a closed theorem yet.
