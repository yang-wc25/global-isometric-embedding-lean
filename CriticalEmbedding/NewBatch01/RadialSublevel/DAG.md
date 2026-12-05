# AH24 proposal for the fixed-material radial and image sublevel comparison

This is a proposal for root and independent review. No production source
or compilation belongs to this scope yet. The review covered the local
published source tree, main dba769b24b3f0da4dfdc4e3f36ea91ba9aaad533 and
398 Issue 1 comments through 7445323202.

## Existing results and scope

| Result | What it supplies |
| --- | --- |
| B01 `exists_gram_unit_immersed_mixed_stress_host` in UnitImmersion/MixedStress | At an elected ordinary x, one H, Ψ, z₀ and K=closedBall z₀ δ; the raw finite menu and Gram-unit angular sublevel bound on that same K for each angular Haar measure |
| B01 `mixedStress_gram_radial_hausdorff_bounds` in RadialMeasure/Gram | For the positive-radius chart χ(t,z)=t • ν(z) and T=I ×ˢ K, bidirectional comparisons of its model Haar pushforward and Hausdorff measure of dimension finrank ℝ (ℝ × Z) on χ '' T |
| B07 `compact_radial_sublevel_subset` in Sublevel/Persistence | For the scalar multiplier r ↦ r² on a compact positive radial guard I, a positive uniform m and the inclusion of the scaled test at t in the unscaled test at t/m; empty I is allowed |
| B07 `exists_coordinate_measure_factor` in Sublevel/CoordinateMeasure | For any Haar η on ℝ × Z, use the identity continuous linear equivalence to compare η on every set with a positive finite scalar κ times volume.prod μ, with μ the same angular Haar as the angular bound |
| Mathlib `Measure.prod_prod` | The enclosing rectangle I ×ˢ A has product measure volume(I)·μ(A). This theorem applies to the outer measures of arbitrary rectangle factors here; joint measurability of the off-guard totalized chart is unnecessary for this step. |
| B07 `box_sublevel_volume_le_of_section_le` in Sublevel/Boxes | Integrates bounds for real interval sections of a measurable function. The rectangle inclusion and prod_prod already cover arbitrary compact positive I and this homogeneous reading, including disconnected and zero-volume I. |
| B07 `volume_partialEvalBivariate_sublevel_le_uniform` | A bivariate polynomial coefficient estimate in two scalar variables. It uses its own total-degree and coefficient hypotheses. |

B07 HD5/6 owns parameter-uniform intrinsic area comparisons. The
proposed analysis fixes the material. Its radius is a variable of the
measured map. This review found no claimed or published theorem for both
the full positive-radius mixed-stress model sublevel measure and its
image-area bound on this same chart.

## AH24 proposal for one source and one declaration

The only proposed AH24 production file is RadialSublevel/Gram.lean. Its
single declaration lives in CriticalEmbedding.NewBatch01. The header uses
GlobalEmbedding.Paper, CriticalEmbedding.Phase1, Set, Filter, Topology,
Module, MeasureTheory and Measure, with ContDiff, NNReal and ENNReal
scopes. The finite-dimensional affine angular space P is explicit for
`homogeneousCoefficientNorm`, as in the existing physical angular host.
The angular model Z may have dimension zero.

```lean
variable {V S W P Z : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]

theorem mixedStress_gram_radial_model_and_image_sublevel_bound
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W)
    (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (G : QuadraticForm ℝ (StrongDual ℝ V)) (hG : G.PosDef)
    (σ : Z → P) (Ψ : P → Z)
    {I : Set ℝ} {K : Set Z} (hI : IsCompact I) (hpos : I ⊆ Ioi 0)
    (hK : IsCompact K)
    (hσ : ∀ z ∈ K, ContDiffAt ℝ ∞ σ z)
    (hΨ : ∀ z ∈ K, ContDiffAt ℝ ∞ Ψ (σ z))
    (hleft : ∀ z ∈ K, Ψ ∘ σ =ᶠ[𝓝 z] id) :
    let ξ := fun z => e (1, σ z)
    let ν := fun z => (Real.sqrt (G (ξ z)))⁻¹ • ξ z
    let χ := fun w : ℝ × Z => w.1 • ν w.2
    let T := I ×ˢ K
    let M := (Measure.hausdorffMeasure (finrank ℝ (ℝ × Z) : ℝ) :
      Measure (StrongDual ℝ V)).restrict (χ '' T)
    ∀ μ : Measure Z, IsAddHaarMeasure μ →
      ∀ (B ε : ℝ) (A : ℕ), 0 < B → 0 < ε → 0 < A →
        let β := (A : ℝ)⁻¹
        (∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
          homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
            ∀ t : ℝ, 0 < t → t < ε →
              μ {z ∈ K | |Q (ν z)| ≤ t} ≤ ENNReal.ofReal (B * t ^ β)) →
        ∃ m : ℝ, 0 < m ∧ (∀ r ∈ I, m ≤ r ^ 2) ∧ 0 < m * ε ∧
          ∀ η : Measure (ℝ × Z), IsAddHaarMeasure η →
            ∃ (C₀ : ℝ) (b : ℝ≥0), 0 < C₀ ∧ 0 < b ∧
              M ≤ (b : ℝ≥0∞) • (η.restrict T).map χ ∧
              ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
                homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                  ∀ t : ℝ, 0 < t → t < m * ε →
                    η {w ∈ T | |Q (χ w)| ≤ t} ≤ ENNReal.ofReal (C₀ * t ^ β) ∧
                    M {ζ | |Q ζ| ≤ t} ≤ ENNReal.ofReal (((b : ℝ) * C₀) * t ^ β)
```

### Checked measure interfaces

The published source `NewBatch07/Sublevel/CoordinateMeasure.lean` states
`exists_coordinate_measure_factor μ ν e` with
`∃ κ : ℝ≥0, 0 < κ ∧ ∀ S : Set F, μ (e ⁻¹' S) = (κ : ℝ≥0∞) * ν S`.
For the identity e, the first measure is η and the second measure is
`(volume : Measure ℝ).prod μ`. Thus η(S) equals κ times the product
measure of S. The conversion factor multiplies the angular estimate.

In the pinned Mathlib `MeasureTheory/Measure/Prod.lean`,
`Measure.prod_prod (s : Set α) (t : Set β)` has equality
`μ₁.prod μ₂ (s ×ˢ t) = μ₁ s * μ₂ t` under `[SFinite μ₂]`, with no
measurability premises on s or t. In `MeasureTheory/Group/Measure.lean`,
the additive counterpart of `prod.instIsHaarMeasure` supplies the
product Haar instance from the two Haar measures, s-finiteness of the
second, and measurability of the group operations. Finite-dimensional
real normed Z is sigma-compact. With `let : IsAddHaarMeasure μ := hμ`,
Haar sigma-finiteness supplies `SFinite μ`. Haar measure η on the full
model and the natural Borel instances are then sufficient. No product
decomposition of η is an input.

### Proof outline

1. Apply `compact_radial_sublevel_subset` once to I and ρ(r)=r². For
   every r in I and z in K,
   Q(χ(r,z))=r² Q(ν z) follows directly from `QuadraticMap.map_smul`.
   Specialize B07's implication on I to the constant-in-r function
   r ↦ Q(ν z). The joint tested set is contained in
   I ×ˢ {z∈K | |Q(ν z)|≤t/m}. One common m works for all Q and thresholds.
2. For each η apply `exists_coordinate_measure_factor η (volume.prod μ)
   (ContinuousLinearEquiv.refl ℝ (ℝ × Z))`. Use this factor κ,
   rectangle monotonicity and `Measure.prod_prod`. The angular cutoff
   t/m<ε comes from t<mε. The existing angular bound gives the same
   exponent β because (t/m)^β=m^(−β)t^β. The volume of compact I is
   finite. For instance, C₀ = 1 + (κ:ℝ)·(volume I).toReal·B·m^(−β)
   is strictly positive even when volume(I)=0.
3. Take b from AH22 on exactly χ,Λ,T,η. For the ambient closed test
   Aₜ={ζ | |Qζ|≤t}, use continuity of the original Q, as given by
   `analyticAt_quadratic_of_finiteDimensional`. Obtain ContinuousOn χ T
   from AH20 at its points. Then
   `Measure.map_apply_of_aemeasurable` and `Measure.restrict_apply'`
   identify ((η.restrict T).map χ)(Aₜ) with the exact joint model
   sublevel set above. Apply M≤b•push and multiply the model bound by b.

## Later unclaimed consumer of a genuinely produced angular host

A later physical-host application can be specified after AH24 is closed.
It is outside the proposed one-source AH24 claim. No second source or
public name is frozen by this plan.
Reuse the complete hypotheses of
`exists_gram_unit_immersed_mixed_stress_host`, including r≥4, the
actual shape epimorphism, square dimension budget and onto normal packet.
Invoke that producer exactly once. Preserve its d,U, dimension equality,
accumulation and, for each admissible x, the very same H,Ψ,z₀,δ,K,
raw finite menu and angular Gram data. For every compact I⊆Ioi 0 and
angular Haar μ, its existing positive B,ε and A give the premises of
leaf A. Apply A to the same chart and K. Its positive m and each model
Haar η then supply C₀,b for every original unit Q and threshold
0<t<mε. In the AH14 notation B=C_ang·m_ang^(−β), ε=m_ang·ε_raw;
the final cutoff is m_rad·m_ang·ε_raw, with the original β. The original
Q is evaluated on χ at the tested radii, and the area is restricted to
χ '' (I ×ˢ K). No bound for the angular, joint or image sublevel is
an extra hypothesis of this producer.

## Boundary cases

Empty I or K yields zero sublevel measures. The uniform positive m
uses no nonempty-set witness, and the added 1 keeps C₀ positive when
the guard has zero radial Lebesgue mass. The first leaf allows dim Z=0.
Everywhere the Hausdorff exponent defining the image measure is
1 + finrank ℝ Z. The decay exponent remains 1/A from the angular
estimate; it is distinct from the Hausdorff dimension.

An arbitrary full-model Haar η is compared to a product solely through
the proven Haar uniqueness factor. The result does not identify an
external sampling law, a probability normalization, or independence
of the paper's two labels. No varying-material claim is proposed.
