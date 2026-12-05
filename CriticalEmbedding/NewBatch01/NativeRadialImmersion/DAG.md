# Candidate · native joint radial readout on a smaller guard of the chosen family

One call to AH29 already provides a family `ψ`, its residual and reference identities, a closed angular guard, a material guard and uniform angular, radial-model and image bounds. This proposed consumer takes those selected data as arguments. Its new choices are three smaller open neighborhoods and one positive auxiliary radius. Consequently all AH29 conclusions retain their original witnesses in the caller’s context. No second invocation of AH29 is needed.

Candidate source: `CriticalEmbedding/NewBatch01/NativeRadialImmersion/Reference.lean`. Candidate single public name: `exists_native_radial_readout_on_reference_guard`.

## Full proposed Lean statement

```lean
import CriticalEmbedding.NewBatch01.ReferenceImmersion.Chart
import CriticalEmbedding.NewBatch01.RadialFamilyImmersion.Gram
import CriticalEmbedding.NewBatch01.NativeGram.Tangent
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

noncomputable section

open GlobalEmbedding.Paper CriticalEmbedding.Phase1 Bundle Manifold
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

variable {D E Z V S Y M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [Nontrivial Z] [MeasurableSpace Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

theorem exists_native_radial_readout_on_reference_guard
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] Y)
    (e : (ℝ × E) ≃L[ℝ] StrongDual ℝ V)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V
      (TangentSpace 𝓘(ℝ, V) : M → Type _))
    (x : D → M) {P : Set D} (hx : ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, V) ∞ x P)
    (σ₀ : Z → E) (Ψ : E → Z) (p₀ : D) (z₀ : Z)
    (ψ : D × Z → E) {U V₀ : Set D} {W : Set Z} {X : Set E}
    (hV₀ : IsOpen V₀) (hp₀ : p₀ ∈ V₀)
    (hVsub : V₀ ⊆ U ∩ (P ∩ x ⁻¹' (trivializationAt V
      (TangentSpace 𝓘(ℝ, V) : M → Type _) (x p₀)).baseSet))
    (hW : IsOpen W) (hz₀ : z₀ ∈ W)
    (hX : IsOpen X) (hbase : σ₀ z₀ ∈ X)
    (hψ : ContDiffOn ℝ ∞ ψ (U ×ˢ W))
    (hleft : ∀ p ∈ U, ∀ z ∈ W, Ψ (ψ (p, z)) = z)
    (href : ψ (p₀, z₀) = σ₀ z₀) (hΨ : AnalyticAt ℝ Ψ (σ₀ z₀))
    (δ : ℝ) (hδ : 0 < δ) :
    let Fₜ := (TangentSpace 𝓘(ℝ, V) : M → Type _)
    let i := x p₀
    let A := fun p : D => ContinuousLinearMap.inCoordinates V Fₜ
      (StrongDual ℝ V) (fun y => StrongDual ℝ (Fₜ y))
      i (x p) i (x p) (g.inner (x p))
    let G := fun p : D => LinearMap.BilinMap.toQuadraticMap
      (CriticalEmbedding.Phase1.dualMetricInCoordinates (A p)).toLinearMap₁₂
    let ξ := fun q : D × Z => e (1, ψ q)
    let ν := fun q : D × Z => (Real.sqrt (G q.1 (ξ q)))⁻¹ • ξ q
    let χ := fun q : D × (ℝ × Z) => q.2.1 • ν (q.1, q.2.2)
    let π := fun ζ : StrongDual ℝ V => ((e.symm ζ).1)⁻¹ • (e.symm ζ).2
    let Λ := fun q : D × StrongDual ℝ V => (Real.sqrt (G q.1 q.2), Ψ (π q.2))
    let K := Metric.closedBall z₀ δ
    ∃ (U₁ : Set D) (W₁ : Set Z) (X₁ : Set E) (ρ : ℝ),
      IsOpen U₁ ∧ p₀ ∈ U₁ ∧ U₁ ⊆ V₀ ∧
      IsOpen W₁ ∧ z₀ ∈ W₁ ∧ W₁ ⊆ W ∧
      IsOpen X₁ ∧ ψ (p₀, z₀) ∈ X₁ ∧ X₁ ⊆ X ∧
      AnalyticOnNhd ℝ Ψ X₁ ∧ MapsTo ψ (U₁ ×ˢ W₁) X₁ ∧
      0 < ρ ∧ ρ < δ ∧
      let δ₁ := min δ ρ
      let K₁ := Metric.closedBall z₀ δ₁
      0 < δ₁ ∧ δ₁ < δ ∧ IsCompact K₁ ∧ K₁ ⊂ K ∧ K₁ ⊂ W₁ ∧
      (∀ (p : D) (w : ℝ × Z), p ∈ U₁ → 0 < w.1 → w.2 ∈ W₁ →
        ContDiffAt ℝ ∞ χ (p, w) ∧ ContDiffAt ℝ ∞ Λ (p, χ (p, w)) ∧
          ((fun q : D × (ℝ × Z) => Λ (q.1, χ q)) =ᶠ[𝓝 (p, w)] Prod.snd) ∧
          Λ (p, χ (p, w)) = w) ∧
      ∀ (μ : Measure Z) (p : D) (Q : QuadraticForm ℝ (StrongDual ℝ V)) (t : ℝ),
        μ {z ∈ K₁ | |Q (ν (p, z))| ≤ t} ≤ μ {z ∈ K | |Q (ν (p, z))| ≤ t}

end CriticalEmbedding.NewBatch01
```

The final clause compares the same sublevel reading on nested sets for any measure, material, quadratic and threshold. In particular it requires neither testing a new family of normalized quadratics nor selecting new estimate constants. `Nontrivial Z` is already present in AH29 and permits the two **proper** inclusions.

## Exact handoff from one AH29 call

| Input or retained information | Source and specialization |
|---|---|
| `j,C,e,g,x,P,hx,σ₀,Ψ,p₀,z₀,hΨ` | Exactly the corresponding original arguments of `exists_reference_family_tangent_cometric_radial_sublevel_guard`. In particular `g` is the prescribed tangent metric and `hΨ` is given only at `σ₀ z₀`. |
| `ψ,U,W,X,V₀,δ` | Use each existential witness from that one returned package. Its `IsOpen V₀`, center membership, `V₀ ⊆ U ∩ P'`, openness of `W,X`, basepoint memberships, `ContDiffOn ψ` and positive `δ` are direct fields. The definition of `P'` in the proposed `hVsub` is byte-for-byte the same expression after let-reduction. |
| `hleft,href` | The chosen AH29 root chart gives the readout on `U ×ˢ W` as its third pointwise field. Apply its reference slice identity at `z₀ ∈ W` for `href`. It transports `hbase` and `hΨ` to the actual `ψ(p₀,z₀)` for AH26. |
| Original residual, section/uniqueness identities, original germ nonvanishing, fixed-row unit/kernel and `K ⊆ W` | Stay available on the very same `U,W,X,ψ,V₀,δ,K` from AH29. None of these witnesses is selected again. |
| Native coefficients on the smaller product | Use AH23 `tangentChart_cometric_posDef_and_contDiffOn_coefficients` at `i=x p₀`, with `P'=P ∩ x ⁻¹' baseSet` and `T=(e.symm.trans (homogeneousCoordinateEquiv E)).symm.toLinearMap`. The inputs are `hx.mono inter_subset_left` and the second projection from membership of `P'`. Its results give positive definiteness and the smooth finite coordinate functional for the literal `G` above. Pull that functional back along `Prod.fst` to the smaller product via `U₁ ⊆ V₀ ⊆ U ∩ P'`. |

## Proof graph and downstream use

1. Restrict `hψ` to `V₀ ×ˢ W` and apply AH26 `exists_smooth_family_readout_restriction` with this very `ψ,Ψ,p₀,z₀,X`. Keep its three open sets, inclusions, image containment and analytic readout on `X₁`. Finite-dimensional real `Z` supplies completeness. The ambient analytic hypothesis is never extended to all of `X`.
2. From `W₁ ∈ 𝓝 z₀` choose `s>0` with `closedBall z₀ s ⊆ W₁` using `Metric.nhds_basis_closedBall.mem_iff`. Set `ρ=min δ s / 2` and `δ₁=min δ ρ`. Then `0<δ₁=ρ<δ` and `2*ρ ≤ s,δ`. Hence the ball of radius `2*ρ` is contained in both `W₁` and `K`. Choose any point of its sphere using `NormedSpace.sphere_nonempty`, which applies by nontriviality of `Z`. Its distance from the center is `2*ρ>δ₁`. That same point certifies both proper inclusions via `Set.ssubset_iff_exists`. The new closed ball is compact in the finite-dimensional real model.
3. On `O₁ = U₁ ×ˢ W₁`, AH26 supplies smooth `ψ` and image in `X₁`. Convert `AnalyticOnNhd ℝ Ψ X₁` pointwise to `ContDiffOn ℝ ∞ Ψ X₁`. Obtain AH31’s left-identity on the product by restricting the existing AH29 `hleft`. Apply `mixedStress_gram_family_radial_immersion_at j C e G ψ Ψ` on this open set, using AH23’s pullback only for coefficients and positivity. It yields both ordinary joint ambient smooth germs, the joint left-inverse germ and the exact evaluation. The inverse is defined on material × ambient covectors. Its radial component evaluates the actual material’s own cometric.
4. Use `measure_mono` once on each test set with `K₁ ⊆ K`. Given AH29’s `T ⊆ V₀` and Haar `μ`, first recover its already selected `C₀, ε, N`, then compose the proposed unconditional monotonicity inequality with that old angular bound. This keeps its original exponent, thresholds, constants and order of choice. For the combined geometry and measure use, let a compact `T ⊆ U₁` and a compact `I ⊆ Ioi 0` be given. Then `T ⊆ V₀`, `I ×ˢ K₁` is compact and its source lies in AH31’s actual positive domain with `z∈W₁`. An arbitrary compact set already chosen in `V₀` need not fit `U₁`; only its original AH29 estimates remain valid without that extra containment. No hypothesis on an unspecified reference or material family is recovered from a mere pointwise rank condition.

This supplies the three geometric inputs consumed by the proposed HD5 comparison for the new compact guard: joint forward regularity, joint ambient readout regularity at its image and a pointwise left identity. The stronger germ comes from AH31. A two-sided uniform measure comparison, density, presumed parameter invariance and sampling law are outside this candidate. No claim is made that the chart image contains an open subset of the ambient covector space or that the radial readout is a two-sided inverse there.

## Ownership and source identities

Two all-pages reads of Issue 1 returned 460 and then 462 comments, most recently through `7446839361` at main `495cbbc731b7f50b1f2a934a537663915607a289`. The B07 HD5/HD6 claim is `7444352324`, AH29 is `7446025945`, AH31 is `7446315803`, and AH32 is `7446687352`. The two entries added during review published AH29 at comment `7446819393` and registered AH33 at `7446839361`. AH33 concerns joint normalization on a moving-kernel chart; it does not refine a closed radial guard or build this ambient inverse. At main `228db5b7bac1a11cc653fa677eb3756f5f41fd6e` the AH29 and AH31 source paths were still absent, while AH26 was readable. Direct fetches at the new main found the actual AH29 source with the same Git blob `b51462fcc9d3a1578d0265def4c096f47bead41e` as the frozen local source. The proposed native production path, both B07 production paths and the AH31 source path still returned 404. AH31’s verified author source and actual receipts are available locally. Its publication or verified same-input dependency chain must precede integration. No unavailable B07 object enters this theorem.

| Source read | Frozen SHA256 | Use |
|---|---|---|
| AH29 `NativeRadialSublevel/Reference.lean` | `921462b247f1724bfb9564f8135228f6a55bac3aebf3a8dd0b114ce753c7e716` | Selected witnesses, native expressions, original measure bounds. This candidate receives its fields, so it needs no second AH29 invocation or import. |
| AH26 `ReferenceImmersion/Chart.lean` | `62e3cc38f5e4149a6fcd11544e547c673e43f7b562bf2d66f117cabc5ba19c79` | The common material, angular and ambient restriction for the same readout. |
| AH31 `RadialFamilyImmersion/Gram.lean` | `4be643d02ee0f9d74a5926cdb39171ff87228d5b1c4ee29a36391f36e0c9246f` | The full joint inverse at each positive radius once native coefficient and readout premises are paid. |
| AH23 `NativeGram/Tangent.lean` | `48298b973c777d2573e7a93a2310bd19318b87fc3734d42e9babef7d1d79af97` | Positivity and smoothness of the coefficient functional for precisely the prescribed `g` and chart. |

The public and local source search found AH20’s one-material radial inverse and AH31’s moving-`G` inverse with an existing smooth image readout and coefficient hypotheses. AH29 supplies the chosen native family and sublevel estimates but exports neither the common ambient readout restriction nor the smaller closed angular guard with these full joint germs. AH26 supplies only the readout restriction. No source read or registered claim combines these payments on the selected AH29 data. The earlier `NativeRadialMeasure/DAG.md` is a design for a later HD5/HD6 consumer, not a production module. That plan and all frozen production files were left untouched. The present artifact is a pre-registration plan only.
