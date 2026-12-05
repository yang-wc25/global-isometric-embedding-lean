# Candidate · prescribed Gram normalization on one moving-kernel chart

A fixed-row kernel identity at the reference material does not identify the kernel of the row at another material. At each material `p`, AH11a applies directly with `C := B p`. AH30 supplies the equality between the kernel of the corresponding central-model operator and that very moving physical kernel. The candidate combines those two facts, the smooth angular map in AH16a and the actual prescribed metric from AH23.

The proposed single public theorem is `CriticalEmbedding.NewBatch01.tangent_cometric_on_moving_kernel_chart` in `CriticalEmbedding/NewBatch01/MovingGram/Family.lean`. It accepts the chart and pencil that AH30 already returned, or those in the same fields of the AH32 candidate. Thus a caller can share the actual `c,L` with a later Schur calculation. It accepts the `σ` that AH29 already selected and derives smoothness of the *composed normalized moving pencil*. Calling a second existential chart theorem would not identify its witnesses with previously selected ones.

## Complete proposed Lean type

```lean
import CriticalEmbedding.NewBatch01.MovingPencil.Family
import CriticalEmbedding.NewBatch01.NativeGram.Tangent
import CriticalEmbedding.NewBatch01.GramFamily.Smooth

noncomputable section

open GlobalEmbedding.Paper CriticalEmbedding.Phase1 Bundle Manifold
open Set Module
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

variable {D E Z V S Y M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

set_option maxSynthPendingDepth 4 in
theorem tangent_cometric_on_moving_kernel_chart
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (B : D → S →L[ℝ] Y) (p₀ : D)
    (c : KernelAtlasChart B (B p₀).ker p₀)
    (L : D → StrongDual ℝ V →L[ℝ] StrongDual ℝ V →L[ℝ] (B p₀).ker)
    (hL : ContDiffOn ℝ ∞ L c.domain)
    (hframe : ∀ p ∈ c.domain, ∀ α : StrongDual ℝ V,
      L p α = (InnerProductSpace.toDual ℝ (B p₀).ker).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (coordinatePencilOperator j α (c.inclusion p)) ∧
      (L p α).ker = (mixedStressPencil j (B p) α).ker)
    (e : (ℝ × E) ≃L[ℝ] StrongDual ℝ V)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V
      (TangentSpace 𝓘(ℝ, V) : M → Type _))
    (x : D → M) {P : Set D} (hP : IsOpen P) (hpP : p₀ ∈ P)
    (hx : ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, V) ∞ x P)
    (σ : D × Z → E) {U : Set D} {W : Set Z}
    (hU : IsOpen U) (hpU : p₀ ∈ U) (hσ : ContDiffOn ℝ ∞ σ (U ×ˢ W)) :
    let Fₜ := (TangentSpace 𝓘(ℝ, V) : M → Type _)
    let i := x p₀
    let P' := P ∩ x ⁻¹' (trivializationAt V Fₜ i).baseSet
    let A := fun p : D => ContinuousLinearMap.inCoordinates V Fₜ
      (StrongDual ℝ V) (fun y => StrongDual ℝ (Fₜ y))
      i (x p) i (x p) (g.inner (x p))
    let G := fun p : D => LinearMap.BilinMap.toQuadraticMap
      (CriticalEmbedding.Phase1.dualMetricInCoordinates (A p)).toLinearMap₁₂
    let U₁ := (U ∩ c.domain) ∩ P'
    let ξ := fun q : D × Z => e (1, σ q)
    let a := fun q : D × Z => (Real.sqrt (G q.1 (ξ q)))⁻¹
    let ν := fun q : D × Z => a q • ξ q
    IsOpen U₁ ∧ p₀ ∈ U₁ ∧
      (∀ p ∈ P', (G p).PosDef ∧ ∀ ζ : StrongDual ℝ V, G p ζ = ζ ((A p).inverse ζ)) ∧
      ContDiffOn ℝ ∞ ν (U₁ ×ˢ W) ∧
      ContDiffOn ℝ ∞ (fun q : D × Z => L q.1 (ξ q)) (U₁ ×ˢ W) ∧
      ContDiffOn ℝ ∞ (fun q : D × Z => L q.1 (ν q)) (U₁ ×ˢ W) ∧
      ∀ q ∈ U₁ ×ˢ W,
        0 < G q.1 (ξ q) ∧ G q.1 (ν q) = 1 ∧
        L q.1 (ν q) = a q • L q.1 (ξ q) ∧
        L q.1 (ν q) =
          (InnerProductSpace.toDual ℝ (B p₀).ker).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (coordinatePencilOperator j (ν q) (c.inclusion q.1)) ∧
        (L q.1 (ν q)).ker = (mixedStressPencil j (B q.1) (ν q)).ker ∧
        (mixedStressPencil j (B q.1) (ν q)).ker =
          (mixedStressPencil j (B q.1) (ξ q)).ker ∧
        (L q.1 (ξ q)).ker = (mixedStressPencil j (B q.1) (ξ q)).ker ∧
        ∀ Q : QuadraticForm ℝ (StrongDual ℝ V), Q (ν q) = (G q.1 (ξ q))⁻¹ * Q (ξ q)

end CriticalEmbedding.NewBatch01
```

## Producer payments and choice order

| Required datum | Direct payment | Identity preserved |
| --- | --- | --- |
| `c,L,hL,hframe` | AH30 `exists_smooth_central_kernel_mixedStress_family j B p₀ hO hp₀ hB honto` selects exactly one `c,L`. Its fourth field and final pointwise field give precisely `hL,hframe`. The AH32 plan also forwards those exact fields. | The same `c.inclusion p`, actual `(B p).ker`, central model `(B p₀).ker` and `L p` occur throughout. This continuation accepts the chosen witnesses instead of introducing an independent assumption about the smoothness of `L p (ν q)`. |
| `σ,U,W` | Use the family `ψ` of a single call to AH29 `exists_reference_family_tangent_cometric_radial_sublevel_guard`. Set `U := V₀` from that return and restrict its smoothness from its larger solution neighborhood by `V₀ ⊆ Uold`. | `ψ,e,z₀,δ,K,W` are unchanged. The parameter domain becomes the explicit `U₁ = (V₀ ∩ c.domain) ∩ P'`. Since `V₀ ⊆ P'`, only the moving-kernel chart adds an effective material restriction. No smaller angular ball is needed. No opacity about two distinct charts is introduced. |
| Native `G`, its coefficients and positivity | AH23 `tangentChart_cometric_posDef_and_contDiffOn_coefficients` at `i = x p₀` on `P'`, with the exact map `(e.symm.trans (homogeneousCoordinateEquiv E)).symm.toLinearMap`. Use `hx.mono inter_subset_left` and `MapsTo x P' ...baseSet`. | These are definitionally the `Fₜ,i,P',A,G` of AH29 for the same metric and marking map. The inverse-metric reading remains visible. The tangent cometric determines radial length; the central Riesz map only identifies the target of a stress-row coordinate operator. |
| Regularity of `ν`, raw and unit operator families | Apply AH16a `mixedStress_gram_family_contDiffOn` to the pulled-back coefficients and the same `σ` on `U₁ ×ˢ W`. For its smoothness field one may use the central fixed row `B p₀`: the definition of `ν` does not involve this row. Compose `hL` with `Prod.fst` and apply `ContDiffOn.clm_apply` to `ξ` and `ν`. | Joint smoothness is proved for covector-valued and operator-valued fields on the common product. The actual varying row enters the physical kernel step below. No target regularity is supplied by the caller. |
| Reading and kernels at a material | Apply AH11a `mixedStress_gram_unit_readings j (B p) e (G p) ... (σ q)` at that same `p=q.1`, which gives positivity, the unit identity, equality of the two moving physical kernels, and the scalar identity for every original `Q`. Apply `hframe p hp` both at `ν q` and at `ξ q`. The normalized pencil equals `a q • L p (ξ q)` by `(L p).map_smul`. | The displayed three kernel identities identify all four submodules of `StrongDual ℝ V`, including raw and normalized kernels on the moving physical row and on the same central-model operator. |

In a combined application, choose AH30 (or the later AH32) once, AH29 once with `C := B p₀`, then specialize the proposed continuation to their actual witnesses. For each compact `T ⊆ U₁`, `T ⊆ V₀` pays AH29's angular and radial estimated domain directly. The unchanged estimates hold for the same original `Q,ψ,G,ν,χ,μ,η,I,K` and with the same order of choice of constants. This consequence uses AH29's already proved bound; the proposed type has no measure hypothesis or conclusion. It permits any angular subset `W` on which the chosen family is smooth within.

## Scope, dependencies and remaining geometric input

At target main `228db5b7bac1a11cc653fa677eb3756f5f41fd6e`, 456 Issue 1 comments through `7446632194` were read for overlapping ownership. The proposed path was absent in a direct GitHub request. AH30 was registered in `7446197027`; the AH32 moving Schur plan supplies a distinct differential for the central operator. Original #6 owns the genuine opening, continuation and sign conditions, including the ordinary and normal-surjectivity inputs. Original #8/Q02 owns physical sampling and wave estimates. The B09 material metric work and B05 prescribed-metric extensions do not give this moving-row normalization. B07 general Hausdorff estimates remain independent. The two HD5/HD6 production paths returned 404 at this revision, and neither is an import.

| Proof source | Source SHA256 |
| --- | --- |
| AH30 `MovingPencil/Family.lean` | `c6fa73a711fdbe87490980fe07f9895a1d7cbe9f557a84d2454ef039e669dedc` |
| AH23 `NativeGram/Tangent.lean` | `48298b973c777d2573e7a93a2310bd19318b87fc3734d42e9babef7d1d79af97` |
| AH16a `GramFamily/Smooth.lean` | `13964b0e97272e418220a8e992198f4b82a4a8ec656adc2db0da530bedc898f7` |
| AH11a `RadialHosts/GramNormalization.lean` | `aaf4e745bc2e0bac328b0e094aac1f3f0d77d39f9901fbf02f425d4d2dc39348` |
| AH29 `NativeRadialSublevel/Reference.lean` | `921462b247f1724bfb9564f8135228f6a55bac3aebf3a8dd0b114ce753c7e716` |

AH30 and AH29 were still local at the inspected public revision. A production build would require the actual verified AH30 dependency and its full object closure. The fixed-model residual in an AH29 invocation is caller-specified. Its relation to a physical Schur map, central ordinary rank, normal surjectivity, one rich reference germ and sign constraints are not consequences of these kernel equalities.
