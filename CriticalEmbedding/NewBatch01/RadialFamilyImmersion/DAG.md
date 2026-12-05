# Candidate AH31 · joint immersion readout for the material Gram family

One proposed theorem in `CriticalEmbedding/NewBatch01/RadialFamilyImmersion/Gram.lean`. The output names the actual coordinate maps and proves their joint smooth germs on the positive-radius chart. It supplies the three geometric inputs of B07 HD5 independently of that module's publication.

## Complete proposed Lean head

```lean
import CriticalEmbedding.NewBatch01.GramFamily.Smooth
import CriticalEmbedding.NewBatch01.RadialImmersion.Gram

noncomputable section

open GlobalEmbedding.Paper CriticalEmbedding.Phase1
open Set Filter Topology
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

variable {D Z V S Y E : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem mixedStress_gram_family_radial_immersion_at
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] Y)
    (e : (ℝ × E) ≃L[ℝ] StrongDual ℝ V)
    (G : D → QuadraticForm ℝ (StrongDual ℝ V)) (σ : D × Z → E) (Ψ : E → Z)
    {O : Set (D × Z)} (hO : IsOpen O)
    (hσ : ContDiffOn ℝ ∞ σ O)
    (hcoeff : ContDiffOn ℝ ∞ (fun q : D × Z =>
      quadraticCoefficientFunctional ((G q.1).comp
        (e.symm.trans (homogeneousCoordinateEquiv E)).symm.toLinearMap)) O)
    (hG : ∀ q ∈ O, (G q.1).PosDef)
    {X : Set E} (hX : IsOpen X) (himage : MapsTo σ O X)
    (hΨ : ContDiffOn ℝ ∞ Ψ X) (hleft : ∀ q ∈ O, Ψ (σ q) = q.2) :
    let ξ := fun q : D × Z => e (1, σ q)
    let ν := fun q : D × Z => (Real.sqrt (G q.1 (ξ q)))⁻¹ • ξ q
    let χ := fun q : D × (ℝ × Z) => q.2.1 • ν (q.1, q.2.2)
    let π := fun ζ : StrongDual ℝ V => ((e.symm ζ).1)⁻¹ • (e.symm ζ).2
    let Λ := fun q : D × StrongDual ℝ V => (Real.sqrt (G q.1 q.2), Ψ (π q.2))
    ∀ (p : D) (w : ℝ × Z), 0 < w.1 → (p, w.2) ∈ O →
      ContDiffAt ℝ ∞ χ (p, w) ∧
      ContDiffAt ℝ ∞ Λ (p, χ (p, w)) ∧
      ((fun q : D × (ℝ × Z) => Λ (q.1, χ q)) =ᶠ[𝓝 (p, w)] Prod.snd) ∧
      Λ (p, χ (p, w)) = w

end CriticalEmbedding.NewBatch01
```

The `O` hypothesis directly matches AH16a and the public family interface used by AH28. In particular the caller may choose any open subset of the product. Smooth finite coefficients are only required on this set, even though the radial inverse must be smooth at points of a separate ambient product. The proof below derives the required material germ locally. Neither the material model nor the angular model needs finite dimension, completeness or a measurable-space instance. The affine space `E` and physical model `V` retain the finite dimension used by the homogeneous coordinate equivalence and Gram-family theorem.

## Proof dependencies

| Step | Existing source | Specialization and new argument |
| --- | --- | --- |
| Joint forward chart | AH16a `mixedStress_gram_family_contDiffOn` | Call once with the displayed `σ,G,O`. For each `(p,z) ∈ O` its first field and openness give `ContDiffAt ℝ ∞ ν (p,z)`. Compose with the smooth map `(p,(r,z)) ↦ (p,z)` and multiply by the smooth radius projection. |
| Fixed slice at the same point | AH20 `mixedStress_gram_radial_immersion_at` | On the open slice at `(p,z)`, compose `hσ` with `z' ↦ (p,z')`. Use `hΨ` at the image via `himage` and `hX`. The same slice map is continuous, so eventually `(p,z') ∈ O`; `hleft` gives the exact local readout germ that AH20 requires. Its actual positive-radius identity gives `Λ (p,χ (p,w)) = w` and `G p (χ (p,w)) = w.1 ^ 2` at each admissible point. |
| Joint angular coordinate of the inverse | Actual fixed-`p` ambient inverse from AH20 | Postcompose the **fixed-material ambient C∞ map** by `Prod.snd`. The resulting function is literally `ζ ↦ Ψ (π ζ)`: it contains no material variable. Compose with `Prod.snd : D × StrongDual ℝ V → StrongDual ℝ V` to get the true joint angular coordinate. |
| Joint radial coordinate of the inverse | `quadraticCoefficientFunctional_apply_outer` and smooth continuous-linear-map evaluation | Write `L = e.symm.trans (homogeneousCoordinateEquiv E)` and `b q = quadraticCoefficientFunctional ((G q).comp L.symm.toLinearMap)`. Fix only the *angular* value `z` when extracting `ContDiffAt ℝ ∞ b p`: compose `hcoeff.contDiffAt (hO.mem_nhds hpz)` with `q ↦ (q,z)`. Pull that material germ to `D × StrongDual ℝ V` by `Prod.fst`. For arbitrary ambient `ζ`, `L ζ` is linear and `fun ij => L ζ ij.1 * L ζ ij.2` is jointly smooth by the finite coordinate projections, their products and `contDiffAt_pi`. By `quadraticCoefficientFunctional_apply_outer` and `L.symm_apply_apply` its evaluation by `b q` equals `G q ζ` identically. Thus `ContDiffAt.clm_apply` gives joint smoothness of the literal ambient reading. Apply `.sqrt` at its positive chart value supplied by AH20. Combine both joint coordinates by `.prodMk`. |
| Full product germ | The exact pointwise left inverse from the fixed-slice step at every admissible pair | The source set `{q : D × (ℝ × Z) \| 0 < q.2.1 ∧ (q.1,q.2.2) ∈ O}` is open by the projections. At any of its points, restrict the pointwise identity to this neighborhood to obtain the stated joint eventual equality. This is also a left inverse for every fixed positive-radius material slice. |

The local coefficient argument varies the material and the ambient covector simultaneously. AH20's slice smoothness by itself only pays for the material-independent second component. The canonical radial coordinate in the conclusion is the actual `Real.sqrt (G q.1 q.2)` even in transverse ambient directions.

## Specialization to existing guards

For one AH25 family restricted by AH26, take `O = U₁ ×ˢ W₁`, `X = X₁`, and the unchanged `σ = ψ` and `Ψ`. AH26 supplies the open sets and image map. Its analytic-on-neighborhood readout is smooth on `X₁`. AH25 supplies the original pointwise readout. Recover the stated `hcoeff` from AH23 on the same prescribed tangent chart and pull back by `Prod.fst` as in AH29. This application is a later consumer, with no need for the full AH29 head in the proposed theorem. For compact material and radial guards, the positive-radius and source conditions allow the C∞ outputs to be weakened directly to the two joint C¹ hypotheses of HD5. The exact fourth field supplies its pointwise left inverse. The material-uniform measure comparison remains a separate consumer when HD5 publishes.

The open set or an angular source slice may be empty. The local statement and the positive-radius requirement cover those cases without extra nonemptiness data. The dimension of a later Hausdorff measure is a choice in the consumer; this lemma constructs no measure.

## Ownership and pins

The direct GitHub check at `8a4c0b1a1d7ecdc28aa4786ee68487f88543194b` found the proposed `RadialFamilyImmersion/Gram.lean` absent. The 442 Issue 1 comments through `7446235738` were checked together with the existing project theorem inventory. B01's AH20 fixes a single material, AH26 restricts the ordinary readout, AH28 bounds a forward image, and AH30 identifies the centered algebraic pencil. None produces these joint positive-radius and ambient inverse germs. Original #6 P04/P05 retains the geometric residual and normal producer, #8/Q02 retains the physical wave and sampling problems, and B07 HD5/HD6 (`7444352324`) retain general uniform measure comparisons. At this revision both B07 uniform measure production paths still returned 404. This candidate imports only AH16a and AH20, which are published.

| Direct source | SHA256 |
| --- | --- |
| `GramFamily/Smooth.lean` | `13964b0e97272e418220a8e992198f4b82a4a8ec656adc2db0da530bedc898f7` |
| `RadialImmersion/Gram.lean` | `d69dee8710491385e580f6397d562b91fbc81f39d4c6a7db123abb45cd608b27` |
