# R1.F. Two fixed marks on the same coefficient spheres

Proposed path `CriticalEmbedding/ThirdBatch06/RegularContainingGraphFixedMarks.lean`. One anonymous consumer of the planned R1 public theorem and the published Stress fixed-mark calculus. The declaration inventory is `publicNames=[]`. The head includes both imports, opens and the complete declaration. Its 2,185 UTF-8 bytes include the final LF.

```lean
import CriticalEmbedding.Stress.NonpolarIncidenceGraph
import CriticalEmbedding.ThirdBatch06.RegularContainingGraph

namespace CriticalEmbedding.ThirdBatch06

open Set CriticalEmbedding.Stress
open scoped BigOperators ContDiff InnerProductSpace

example {E W₀ W₁ I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [Fintype I]
    (A : I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (R : I → ℝ)
    (hR : ∀ i, 0 < R i) (henergy : ∀ i, ‖fourEnergyColumns (A i)‖ = R i)
    (row₀ : I → W₀ →L[ℝ] ℝ) (row₁ : I → W₁ →L[ℝ] ℝ)
    (l₀ l₁ : E) (r₀ r₁ : I → EuclideanSpace ℝ (Fin 4))
    (c₀ : W₀ →L[ℝ] ℝ) (c₁ : W₁ →L[ℝ] ℝ)
    (hnon : ∀ i, heightRieszColumns l₀ (r₀ i) ∉ Submodule.span ℝ {fourEnergyColumns (A i)})
    (k : ℕ) (hk : k ≤ Fintype.card I) (κ : ℝ) (hκ : 0 < κ)
    (hfloor : ∀ s : Finset I, s.card = k → ∀ w,
      κ * ‖w‖ ^ 2 ≤ ∑ i ∈ s, (row₀ i w) ^ 2)
    (hzero₀ : ∀ w, c₀ w + (∑ i, row₀ i w * ⟪l₀, A i (r₀ i)⟫_ℝ) = 0)
    (hzero₁ : ∀ w, c₁ w + (∑ i, row₁ i w * ⟪l₁, A i (r₁ i)⟫_ℝ) = 0) :
    let f₀ := fun H : fixedMarkTangents A => c₀ + fixedMarkIncidence row₀ A R l₀ r₀ H
    let f₁ := fun H : fixedMarkTangents A => c₁ + fixedMarkIncidence row₁ A R l₁ r₁ H
    let f := fun H : fixedMarkTangents A => (f₀ H, f₁ H)
    let D := fderiv ℝ f 0
    let K := D.ker
    D = (fixedMarkIncidenceLinear row₀ A l₀ r₀).prod
        (fixedMarkIncidenceLinear row₁ A l₁ r₁) ∧
      (∀ H : fixedMarkTangents A, ∀ i,
        ‖hemispherePoint (R i) (fourEnergyColumns (A i)) (H i)‖ = R i) ∧
      Module.finrank ℝ K + Module.finrank ℝ D.range = Module.finrank ℝ (fixedMarkTangents A) ∧
      ∃ (V : Set (fixedMarkTangents A)) (W : Set K) (g : K → fixedMarkTangents A),
        IsOpen V ∧ 0 ∈ V ∧ IsOpen W ∧ (0 : K) ∈ W ∧ ContDiffOn ℝ ∞ g W ∧
          V ∩ f ⁻¹' {0} ⊆ g '' W ∧ g '' W ⊆ V ∩ f₀ ⁻¹' {0}
```

## Proof obligations

1. Use both pointwise physical root equations at the same coefficient tuple. Extensionality of continuous linear maps, the identity `hemispherePoint (R i) (fourEnergyColumns (A i)) 0 = fourEnergyColumns (A i)` and the four-column inner-product identity give each translated covector's zero value at the chart origin. Keep the two constant covectors in their respective target spaces.
2. Apply `fixedMarkIncidence_contDiff` at each mark and add the constant covector. Apply `fixedMarkIncidence_hasFDerivAt` at each mark, then `hasFDerivAt_const_add_iff` and `HasFDerivAt.prodMk`. The resulting derivative identifies the actual joint `D` with the product of the two printed physical continuous linear maps on the same tangent space. At the first mark `fixedMarkIncidenceLinear_surjective` uses nonpolarity and the named-list Gram floor to give the required surjectivity. A local classical instance supplies decidable equality on labels.
3. Apply R1 at the origin on the full open chart domain to those two translated functions. Its shared graph covers their joint zero set locally. Every point of its image satisfies the complete first equation, including the offset.
4. For each tangent tuple and each label, apply `hemispherePoint_mem` using the positive radius, the initial norm and radial orthogonality of that tangent. Its norm conclusion applies in particular to every tuple in the graph image.
5. Return the dimension equality for the kernel and range of the original joint derivative and the two inclusions for that same graph. The ambient-domain inclusion supplied by R1 specializes to the full chart space.

## Fixed data and geometric scope

Both marks use the same physical coefficients and radii. Their rows, left representatives, energy columns, constant covectors and stress-fiber models are separate. The original one-mark regular-level theorem gives a chart for a single unshifted equation. Here only the first differential needs to be onto, and the second can be singular. The formal constants may be the readings of a fixed auxiliary polynomial at two actual marks once the geometric owner supplies those identifications. Their independent types and the two compatible root equations alone provide no common polynomial.

The original Stress owner retains construction of the actual marks and fibers, identification between the four-column chart tangent and the radial operator tangent, geometric joint rank bounds, moving-mark derivatives, the incidence atlas and countable smooth image covers. This proposal records zero Lean invocations. [Fixed-mark Stress calculus](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/f182a8b8d3ca060e865b3326c327b94dac23b1db/CriticalEmbedding/Stress/NonpolarIncidenceGraph.lean#L33-L146) · [R1 contract](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/f182a8b8d3ca060e865b3326c327b94dac23b1db/CriticalEmbedding/ThirdBatch06/RegularContainingGraphBlueprint.md) · [Fixed manuscript](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1496-L1520)
