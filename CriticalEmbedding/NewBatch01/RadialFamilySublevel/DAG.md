# AH28 candidate · radial sublevels for the same Gram family

One proposed theorem in `CriticalEmbedding/NewBatch01/RadialFamilySublevel/Gram.lean`.
The only source at the planning stage is this document. The material set is
`T`, the angular guard is `K`, and `I` is a compact set of positive radii.
The input estimate controls the Gram-unit angular evaluations. The two
conclusions concern the actual full-dimensional radial model and its image.

## Proposed declaration

```lean
import CriticalEmbedding.NewBatch01.GramFamily.Smooth
import CriticalEmbedding.NewBatch07.Sublevel.CoordinateMeasure
import CriticalEmbedding.NewBatch07.Sublevel.HausdorffEmbedding
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section

open GlobalEmbedding.Paper CriticalEmbedding.Phase1
open Set Filter Topology Module MeasureTheory Measure
open scoped ContDiff NNReal ENNReal

namespace CriticalEmbedding.NewBatch01

variable {D Z V S Y P : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

theorem mixedStress_gram_family_radial_model_and_image_sublevel_bound
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] Y)
    (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (G : D → QuadraticForm ℝ (StrongDual ℝ V)) (σ : D × Z → P)
    {T : Set D} {K : Set Z} {O : Set (D × Z)}
    (hT : IsCompact T) (hK : IsCompact K) (hguard : T ×ˢ K ⊆ interior O)
    (hσ : ContDiffOn ℝ ∞ σ O)
    (hcoeff : ContDiffOn ℝ ∞ (fun w : D × Z =>
      quadraticCoefficientFunctional ((G w.1).comp
        (e.symm.trans (homogeneousCoordinateEquiv P)).symm.toLinearMap)) O)
    (hG : ∀ w ∈ O, (G w.1).PosDef) :
    let ξ := fun w : D × Z => e (1, σ w)
    let ν := fun w : D × Z => (Real.sqrt (G w.1 (ξ w)))⁻¹ • ξ w
    let χ := fun p : D => fun w : ℝ × Z => w.1 • ν (p, w.2)
    (∀ p ∈ T, ∀ z ∈ K, G p (ν (p, z)) = 1 ∧
      (mixedStressPencil j C (ν (p, z))).ker =
        (mixedStressPencil j C (ξ (p, z))).ker) ∧
    ∀ I : Set ℝ, IsCompact I → I ⊆ Ioi 0 →
      let J := I ×ˢ K
      let M := fun p : D =>
        (Measure.hausdorffMeasure (finrank ℝ (ℝ × Z) : ℝ) :
          Measure (StrongDual ℝ V)).restrict (χ p '' J)
      ∃ m : ℝ, 0 < m ∧ (∀ r ∈ I, m ≤ r ^ 2) ∧
        ∀ μ : Measure Z, IsAddHaarMeasure μ →
          ∀ (B ε : ℝ) (A : ℕ), 0 < B → 0 < ε → 0 < A →
            let β := (A : ℝ)⁻¹
            (∀ p ∈ T, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
              homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                ∀ t : ℝ, 0 < t → t < ε →
                  μ {z ∈ K | |Q (ν (p, z))| ≤ t} ≤
                    ENNReal.ofReal (B * t ^ β)) →
            0 < m * ε ∧
              ∀ η : Measure (ℝ × Z), IsAddHaarMeasure η →
                ∃ (B₁ : ℝ) (b : ℝ≥0), 0 < B₁ ∧ 0 < b ∧
                  ∀ p ∈ T, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
                    homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                      ∀ t : ℝ, 0 < t → t < m * ε →
                        η {w ∈ J | |Q (χ p w)| ≤ t} ≤
                            ENNReal.ofReal (B₁ * t ^ β) ∧
                          M p {ζ | |Q ζ| ≤ t} ≤
                            ENNReal.ofReal (((b : ℝ) * B₁) * t ^ β)

end CriticalEmbedding.NewBatch01
```

The two unit and physical-kernel identities record what the specified
`j,C,e,G,σ` produce. They are fields of the existing AH16a output.
The ambient covector and original normalized test `Q` stay the same in all
three measures. The source exponent of the Hausdorff measure is
`finrank ℝ (ℝ × Z) = 1 + finrank ℝ Z` by
`Module.finrank_prod` and `Module.finrank_self`. Materials need only a real
normed space. The angular space may have dimension zero. Each of `T,K,I`
may be empty. The radius set may have zero Lebesgue measure.

## Proof dependencies and order

| Step | Existing producer | Specialization to these data |
| --- | --- | --- |
| 1. Joint unit covector | B01 `mixedStress_gram_family_contDiffOn` | Apply once to the displayed coefficients, `σ` and positive definite `G`. Its values on `T ×ˢ K` give the displayed unit and kernel identities. Its `ContDiffOn` result gives actual joint smooth germs at those points through `mem_interior_iff_mem_nhds`. |
| 2. One radial floor | B07 `compact_radial_sublevel_subset` | Apply on `I` to `r ↦ r^2`, continuously and strictly positive there. It produces one `m>0` for every subsequent measure, material, quadratic and threshold. For the empty set the same producer applies. |
| 3. One forward Lipschitz constant | Mathlib `ContDiffAt.exists_lipschitzOnWith` and `LocallyLipschitzOn.exists_lipschitzOnWith_of_compact` | The literal joint map `(p,(r,z)) ↦ r • ν(p,z)` is jointly smooth at each point of `T ×ˢ J` by step 1, smooth projections and scalar multiplication. Take a local Lipschitz neighborhood at each point, and one constant `L : ℝ≥0` on this compact product. At fixed `p ∈ T`, `Prod.edist_eq` specializes it to `LipschitzOnWith L (χ p) J`. Convexity is unnecessary. Keep this proof inside the proposed physical consumer. |
| 4. Model conversion | B07 `exists_coordinate_measure_factor`, Mathlib `Measure.prod_prod`, and `QuadraticForm.map_smul` | Fix the actual angular Haar measure and its given uniform `B,ε,A`. For any joint Haar `η`, the identity equivalence yields one `κ>0` comparing `η` with `volume.prod μ`. The original equality `Q(χ p (r,z)) = r² Q(ν(p,z))` and step 2 place every model sublevel inside `I ×ˢ {z ∈ K \| \|Q(ν(p,z))\| ≤ t/m}`. At `0<t<mε`, use the original bound at `t/m`. Choose `B₁ = max 1 ((κ : ℝ) * (volume I).toReal * (B*m^(-β)))`. Finiteness uses compactness of `I`; positivity survives zero volume. |
| 5. Intrinsic image | B07 HD1a `exists_hausdorff_image_factor_of_haar` for this very `η` | Select its `κH : ℝ≥0` and `b = 1 + κH * L ^ finrank ℝ (ℝ × Z)` before introducing `p,Q,t`. For the closed test `Aₜ = {ζ \| \|Q ζ\| ≤ t}`, `M p Aₜ` equals Hausdorff measure of `χ p '' ((χ p ⁻¹' Aₜ) ∩ J)` by `Measure.restrict_apply` and `image_preimage_inter`. HD1a with the same `L` on that subset bounds it by `b` times the step-4 model mass. Measurability of the test uses continuity of a quadratic in finite dimension. This argument only estimates the forward image. |

The input angular estimate quantifies over **all** materials in the compact
set before the proof chooses the uniform radial constants. The order after
fixing `I` is `m`, `μ`, the given uniform `B,ε,A`, `η`, then the common
`B₁,b`, followed by `p,Q,t`. Only `mε` and the constants change. The
power `β=1/A` stays fixed.

## Source pins and ownership

The target snapshot checked directly through GitHub was
`8baf34cc64f130b669be3ecf58c183cb5f5efed0`. All 419 Issue 1 comments
through `7445780956` were inspected for overlap. The mathematical source
is `yang-wc25/global-isometric-embedding` at
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`. Lines 1959–1965 supply the
angular quadratic-test context. Lines 2807–2829 use full angular/radial
coordinates for sampling; a sampling law, density control, and independence
of distinct labels require their respective original producers.

| Verified target source | Git blob | SHA256 |
| --- | --- | --- |
| B01 `GramFamily/Smooth.lean` | `a835a5d1c517acbb8f59af81a2e32cbde6ae1701` | `13964b0e97272e418220a8e992198f4b82a4a8ec656adc2db0da530bedc898f7` |
| B07 `Sublevel/Persistence.lean` | `aa3b9e4659a147b3fbcbd15504cdffe5fb2e34ea` | `008acc12f1df9e5971f6aaa8ca5f0a7337d20e8988d1c8e0f4257d1d320746a6` |
| B07 `Sublevel/CoordinateMeasure.lean` | `d8c2cf223cfb2c148cdd77bf8f1f41d7c609dc91` | `1a3d008f52e5fd12c38a99ad04d8b55e24ee9521c09331b24569e123a78d4b72` |
| B07 HD1a `Sublevel/HausdorffEmbedding.lean` | `a0fe18fece00fc2c70d6ce3f0687136e2b1cbf9e` | `519e58d0934bcfca5dae82e472522a7bfbe965294e3b2bea8212168c52d5160c` |
| B07 HD5/HD6 scope `Sublevel/UNIFORM_AREA_BLUEPRINT.md` | `22b03fb4de042f67fac83e63d5420cbdddd31a99` | `21eecbbd43d3b21ef51ff465094d9c228cc0aeec13874503599fa5ce5d458c6d` |

Mathlib is pinned to `56a005855ea17e0b0958f73ec801ae140b0a1679`.
B07 registered HD5/HD6 in Issue 1 comment `7444352324`. Their exact
interfaces take a joint inverse with actual left-inverse identities.
HD5 gives the two measure comparison directions with common constants.
HD6 bounds the weighted pushforward. At the target pin, both proposed
production paths returned 404. Neither prospective module is a dependency
of this forward estimate. HD1a is the published generic area producer.
AH24 and proposed AH27 keep one material fixed, and their estimates do not
give constants uniform over the materials in `T`.

For a native application, AH25 already produces the displayed angular
estimate for its original closed `K`, the same family `ψ` and tangent
cometric. Its original `V₀ ×ˢ W` is open; each compact
`T ⊆ V₀` satisfies `T ×ˢ K ⊆ V₀ ×ˢ W`. The reference-family theorem
retains the joint smoothness of `ψ` there. AH23 produces the native
coefficient regularity from the prescribed metric, pulled back by
`Prod.fst` on this product. AH25 already proves the required positivity
on the same material set. These fully specified upstream facts permit
using the original radius of the AH25 angular guard. A reverse area
comparison with a guarded readout would instead use AH26 and HD5.
