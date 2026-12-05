# H30. Produce all spectral-window inputs from one crossing certificate

Proposed source CrossingSpectralInputs.lean, one public theorem, owned by root.
The same complete crossing frame supplies the central algebra. Actual joint
smoothness and table-matching germs at the crossing s=0 supply the local
geometric host. The theorem chooses a positive quadratic center inside any
prescribed positive outer time budget and returns exactly the inputs needed
by the existing H24 consumer. No second frame or right-sign election occurs.
This is a preimplementation contract, not a completed Lean result.

## Complete proposed Lean signature

```lean
import CriticalEmbedding.NewBatch06.SpectralCenter
import CriticalEmbedding.NewBatch06.PhysicalCompatibilityForms
import CriticalEmbedding.NewBatch06.PhysicalCompatibilityChart

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise

namespace CriticalEmbedding.NewBatch06

theorem exists_spectral_inputs_of_physical_crossing
    {P W ι κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [AddCommGroup W] [Module ℝ W]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X F : P × ℝ → W →ₗ[ℝ] Matrix ι (Fin 2) ℝ) (b : Fin 2 → W) (p₀ : P)
    (X₀ F₀ : Matrix ι κ ℂ) (a c₀ c₁ : κ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (ha : 0 < physicalRealForm X₀ F₀ a a)
    (hc : 0 < physicalRealForm X₀ F₀ c₀ c₀)
    (hac : physicalRealForm X₀ F₀ a c₀ = 0)
    (hread : ∀ s : ℝ,
      physicalCompatibilityRealForm X₀ F₀ a (c₀ + s • c₁) = 0 ∧
      physicalCompatibilityImagForm X₀ F₀ a (c₀ + s • c₁) = 0 ∧
      physicalImagForm X₀ F₀ a (c₀ + s • c₁) = s)
    (hX : ∀ v : Fin 2, ∀ᶠ z in 𝓝 (p₀, (0 : ℝ)),
      ContDiffAt ℝ ∞ (fun y => X y (b v)) z)
    (hF : ∀ v : Fin 2, ∀ᶠ z in 𝓝 (p₀, (0 : ℝ)),
      ContDiffAt ℝ ∞ (fun y => F y (b v)) z)
    (hmatch : ∀ᶠ s in 𝓝 (0 : ℝ),
      physicalRightColumns (X (p₀, s)) b = X₀ * realPairColumns a (c₀ + s • c₁) ∧
      physicalRightColumns (F (p₀, s)) b = F₀ * realPairColumns a (c₀ + s • c₁)) :
    ∃ q : ℚ, ∃ l t₀ r μ : ℝ,
      0 < l ∧ l < t₀ ∧ t₀ < r ∧ r < δ ∧ 0 < μ ∧
      (∀ v : Fin 2, ∀ᶠ z in 𝓝 (p₀, t₀),
        ContDiffAt ℝ ∞ (fun y => X y (b v)) z) ∧
      (∀ v : Fin 2, ∀ᶠ z in 𝓝 (p₀, t₀),
        ContDiffAt ℝ ∞ (fun y => F y (b v)) z) ∧
      (∀ᶠ s in 𝓝 t₀,
        physicalRightColumns (X (p₀, s)) b = X₀ * realPairColumns a (c₀ + s • c₁) ∧
        physicalRightColumns (F (p₀, s)) b = F₀ * realPairColumns a (c₀ + s • c₁)) ∧
      (∀ᶠ s in 𝓝 t₀, ∀ u : ℂ, physicalCompatibilityCurve
        (X₀ * realPairColumns a (c₀ + s • c₁))
        (F₀ * realPairColumns a (c₀ + s • c₁)) u = 0 ↔ u = 0) ∧
      (phaseRowGram (X₀ * realPairColumns a (c₀ + t₀ • c₁))
        (F₀ * realPairColumns a (c₀ + t₀ • c₁))).PosDef ∧
      (phaseRowGram (X₀ * realPairColumns a (c₀ + t₀ • c₁))
        (F₀ * realPairColumns a (c₀ + t₀ • c₁)) 0 1).im ≠ 0 ∧
      (∀ s ∈ Icc l r, μ ≤
        deriv (planeSpectralRatio (physicalRealForm X₀ F₀)
          (physicalImagForm X₀ F₀) a c₀ c₁) s) ∧
      planeSpectralRatio (physicalRealForm X₀ F₀) (physicalImagForm X₀ F₀)
        a c₀ c₁ t₀ = quadraticSurd q

end CriticalEmbedding.NewBatch06
```

## Dependency chain and proof strategy

1. `Filter.Eventually.eventually_nhds` upgrades each supplied neighborhood
   of smooth matrix evaluations to a neighborhood of centers with the same
   neighborhood property. Pull back along s↦(p₀,s), and combine the finite
   pair with `eventually_all`. Apply the same neighborhood lemma to hmatch.
   A real metric-ball basis gives epsilon>0 where all three conclusions
   hold at every central s with |s|<epsilon. This does not infer openness
   of a merely pointwise C-infinity locus.
2. Set the outer radius to min(delta,epsilon). Apply the already proved
   `planeSpectralRatio_quadratic_center` once, using the fixed physical
   forms, their existing symmetry/alternation theorems, and precisely
   ha,hc,hac,hread. Its output has0<l<t₀<r<min(delta,epsilon), the same
   selected q, and derivative strictly greater than
   mu=1/sqrt(planeDiscriminant S J a c₀). The existing discriminant-window
   theorem proves mu>0.
3. `phaseRowGram_realPair_eq_block` transfers the original restricted
   Hermitian positivity and imaginary entry=s to the actual reference
   tables. The existing compatibility-form equivalence gives the actual
   phase compatibility matrix zero. No new Gram calculation is proved.
4. At the chosen t₀, step1 transfers the original hX,hF,hmatch germs.
   Intersect the matching germ with the open interval(l,r). For every such
   s, actual physicalRightColumns match the same reference pair, the
   symplectic entry is zero, and its imaginary Gram entry is s>0. Apply
   the already proved `physicalCompatibility_simple_root`; its global
   zero-only conclusion gives the required hzero germ for the same tables.
   All remaining outputs are the original center theorem's values.

The theorem does not assume the desired target, derivative floor,
compatibility-root conclusion, positive Gram or nonzero imaginary entry.
They are produced from the same certificate inside the existing geometric
host. It accepts no rank or reading-independence input because those were
used by H18/H19 to produce the complete certificate supplied here. It
neither replaces that producer nor claims that arbitrary input data admit
such a certificate. Parameter P remains arbitrary real normed; the later
H24 smooth-time step uses its separately explicit CompleteSpace P.

H29 at t₀=0 can supply the three germ hypotheses from primitive physical
frames. H19 supplies the crossing certificate for its same reference
matrices and selected right sign. The original opening must still connect
those actual data and reference bases; H30 performs no such independent
geometric election. Every output in H24's input list then comes from one
fixed frame and one chosen quadratic center. Source creation, actual
compilation, and publication await independent review and Issue registration.
