# A fixed outer cutoff inside one actual spatial-center integral

This proposal is a consumer of the registered continuous-center envelope
and the already strict-checked half-Hermitian kernel. It connects the
single originating-chart integral at TeX 2987–2992 with the fixed outer
observation cutoff at TeX 3022–3024. The manuscript source is commit
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`.

The proposed production file is
`CriticalEmbedding/NewBatch08/HermitianCenterIntegral.lean`, owned by the
B08 root. It has one public theorem. Its separate consumer file is
`HermitianCenterIntegralChecks.lean`, owned by the existing independent
auditor. No Lean source has been written at plan recording.

## Full interface before implementation

```lean
open MeasureTheory
open scoped SchwartzMap ContDiff

namespace CriticalEmbedding.NewBatch08

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem halfHermitianKernel_centerIntegral_cutoff_jet_le
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {O S : Set E} (hO : IsOpen O) (hS : MeasurableSet S)
    {x : E} (hx : x ∈ O) {d ell R A Af Ag : ℝ}
    (hd : 0 < d) (hdell : d ≤ ell) (hR : 0 < R)
    (hA₀ : 0 ≤ A) (hAf₀ : 0 ≤ Af) (hAg₀ : 0 ≤ Ag)
    (χ : E → ℝ) (f g : E → 𝓢(E, EuclideanSpace ℂ ι))
    (K N J j : ℕ) (hK : Module.finrank ℝ E < K) (hj : j ≤ J)
    (hχ : ContDiffOn ℝ J χ O)
    (hone : ∀ p ∈ S, Set.EqOn χ (fun _ => 1) (O ∩ Metric.ball p R))
    (hA : ∀ p ∈ S, x ∉ Metric.ball p R → ∀ i ≤ J,
      ell^i * ‖iteratedFDeriv ℝ i (fun y => χ y - 1) x‖ ≤ A)
    (hf : ∀ p ∈ S, schwartzPacketPrice (K+N) J (f p) ≤ Af)
    (hg : ∀ p ∈ S, schwartzPacketPrice 0 J (g p) ≤ Ag)
    (hQ : AEStronglyMeasurable
      (fun p => iteratedFDeriv ℝ j
        (fun y => (χ y - 1) * ((1/2 : ℝ) *
          hermitianReal (centeredProfile d p (f p) y)
            (centeredProfile d p (g p) y))) x) (μ.restrict S)) :
    let Q := fun p => iteratedFDeriv ℝ j
      (fun y => (χ y - 1) * ((1/2 : ℝ) *
        hermitianReal (centeredProfile d p (f p) y)
          (centeredProfile d p (g p) y))) x
    IntegrableOn Q S μ ∧
      (d ^ Module.finrank ℝ E)⁻¹ * (d^j * ‖∫ p in S, Q p ∂μ‖) ≤
        ((d/R)^N * (2^J * A * ((2^J * (Af*Ag))/2))) *
          (∫ y : E, ((1 + ‖y‖)^K)⁻¹ ∂μ)

end CriticalEmbedding.NewBatch08
```

The same cutoff `χ` is fixed for the entire originating window. Its plateau
has the stated common radius around each selected center in `S`; the theorem
does not replace the outer cutoff by a separately chosen cutoff for each
packet. The profiles may vary with the center, but their two original
Schwartz prices have common nonnegative caps. The cutoff table is needed
only at the fixed observer and outside the relevant plateau ball, exactly
as in the existing W6h theorem.

The integrand is the actual order-`j` observer jet of the cutoff defect.
Its a.e. strong measurability is explicitly supplied on the selected center
set. Absolute integrability is a conclusion. No norm bound on this target
integrand or on its integral is an input. The nonnegative price caps also
make the empty-center case and zero profiles legitimate. `j=J=0`, `N=0`,
empty coordinate arrays and dimension zero are retained. The same Haar
normalization appears on both sides; the displayed reference integral
does not assume that an arbitrary Haar measure has unit mass.

## Dependency graph and reuse

1. For each `p ∈ S`, apply
   `halfHermitianKernel_cutoff_defect_jet_le` to the actual `f p`, `g p`,
   fixed `χ` and common `x`. Monotonicity in the two nonnegative profile
   prices gives `W(p)^K * (d^j * ‖Q p‖) ≤ C`, with exactly the displayed
   `C = (d/R)^N * (2^J*A*(2^J*(Af*Ag)/2))`.
2. Divide by the strictly positive `d^j` and extend `Q` by zero outside
   `S`. Mathlib `aestronglyMeasurable_indicator_iff` transfers the actual
   measurability hypothesis; the nonnegative constant gives the envelope
   bound outside `S`. No regularity of the boundary of `S` is needed.
3. Apply the two-leaf `ContinuousCenterEnvelope` interface to this actual
   indicator with numerical cap `C/d^j`. It produces its integrability
   and bounds its normalized Bochner integral. The exact Haar dilation
   has already been proved by the pinned `scaledMomentKernel_integral`;
   this consumer does not repeat it or any integration theory.
4. Mathlib `integrable_indicator_iff` and `integral_indicator` identify
   the same function with the integral restricted to `S`. Multiply the
   obtained inequality by `d^j`, cancel this positive factor in the price,
   and retain the actual half factor once.

## Ownership and mathematical limits

This statement bounds the integral of an observer jet. It does not identify
that object with an observer derivative of an integral. Such interchange
requires local domination and regularity uniformly in a neighborhood of
the observer. It also performs no angular integration, Fubini interchange,
window sum, coordinate transport, or comparison with a discrete sample.

The supplied slots must still be identified with the full physical complex
velocity after reconstruction, including its frame, connection and cutoff
terms. The complete doubled-carrier term must be subtracted before the
half-Hermitian identity is used. The original Q03.02 Taylor mean and Q03.05
sampling/quadrature producers keep those responsibilities. This consumer
does not construct a principal mean column, its Gaussian mass, a right
inverse, the installed map, or Theorem 1.

The new one-theorem scope is excluded from the frozen fifteen-declaration
cutoff/grid aggregate and from the published twenty-declaration W6/W7
packet. It must receive its own strict source check, exact independent
axiom query, concrete consumer and later aggregate gate.
