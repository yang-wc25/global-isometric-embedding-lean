# Analytic sampling weights and smooth sections on the physical angular torus

Two proposed independent consumers use the existing scalar sampling data and the actual charted structures of the physical torus and the slow bundle. The first chooses one table and preserves its error estimate for all later target spaces. The second works for **every supplied table and finite frequency set**. Thus it applies directly to the exact witnesses returned by the existing frequency-coefficient consumer, including its particular finite support and sample points. Separate uses of an existential theorem need not choose equal witnesses.

The proposed location is `CriticalEmbedding/NewBatch05/ChecksTorusSmoothness.lean` in namespace `CriticalEmbedding.NewBatch05.ChecksTorusSmoothness`. The proposed two public names are `exists_analytic_torus_sampling_weights` and `contMDiff_sampled_frequency_sections`. This document specifies candidate statements for review. It creates no Lean source or claim.

## Imports and local names for both complete headers

```lean
import CriticalEmbedding.NewBatch05.TorusSmoothness
import CriticalEmbedding.NewBatch05.ChecksTorusApproximation
import CriticalEmbedding.NewBatch05.PullbackKernelAtlas
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section

universe u

open Bundle Manifold
open CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation.TerminalHaar
open GlobalEmbedding.Paper
open scoped ContDiff BigOperators

namespace CriticalEmbedding.NewBatch05.ChecksTorusSmoothness

private abbrev AngleModel := EuclideanSpace ℝ (Fin 1)
```

The two local angular chart instances are exactly the ones in UT34. `AngularTorus P` is the existing abbreviation `P → Real.Angle`, and its vector model is `P → EuclideanSpace ℝ (Fin 1)`. [Actual UT34](TorusSmoothness.lean) · [Original alias and polynomial](../Installation/TerminalHaar.lean) · [Existing frequency-coefficient consumer](ChecksTorusApproximation.lean)

## First complete header

```lean
theorem exists_analytic_torus_sampling_weights
    {P : Type*} [Fintype P] (ε δ M : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hM : 0 ≤ M) :
    letI : ChartedSpace AngleModel Real.Angle := realAngleChartedSpace
    letI : ChartedSpace (P → AngleModel) (AngularTorus P) :=
      freeFiniteProductChartedSpace (fun _ : P => AngleModel) (fun _ : P => Real.Angle)
    ∃ (m : ℕ) (τ : Fin m → AngularTorus P)
      (p : Fin m → ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ)),
      (∀ j, ContMDiff 𝓘(ℝ, P → AngleModel) 𝓘(ℝ, ℝ) ω
        (torusPolynomial (p j))) ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
        (θ : AngularTorus P) (v : Fin m → E) (w : E),
        (∀ j, ‖v j‖ ≤ M) →
        (∀ j, dist (τ j) θ < δ → ‖v j - w‖ ≤ ε / 2) →
        ‖(∑ j, torusPolynomial (p j) θ • v j) - w‖ < ε
```

Obtain `⟨m, τ, p, herr⟩` once via `exists_torusPolynomial_sampling.{u, _} (P := P) ε δ M hε hδ hM`. Use `(contMDiff_integerRowCharacter_and_torusPolynomial P ω).2 (p j)` for each selected weight. Return the original `herr` unchanged for the very same witnesses. The metric neighborhood has the orientation `dist (τ j) θ < δ` and the conclusion is the original strict inequality. The metric and all algebra on the target are exactly those in UT33. No positivity or sum-to-one property of the approximating polynomials is used. [Original sampling quantifiers](TorusSamplingWeights.lean) · [Angular regularity](TorusSmoothness.lean)

## Second complete header

```lean
theorem contMDiff_sampled_frequency_sections
    {P : Type*} [Fintype P] {m : ℕ}
    (τ : Fin m → AngularTorus P)
    (p : Fin m → ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ))
    (S : Finset (P → ℤ))
    {G H Y W : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
    {I : ModelWithCorners ℝ G H} [TopologicalSpace Y] [ChartedSpace H Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {V : Y → Type*} [∀ y, TopologicalSpace (V y)]
    [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
    [TopologicalSpace (TotalSpace W V)] [FiberBundle W V] [VectorBundle ℝ W V]
    (F : (y : Y) → AngularTorus P → V y)
    (hτ : ∀ j, ContMDiff I (I.prod 𝓘(ℝ, W)) ∞
      (fun y => TotalSpace.mk' W (E := V) y (F y (τ j)))) :
    letI : ChartedSpace AngleModel Real.Angle := realAngleChartedSpace
    letI : ChartedSpace (P → AngleModel) (AngularTorus P) :=
      freeFiniteProductChartedSpace (fun _ : P => AngleModel) (fun _ : P => Real.Angle)
    let IT := 𝓘(ℝ, P → AngleModel)
    let πY : ContMDiffMap (I.prod IT) I (Y × AngularTorus P) Y ∞ :=
      ⟨Prod.fst, contMDiff_fst⟩
    letI : FiberBundle W ((πY : Y × AngularTorus P → Y) *ᵖ V) :=
      FiberBundle.pullback (B' := Y × AngularTorus P) (F := W) (E := V) πY
    let a : (P → ℤ) → (∀ y, V y) := fun k y =>
      ∑ j, (p j).1 k • F y (τ j)
    let b : (P → ℤ) → (∀ y, V y) := fun k y =>
      ∑ j, (p j).2 k • F y (τ j)
    let Q : ∀ y, AngularTorus P → V y := fun y θ =>
      ∑ k ∈ S, ((integerRowCharacter k θ).cos • a k y +
        (integerRowCharacter k θ).sin • b k y)
    (∀ k : P → ℤ,
      ContMDiff I (I.prod 𝓘(ℝ, W)) ∞
        (fun y => TotalSpace.mk' W (E := V) y (a k y)) ∧
      ContMDiff I (I.prod 𝓘(ℝ, W)) ∞
        (fun y => TotalSpace.mk' W (E := V) y (b k y))) ∧
    ContMDiff (I.prod IT) ((I.prod IT).prod 𝓘(ℝ, W)) ∞
      (fun z : Y × AngularTorus P =>
        TotalSpace.mk' W (E := (πY : Y × AngularTorus P → Y) *ᵖ V) z (Q z.1 z.2))
```

The data `m, τ, p, S` are supplied before the base and bundle in this contract. The source and target models of the joint map are the slow/angular product model and its product with the original model fiber. Its value lies over `z` in the actual total space of the pullback along the first projection. The proof only requires smoothness of the sections at the selected sample angles. The values of `F` away from those angles are free.

### Source-checked proof dependencies for the second header

1. For a fixed `k`, use `ContMDiff.sum_section (s := Finset.univ)` with `t := fun (j : Fin m) (y : Y) => (p j).1 k • F y (τ j)`. Each premise is `(hτ j).const_smul_section (a := (p j).1 k)`. The second table gives the analogous proof for `b k`. Both finite sums take place in `V y`. The operations section in the pin needs the vector-bundle structure in the header and no separate smooth-vector-bundle or manifold registration. [Mathlib section operations, pinned](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/ContMDiffSection.lean#L138) · [Earlier reuse inventory](SAMPLED_COEFFICIENT_SECTION_REUSE.md)

2. Put `J := I.prod IT`, `B := Y × AngularTorus P`, and use exactly the `πY` and `FiberBundle.pullback … πY` from the statement. For any slow section `s : ∀ y, V y` with `hs : ContMDiff I (I.prod 𝓘(ℝ,W)) ∞ (fun y => TotalSpace.mk' W (E := V) y (s y))`, its section of the actual pullback has value `v z := TotalSpace.mk' W (E := (πY : B → Y) *ᵖ V) z (s (πY z))`. The assertion `ContMDiff J (J.prod 𝓘(ℝ,W)) ∞ v` follows from `(contMDiff_into_pullback_iff (F := W) (E := V) J πY v).mpr ⟨contMDiff_id, hs.comp πY.contMDiff⟩`. The first term is the identity on the **whole** base `B`. In the second term `Pullback.lift πY (v z)` is definitionally `⟨πY z, s (πY z)⟩`. Fiber nonemptiness for this existing criterion follows from zero in `V y`. Apply this construction to `a k` and `b k`. [Existing pullback criterion](PullbackKernelAtlas.lean#L36) · [Definition of the actual lift](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Bundle.lean#L138)

3. For both angular factors use `(contMDiff_integerRowCharacter_and_torusPolynomial P ∞).1 k`, select `.2.1` for cosine or `.2.2` for sine, then compose with `contMDiff_snd` from `J` to `IT`. The scalar order for this combination is ∞. For the actual pulled bundle, the pin supplies the topology of the total space, fiber topologies, its `SMul`, `AddCommMonoid` and `Module`. If instance search needs the actual additive group, install it **inside the proof** by `letI (z : B) : AddCommGroup (((πY : B → Y) *ᵖ V) z) := inferInstanceAs (AddCommGroup (V (πY z)))`. Likewise use the canonical `VectorBundle.pullback (B' := B) (𝕜 := ℝ) (F := W) (E := V) πY` for the pulled vector-bundle instance. The locally installed fiber-bundle instance in the statement and in the existing smoothness criterion is the same construction on the same bundled map. [Pinned vector pullback](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Constructions.lean#L182) · [Existing original-fiber group adaptation](MaterialRowPullback.lean#L24) · [Pinned source and target projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/ContMDiff/Constructions.lean#L123)

4. For each `k ∈ S`, apply the scalar maps' `.smul_section` to the two genuine pulled sections, then combine them by `.add_section`. The outer `ContMDiff.sum_section (s := S)` yields the exact total-space function displayed in the header. Pointwise scalar multiplication, addition and the finite sum agree with the original fiber expressions by the inherited operations. This proof works even on an arbitrary supplied truncation `S`, so it needs no support-containment premise for regularity. [Pinned variable-scalar and additive rules](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/ContMDiffSection.lean#L120)

### Using the existing finite-spectrum witnesses without reselecting

Obtain `⟨m, τ, p, S, hsupport, hcoeff⟩` once from `ChecksTorusApproximation.sampled_family_frequency_coefficients`. Pass those exact `τ, p, S` to the second candidate and the true slow sample-section proofs for that `τ`. Its three local definitions `a, b, Q` have the same value expressions as in the existing theorem. When the actual fibers also come with the normed-space instances of that theorem, `hcoeff Y V F y θ` supplies the equality with the very same sampling sum and its conditional pointwise error estimate. Only that existing estimate consumes the two pointwise bounds. Regularity for an arbitrary finite truncation alone does not give the sampling identity for that truncation. For an analytic-weight reading of those specific `p j`, use `(contMDiff_integerRowCharacter_and_torusPolynomial P ω).2 (p j)` directly on those witnesses. [Existing witness, support and equality](ChecksTorusApproximation.lean#L76)

The second header permits arbitrary corners on the slow base, zero fibers, an empty slow base, and empty sampling or support types. The angular factor permits empty `P`. Empty sums are genuine zero sections, and multiplication by a negative coefficient uses the original real module. The angular theorem supplies both ω and ∞, while the slow sample hypothesis in the second header gives joint ∞. Physical sample bounds, an angular modulus, reference epimorphism and endpoint remain in their original owners' work.

## Candidate independent validation

If separately registered, a reader can query the exact fully qualified UT34 producer and these two new consumer names. An additional anonymous use can specialize the first at `Fin 0` and `M = 0`, and instantiate the second with the actual witness returned by the existing finite-spectrum consumer. This would check the identification of the three expressions without introducing another public producer or reselecting a witness. Keep new declarations distinct from reused imports in any query tally. The earlier five-query approximation packet and its frozen source, historical objects and receipts remain separate. This plan is based on pinned Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`, UT33's verified sampling source and UT34's source-02 strict receipt. No elaboration or publication of either candidate is asserted.
