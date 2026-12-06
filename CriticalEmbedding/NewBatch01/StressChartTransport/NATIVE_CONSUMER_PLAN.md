# AH39 A2: native moving-coordinate anonymous consumer

Registered in [Issue 1, comment 7449805655](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7449805655) after the lead and all three existing roles reviewed the exact contract. This document records the phase-one boundary before implementation. The executor is offline. The existing producer01 and Consumer01, their heads and public-name count remain unchanged. This proposal adds no public theorem and does not claim any original physical election or P02 node.

Registered exclusive path: CriticalEmbedding/NewBatch01/StressChartTransport/NativeConsumer.lean.

## Concrete integration risk

Consumer01 checks AH39-to-AH30 with a fixed kernel model. It does not check transport of AH38's full native metric output through a changed nullity predicate, including the dependent codomain of H. This observer will check that exact remaining boundary with the original j(p), B(p), e, center and arbitrary native g. All chart/metric quantifier ordering and the single chosen family remain in the statement.

The complete registered head is reproduced verbatim at the end of this document and in the separately hashed header text. It has six universes and the same seventeen typeclass inputs as AH38. The stress identification is now j:D→(S≃ₗSymmetricSquare V). The only coordinate-regularity premise is smoothness on O of the literal relative J, written with two deterministic lets C and J. Raw B is smooth on O. Center onto, square dimension, corank r≥4 and the full center angular normal-onto premise remain supplied. The center is the final elected point, with the same e.

The first pre-registration spelling additionally named the deterministic inverse R and Bfix in the type; neither is needed in this raw-output statement. Those two unused lets were removed in v2 before registration, and v1 remains preserved. This is a static clarity revision, not a Lean failure. Bfix will be the exact source-right inverse transform from AH39, named in the proof without introducing a choice.

## Reuse and fine graph

- NC0: compare the proposed path and latest claims; freeze the full anonymous head, this plan and actual import closure before implementation.
- NC1: invoke the sole AH39 producer once with the same j/B/p0/O. Retain its center equality, fixed-row smoothness and all-p/all-covector true-kernel equality.
- NC2: use the center row equality and j(p0) to transport the supplied onto, corank and entire angular Riesz normal-onto data to Bfix. Do not infer normal-onto from right-kernel equality alone.
- NC3: invoke AH38 once at j(p0), Bfix and the same e. Its witnesses d/U0/H/Ψ/z0 precede every metric g and physical map x.
- NC4: rewrite the true kernels for all p and covectors into the actual moving-j spelling. The dependent H target changes only by its nullity-predicate equality; preserve angle values, Ψ, ψ, δ and the native normalized covectors.
- NC5: retain the same open sets, closed guard, whole readout-fiber iff and uniform Haar/sublevel bound over every supplied compact T. No sampler, probability law, signed frame or physical election is produced.
- NC6: after executor restoration, compile this anonymous observer strictly against the actual successfully compiled Fixed and published AH38 objects. Retain exact source/output/status. The observer has no new name for #print axioms; the single public AH39 producer still receives the complete native query. Include this observer in independent and canonical explicit validation only after its exact source exists.

Edges: NC0→NC1; NC1→NC2; NC2→NC3; NC1+NC3→NC4→NC5→NC6.

Planned direct imports:
- CriticalEmbedding.NewBatch01.StressChartTransport.Fixed (registered but uncompiled and not yet a production .lean file).
- CriticalEmbedding.NewBatch01.NativeOrdinaryFamily.Reference (published AH38, immutable source blob 5635bce51cd6b391aaaef33f7e504af9e0831922).

The observer's compilation context must explicitly repeat AH38's namespace openings; imports do not inherit them:
```lean
noncomputable section
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.Coefficients.Continuation Bundle Manifold
open Set Filter Topology Module MeasureTheory Measure
open scoped ContDiff ENNReal
namespace CriticalEmbedding.NewBatch01
```
The existing consumer's smaller opening list is insufficient for this full native statement. This context addition does not alter the 4208-byte proposed head.

Mathlib pin 56a005855ea17e0b0958f73ec801ae140b0a1679; globalEmbedding pin 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b; unchanged Lake configuration. A fresh closure inventory must distinguish all remotely read published source objects from unvalidated local caches.

## Exact scope and execution boundary

This is an additional anonymous integration check within AH39. The source public head (1159B/a946528d...) and the first anonymous consumer head (1530B/59cbf019...) are not changed. There is no new public wrapper of AH38. Required class assumptions match AH38, including its CompleteSpace D; no CompleteSpace or FiniteDimensional Y is added.

The same final high center and supplied full normal derivative remain original-window work. Right-kernel equality alone cannot supply that derivative. B08's independently moving chart tools, B07 radial geometry and original installed/sampling-law work remain with their owners.

At registration, no new production source, proof implementation, Lean process, build, axiom query, local dependency synchronization or local object validation existed for A2. Registration is now complete; proof drafting was authorized only after the full Issue text was read back. It remains explicitly uncompiled until the real gates run. Any later proof text while offline must be explicitly uncompiled and must not enter production imports or a completed-theorem count.

## Registered anonymous declaration

```lean
example :
    ∀ {D E V S Y M : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
    {r : ℕ} (_hr : 4 ≤ r)
    (j : D → S ≃ₗ[ℝ] SymmetricSquare V) (B : D → S →L[ℝ] Y) (p₀ : D)
    {O : Set D} (_hO : IsOpen O) (_hpO : p₀ ∈ O)
    (_hB : ContDiffOn ℝ ∞ B O) (_honto : Function.Surjective (B p₀))
    (_hsquare : finrank ℝ S = finrank ℝ Y + finrank ℝ V)
    (e : (ℝ × E) ≃L[ℝ] StrongDual ℝ V)
    (_hcorank : finrank ℝ (normedMixedStressPencil (j p₀) (B p₀) (e (1,0))).ker = r)
    (_hn : Function.Surjective
      ((rankQNormalBlock (mixedStressRieszPencil (j p₀) (B p₀) (e (1,0)))).comp
        (mixedStressRieszPencil (j p₀) (B p₀)))),
    let C := fun p : D => ((j p).trans (j p₀).symm).toContinuousLinearEquiv
    let J := fun p : D => (C p).toContinuousLinearMap
    ContDiffOn ℝ ∞ J O →
    let κ := fun p : D => fun θ : E =>
      finrank ℝ (normedMixedStressPencil (j p) (B p) (e (1,θ))).ker
    ∃ (d : ℕ) (U₀ : Set E), IsOpen U₀ ∧ (0 : E) ∈ U₀ ∧
      (0 : E) ∈ closure (U₀ ∩ {θ : E | κ p₀ θ = 2}) ∧
      let Z := RectPivotData (r - 2) 2 2 × (Fin d → ℝ)
      finrank ℝ Z + 5 = finrank ℝ V ∧
      ∀ θ ∈ U₀, κ p₀ θ = 2 →
        ∃ (H : OpenPartialHomeomorph Z {y : E // κ p₀ y = 2})
          (Ψ : E → Z) (z₀ : Z),
          z₀ ∈ H.source ∧ (H z₀).val = θ ∧ AnalyticAt ℝ Ψ θ ∧
          ∀ (g : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V
              (TangentSpace 𝓘(ℝ, V) : M → Type _))
            (x : D → M) (P : Set D), IsOpen P → p₀ ∈ P →
            ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, V) ∞ x P →
            let Fₜ := (TangentSpace 𝓘(ℝ, V) : M → Type _)
            let i := x p₀
            let P' := P ∩ x ⁻¹' (trivializationAt V Fₜ i).baseSet
            let A := fun p : D => ContinuousLinearMap.inCoordinates V Fₜ
              (StrongDual ℝ V) (fun y => StrongDual ℝ (Fₜ y))
              i (x p) i (x p) (g.inner (x p))
            let G := fun p : D => LinearMap.BilinMap.toQuadraticMap
              (CriticalEmbedding.Phase1.dualMetricInCoordinates (A p)).toLinearMap₁₂
            ∃ (U : Set D) (W : Set Z) (X : Set E) (ψ : D × Z → E) (δ : ℝ),
              IsOpen U ∧ p₀ ∈ U ∧ U ⊆ O ∩ P' ∧
              IsOpen W ∧ z₀ ∈ W ∧ W ⊆ H.source ∧ IsOpen X ∧ θ ∈ X ∧
              0 < δ ∧ IsCompact (Metric.closedBall z₀ δ) ∧
              Metric.closedBall z₀ δ ⊆ W ∧ ContDiffOn ℝ ∞ ψ (U ×ˢ W) ∧
              (∀ z ∈ W, ψ (p₀,z) = (H z).val) ∧
              (∀ p ∈ U, ∀ z ∈ W, ψ (p,z) ∈ X ∧ Ψ (ψ (p,z)) = z ∧
                ∀ y ∈ X, (κ p y = 2 ∧ Ψ y = z) ↔ ψ (p,z) = y) ∧
              let ξ := fun q : D × Z => e (1, ψ q)
              let ν := fun q : D × Z => (Real.sqrt (G q.1 (ξ q)))⁻¹ • ξ q
              ContDiffOn ℝ ∞ ν (U ×ˢ W) ∧
              (∀ q ∈ U ×ˢ W, G q.1 (ν q) = 1 ∧
                (normedMixedStressPencil (j q.1) (B q.1) (ν q)).ker =
                  (normedMixedStressPencil (j q.1) (B q.1) (ξ q)).ker ∧
                finrank ℝ (normedMixedStressPencil (j q.1) (B q.1) (ν q)).ker = 2) ∧
              ∀ T : Set D, IsCompact T → T ⊆ U → ∀ μ : Measure Z, IsAddHaarMeasure μ →
                ∃ (C₀ ε : ℝ) (N : ℕ), 0 < C₀ ∧ 0 < ε ∧ 0 < N ∧
                  ∀ p ∈ T, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
                    homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                    ∀ t : ℝ, 0 < t → t < ε →
                      μ {z ∈ Metric.closedBall z₀ δ | |Q (ν (p,z))| ≤ t} ≤
                        ENNReal.ofReal (C₀ * t ^ ((N : ℝ)⁻¹))
```

Header: 4208 UTF-8 bytes including its terminal LF; SHA-256 547c7b66ad0416b9b21d9d124ae846a2a30af25d362b6a0a6df07a85332173c7. The archived plan-v2 snapshot is 5597 bytes / e9de58d4cc52aa3e73ef42c4415b6f87a4b5d183fe166a38333ab9f0d805cb86.
