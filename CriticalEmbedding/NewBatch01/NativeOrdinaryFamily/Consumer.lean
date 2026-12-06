import CriticalEmbedding.NewBatch01.NativeOrdinaryFamily.Reference
import CriticalEmbedding.NewBatch01.NativeRadialImmersion.Reference

noncomputable section

open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.Coefficients.Continuation Manifold
open Bundle (ContMDiffRiemannianMetric)
open Set Filter Topology Module
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

set_option maxSynthPendingDepth 4 in
example : ∀
    {D E V S Y M : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
    {r : ℕ} (_hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (B : D → S →L[ℝ] Y) (p₀ : D)
    {O : Set D} (_hO : IsOpen O) (_hpO : p₀ ∈ O)
    (_hB : ContDiffOn ℝ ∞ B O) (_honto : Function.Surjective (B p₀))
    (_hsquare : finrank ℝ S = finrank ℝ Y + finrank ℝ V)
    (e : (ℝ × E) ≃L[ℝ] StrongDual ℝ V)
    (_hcorank : finrank ℝ (mixedStressPencil j (B p₀) (e (1,0))).ker = r)
    (_hn : Function.Surjective
      ((rankQNormalBlock (mixedStressRieszPencil j (B p₀) (e (1,0)))).comp
        (mixedStressRieszPencil j (B p₀)))),
    let κ := fun p : D => fun θ : E =>
      finrank ℝ (mixedStressPencil j (B p) (e (1,θ))).ker
    ∃ (d : ℕ) (U₀ : Set E), IsOpen U₀ ∧ (0 : E) ∈ U₀ ∧
      (0 : E) ∈ closure (U₀ ∩ {θ : E | κ p₀ θ = 2}) ∧
      let Z := RectPivotData (r - 2) 2 2 × (Fin d → ℝ)
      finrank ℝ Z + 5 = finrank ℝ V ∧
      ∀ θ ∈ U₀, κ p₀ θ = 2 →
        ∃ (H : OpenPartialHomeomorph Z {y : E // κ p₀ y = 2})
          (Ψ : E → Z) (z₀ : Z),
          z₀ ∈ H.source ∧ (H z₀).val = θ ∧
          ∀ (g : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V
              (TangentSpace 𝓘(ℝ, V) : M → Type _))
            (x : D → M) (P : Set D), IsOpen P → p₀ ∈ P →
            ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, V) ∞ x P →
            let Fₜ := (TangentSpace 𝓘(ℝ, V) : M → Type _)
            let i := x p₀
            let A := fun p : D => ContinuousLinearMap.inCoordinates V Fₜ
              (StrongDual ℝ V) (fun y => StrongDual ℝ (Fₜ y))
              i (x p) i (x p) (g.inner (x p))
            let G := fun p : D => LinearMap.BilinMap.toQuadraticMap
              (CriticalEmbedding.Phase1.dualMetricInCoordinates (A p)).toLinearMap₁₂
            ∃ (U : Set D) (W : Set Z) (X : Set E) (ψ : D × Z → E) (δ : ℝ),
              0 < δ ∧ Metric.closedBall z₀ δ ⊆ W ∧
              (∀ z ∈ W, ψ (p₀, z) = (H z).val) ∧
              (∀ p ∈ U, ∀ z ∈ W, ∀ y ∈ X,
                (κ p y = 2 ∧ Ψ y = z) ↔ ψ (p, z) = y) ∧
              let ξ := fun q : D × Z => e (1, ψ q)
              let ν := fun q : D × Z => (Real.sqrt (G q.1 (ξ q)))⁻¹ • ξ q
              let χ := fun q : D × (ℝ × Z) => q.2.1 • ν (q.1, q.2.2)
              let π := fun ζ : StrongDual ℝ V => ((e.symm ζ).1)⁻¹ • (e.symm ζ).2
              let Λ := fun q : D × StrongDual ℝ V =>
                (Real.sqrt (G q.1 q.2), Ψ (π q.2))
              ∃ (U₁ : Set D) (W₁ : Set Z) (δ₁ : ℝ),
                IsOpen U₁ ∧ p₀ ∈ U₁ ∧ U₁ ⊆ U ∧
                IsOpen W₁ ∧ z₀ ∈ W₁ ∧ W₁ ⊆ W ∧
                0 < δ₁ ∧ δ₁ < δ ∧ IsCompact (Metric.closedBall z₀ δ₁) ∧
                Metric.closedBall z₀ δ₁ ⊂ Metric.closedBall z₀ δ ∧
                Metric.closedBall z₀ δ₁ ⊂ W₁ ∧
                ∀ (p : D) (w : ℝ × Z), p ∈ U₁ → 0 < w.1 → w.2 ∈ W₁ →
                  ContDiffAt ℝ ∞ χ (p, w) ∧ ContDiffAt ℝ ∞ Λ (p, χ (p, w)) ∧
                  ((fun q : D × (ℝ × Z) => Λ (q.1, χ q)) =ᶠ[𝓝 (p, w)] Prod.snd) ∧
                  Λ (p, χ (p, w)) = w := by
  intro D E V S Y M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r hr j B p₀ O hO hpO hB honto hsquare e hcorank hn κ
  obtain ⟨d, U₀, hU₀, h0, hacc, hdim, hosts⟩ :=
    exists_native_ordinary_family_at_elected_mixedStress_angle (M := M)
      hr j B p₀ hO hpO hB honto hsquare e hcorank hn
  refine ⟨d, U₀, hU₀, h0, hacc, ?_⟩
  intro Z
  refine ⟨hdim, ?_⟩
  intro θ hθ hkθ
  obtain ⟨H, Ψ, z₀, hzH, hcenter, hΨ, family⟩ := hosts θ hθ hkθ
  refine ⟨H, Ψ, z₀, hzH, hcenter, ?_⟩
  intro g x P hP hpP hx Fₜ i A G
  obtain ⟨U, W, X, ψ, δ, hU, hpU, hUP, hW, hzW, _, hX, hθX,
      hδ, _, hKW, hψ, href, hpoints, _⟩ := family g x P hP hpP hx
  refine ⟨U, W, X, ψ, δ, hδ, hKW, href, ?_, ?_⟩
  · exact fun p hp z hz => (hpoints p hp z hz).2.2
  · intro ξ ν χ π Λ
    let σ₀ : Z → E := fun z => (H z).val
    let : Nontrivial Z := ordinary_pivot_model_nontrivial hr
    have hmark : σ₀ z₀ = θ := hcenter
    have hbase : σ₀ z₀ ∈ X := hmark.symm ▸ hθX
    have hread : AnalyticAt ℝ Ψ (σ₀ z₀) := hmark.symm ▸ hΨ
    have hsub : U ⊆ U ∩ (P ∩ x ⁻¹' (trivializationAt V Fₜ i).baseSet) :=
      fun p hp => ⟨hp, (hUP hp).2⟩
    obtain ⟨U₁, W₁, _, ρ, hU₁, hp₁, hUs, hW₁, hz₁, hWs, _, _, _, _, _,
        _, _, hδ₁, hδ₁δ, hK₁, hKK, hKW₁, hrad, _⟩ :=
      exists_native_radial_readout_on_reference_guard j (B p₀) e g x hx
        σ₀ Ψ p₀ z₀ ψ hU hpU hsub hW hzW hX hbase hψ
        (fun p hp z hz => (hpoints p hp z hz).2.1)
        (href z₀ hzW) hread δ hδ
    exact ⟨U₁, W₁, min δ ρ, hU₁, hp₁, hUs, hW₁, hz₁, hWs,
      hδ₁, hδ₁δ, hK₁, hKK, hKW₁, hrad⟩

end CriticalEmbedding.NewBatch01
