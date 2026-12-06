import CriticalEmbedding.NewBatch01.StressChartTransport.Fixed
import CriticalEmbedding.NewBatch01.NativeOrdinaryFamily.Reference

noncomputable section

open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.Coefficients.Continuation Bundle Manifold
open Set Filter Topology Module MeasureTheory Measure
open scoped ContDiff ENNReal

namespace CriticalEmbedding.NewBatch01

set_option maxHeartbeats 800000 in
set_option maxSynthPendingDepth 4 in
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
  := by
  intro D E V S Y M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    r hr j B p₀ O hO hpO hB honto hsquare e hcorank hn C J hJ
  let R := fun p : D => (C p).symm.toContinuousLinearMap
  let Bfix := fun p : D => (B p).comp (R p)
  obtain ⟨hbase, hfixedSmooth, _, hker, _⟩ :=
    fixed_row_data_of_moving_stress_chart j B p₀ hO hpO hB hJ
  have hcenter : Bfix p₀ = B p₀ := hbase
  have hfixedOnto : Function.Surjective (Bfix p₀) := by
    rw [hcenter]
    exact honto
  have hfixedCorank : finrank ℝ (mixedStressPencil (j p₀) (Bfix p₀) (e (1,0))).ker = r := by
    rw [hcenter]
    exact hcorank
  let NormalOnto (T : S →L[ℝ] Y) : Prop :=
    Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil (j p₀) T (e (1,0)))).comp
      (mixedStressRieszPencil (j p₀) T))
  have hfixedNormal : NormalOnto (Bfix p₀) := (congrArg NormalOnto hcenter).mpr hn
  let Kf (p : D) (ξ : StrongDual ℝ V) : Submodule ℝ (StrongDual ℝ V) :=
    (mixedStressPencil (j p₀) (Bfix p) ξ).ker
  let Km (p : D) (ξ : StrongDual ℝ V) : Submodule ℝ (StrongDual ℝ V) :=
    (normedMixedStressPencil (j p) (B p) ξ).ker
  have hK : Kf = Km := by
    funext p ξ
    change (normedMixedStressPencil (j p₀) (Bfix p) ξ).ker =
      (normedMixedStressPencil (j p) (B p) ξ).ker
    exact hker p ξ
  -- The kernel family indexes both the codomain of H and the normalized physical readings.
  let NativeOut (K : D → StrongDual ℝ V → Submodule ℝ (StrongDual ℝ V)) : Prop :=
    let κ := fun p : D => fun θ : E =>
      finrank ℝ (K p (e (1,θ)))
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
                K q.1 (ν q) = K q.1 (ξ q) ∧
                finrank ℝ (K q.1 (ν q)) = 2) ∧
              ∀ T : Set D, IsCompact T → T ⊆ U → ∀ μ : Measure Z, IsAddHaarMeasure μ →
                ∃ (C₀ ε : ℝ) (N : ℕ), 0 < C₀ ∧ 0 < ε ∧ 0 < N ∧
                  ∀ p ∈ T, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
                    homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                    ∀ t : ℝ, 0 < t → t < ε →
                      μ {z ∈ Metric.closedBall z₀ δ | |Q (ν (p,z))| ≤ t} ≤
                        ENNReal.ofReal (C₀ * t ^ ((N : ℝ)⁻¹))
  have hfamily : NativeOut Kf :=
    exists_native_ordinary_family_at_elected_mixedStress_angle (M := M) hr (j p₀) Bfix p₀
      hO hpO hfixedSmooth hfixedOnto hsquare e hfixedCorank hfixedNormal
  have hfinal : NativeOut Km := Eq.mp (congrArg NativeOut hK) hfamily
  change NativeOut Km
  exact hfinal

end CriticalEmbedding.NewBatch01
