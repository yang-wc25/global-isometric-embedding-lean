import CriticalEmbedding.NewBatch01.ReferenceImmersion.Chart
import CriticalEmbedding.NewBatch01.RadialFamilyImmersion.Gram
import CriticalEmbedding.NewBatch01.NativeGram.Tangent
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

noncomputable section

open GlobalEmbedding.Paper CriticalEmbedding.Phase1 Manifold
open Bundle (ContMDiffRiemannianMetric)
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

variable {D E Z V S Y M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [Nontrivial Z] [MeasurableSpace Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

theorem exists_native_radial_readout_on_reference_guard
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] Y)
    (e : (ℝ × E) ≃L[ℝ] StrongDual ℝ V)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V
      (TangentSpace 𝓘(ℝ, V) : M → Type _))
    (x : D → M) {P : Set D} (hx : ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, V) ∞ x P)
    (σ₀ : Z → E) (Ψ : E → Z) (p₀ : D) (z₀ : Z)
    (ψ : D × Z → E) {U V₀ : Set D} {W : Set Z} {X : Set E}
    (hV₀ : IsOpen V₀) (hp₀ : p₀ ∈ V₀)
    (hVsub : V₀ ⊆ U ∩ (P ∩ x ⁻¹' (trivializationAt V
      (TangentSpace 𝓘(ℝ, V) : M → Type _) (x p₀)).baseSet))
    (hW : IsOpen W) (hz₀ : z₀ ∈ W)
    (hX : IsOpen X) (hbase : σ₀ z₀ ∈ X)
    (hψ : ContDiffOn ℝ ∞ ψ (U ×ˢ W))
    (hleft : ∀ p ∈ U, ∀ z ∈ W, Ψ (ψ (p, z)) = z)
    (href : ψ (p₀, z₀) = σ₀ z₀) (hΨ : AnalyticAt ℝ Ψ (σ₀ z₀))
    (δ : ℝ) (hδ : 0 < δ) :
    let Fₜ := (TangentSpace 𝓘(ℝ, V) : M → Type _)
    let i := x p₀
    let A := fun p : D => ContinuousLinearMap.inCoordinates V Fₜ
      (StrongDual ℝ V) (fun y => StrongDual ℝ (Fₜ y))
      i (x p) i (x p) (g.inner (x p))
    let G := fun p : D => LinearMap.BilinMap.toQuadraticMap
      (CriticalEmbedding.Phase1.dualMetricInCoordinates (A p)).toLinearMap₁₂
    let ξ := fun q : D × Z => e (1, ψ q)
    let ν := fun q : D × Z => (Real.sqrt (G q.1 (ξ q)))⁻¹ • ξ q
    let χ := fun q : D × (ℝ × Z) => q.2.1 • ν (q.1, q.2.2)
    let π := fun ζ : StrongDual ℝ V => ((e.symm ζ).1)⁻¹ • (e.symm ζ).2
    let Λ := fun q : D × StrongDual ℝ V => (Real.sqrt (G q.1 q.2), Ψ (π q.2))
    let K := Metric.closedBall z₀ δ
    ∃ (U₁ : Set D) (W₁ : Set Z) (X₁ : Set E) (ρ : ℝ),
      IsOpen U₁ ∧ p₀ ∈ U₁ ∧ U₁ ⊆ V₀ ∧
      IsOpen W₁ ∧ z₀ ∈ W₁ ∧ W₁ ⊆ W ∧
      IsOpen X₁ ∧ ψ (p₀, z₀) ∈ X₁ ∧ X₁ ⊆ X ∧
      AnalyticOnNhd ℝ Ψ X₁ ∧ MapsTo ψ (U₁ ×ˢ W₁) X₁ ∧
      0 < ρ ∧ ρ < δ ∧
      let δ₁ := min δ ρ
      let K₁ := Metric.closedBall z₀ δ₁
      0 < δ₁ ∧ δ₁ < δ ∧ IsCompact K₁ ∧ K₁ ⊂ K ∧ K₁ ⊂ W₁ ∧
      (∀ (p : D) (w : ℝ × Z), p ∈ U₁ → 0 < w.1 → w.2 ∈ W₁ →
        ContDiffAt ℝ ∞ χ (p, w) ∧ ContDiffAt ℝ ∞ Λ (p, χ (p, w)) ∧
          ((fun q : D × (ℝ × Z) => Λ (q.1, χ q)) =ᶠ[𝓝 (p, w)] Prod.snd) ∧
          Λ (p, χ (p, w)) = w) ∧
      ∀ (μ : Measure Z) (p : D) (Q : QuadraticForm ℝ (StrongDual ℝ V)) (t : ℝ),
        μ {z ∈ K₁ | |Q (ν (p, z))| ≤ t} ≤ μ {z ∈ K | |Q (ν (p, z))| ≤ t} := by
  intro Fₜ i A G ξ ν χ π Λ K
  let P' := P ∩ x ⁻¹' (trivializationAt V Fₜ i).baseSet
  have hV' : V₀ ⊆ U ∩ P' := hVsub
  have hψ₀ : ContDiffOn ℝ ∞ ψ (V₀ ×ˢ W) :=
    hψ.mono (Set.prod_mono (hV'.trans inter_subset_left) Subset.rfl)
  obtain ⟨U₁, W₁, X₁, hU₁, hp₁, hUsub, hW₁, hz₁, hWsub, hX₁, hbase₁, hXsub,
      han, hmap, hψ₁, _⟩ :=
    exists_smooth_family_readout_restriction ψ Ψ p₀ z₀ hV₀ hp₀ hW hz₀ hX
      (by simpa only [href] using hbase) hψ₀ (fun p hp z hz => hleft p (hV' hp).1 z hz) (by simpa only [href] using hΨ)
  obtain ⟨s, hs, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hW₁.mem_nhds hz₁)
  let ρ := min δ s / 2
  have hmin : 0 < min δ s := lt_min hδ hs
  have hρ : 0 < ρ := half_pos hmin
  have hρδ : ρ < δ := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hdouble : 2 * ρ = min δ s := by dsimp [ρ]; ring
  let δ₁ := min δ ρ
  have heq : δ₁ = ρ := min_eq_right hρδ.le
  have hδ₁ : 0 < δ₁ := by rwa [heq]
  have hδ₁δ : δ₁ < δ := heq.trans_lt hρδ
  let K₁ := Metric.closedBall z₀ δ₁
  have hh : K₁ ⊆ Metric.closedBall z₀ (2 * ρ) :=
    Metric.closedBall_subset_closedBall (by rw [heq]; linarith)
  have hk : Metric.closedBall z₀ (2 * ρ) ⊆ K :=
    Metric.closedBall_subset_closedBall (hdouble.le.trans (min_le_left _ _))
  have hw : Metric.closedBall z₀ (2 * ρ) ⊆ W₁ :=
    (Metric.closedBall_subset_closedBall (hdouble.le.trans (min_le_right _ _))).trans hball
  obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (E := Z) (x := z₀) (r := 2 * ρ)).2
    (by positivity)
  have hud : dist u z₀ = 2 * ρ := hu
  have hub : u ∈ Metric.closedBall z₀ (2 * ρ) := hud.le
  have hnu : u ∉ K₁ := by
    intro h
    have hd : dist u z₀ ≤ δ₁ := h
    rw [hud, heq] at hd
    linarith
  have hKs : K₁ ⊂ K := Set.ssubset_iff_exists.mpr ⟨hh.trans hk, u, hk hub, hnu⟩
  have hWs : K₁ ⊂ W₁ := Set.ssubset_iff_exists.mpr ⟨hh.trans hw, u, hw hub, hnu⟩
  have hchart : MapsTo x P' (trivializationAt V Fₜ i).baseSet := fun _ h => h.2
  obtain ⟨hpos, hcoef⟩ := tangentChart_cometric_posDef_and_contDiffOn_coefficients
    g i x (hx.mono (show P' ⊆ P from inter_subset_left)) hchart
      (e.symm.trans (homogeneousCoordinateEquiv E)).symm.toLinearMap
  have hcoeff₁ : ContDiffOn ℝ ∞ (fun q : D × Z => quadraticCoefficientFunctional
      ((G q.1).comp (e.symm.trans (homogeneousCoordinateEquiv E)).symm.toLinearMap)) (U₁ ×ˢ W₁) :=
    hcoef.comp contDiffOn_fst (fun _ h => (hV' (hUsub h.1)).2)
  have hread : ContDiffOn ℝ ∞ Ψ X₁ := fun y hy => (han y hy).contDiffAt.contDiffWithinAt
  have hrad := mixedStress_gram_family_radial_immersion_at j C e G ψ Ψ (hU₁.prod hW₁)
    hψ₁ hcoeff₁ (fun q h => (hpos q.1 (hV' (hUsub h.1)).2).1) hX₁ hmap hread
    (fun q h => hleft q.1 (hV' (hUsub h.1)).1 q.2 (hWsub h.2))
  refine ⟨U₁, W₁, X₁, ρ, hU₁, hp₁, hUsub, hW₁, hz₁, hWsub, hX₁, hbase₁, hXsub,
    han, hmap, hρ, hρδ, hδ₁, hδ₁δ,
    isCompact_closedBall z₀ δ₁, hKs, hWs, ?_, ?_⟩
  · intro p w hp hr hz
    exact hrad p w hr ⟨hp, hz⟩
  · intro μ p Q t
    exact measure_mono (fun _ h => ⟨hh.trans hk h.1, h.2⟩)

end CriticalEmbedding.NewBatch01
