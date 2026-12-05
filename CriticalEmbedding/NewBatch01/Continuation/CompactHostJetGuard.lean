import CriticalEmbedding.NewBatch01.HostJetFloor

/-! Produce a positive compact coordinate guard inside the actual host patch. -/

noncomputable section

open Set Filter Topology

namespace CriticalEmbedding.NewBatch01

variable {E Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- A genuine analytic host with nonzero original-quadratic germs supplies a
positive closed coordinate ball and a common finite jet floor on that ball. -/
theorem exists_compact_affine_host_jet_guard {p : E → Prop}
    (e : OpenPartialHomeomorph Z {x : E // p x}) (U : Set E) (hU : IsOpen U)
    (z : Z) (hz : z ∈ e.source) (hzu : (e z).val ∈ U)
    (hean : AnalyticOnNhd ℝ (fun y => (e y).val) e.source)
    (hgerm : ∀ (Q : QuadraticForm ℝ (ℝ × E)), Q ≠ 0 →
      ∀ y ∈ e.source, (e y).val ∈ U →
        ¬ (fun w => Q (1, (e w).val)) =ᶠ[𝓝 y] 0) :
    ∃ (δ : ℝ) (s : Finset (ℕ × Z)) (N : ℕ) (c : ℝ),
      0 < δ ∧ IsCompact (Metric.closedBall z δ) ∧
      Metric.closedBall z δ ⊆ e.source ∧
      (∀ y ∈ Metric.closedBall z δ, (e y).val ∈ U) ∧ 0 < c ∧
      ∀ (Q : QuadraticForm ℝ (ℝ × E)), homogeneousCoefficientNorm Q = 1 →
        ∀ y ∈ Metric.closedBall z δ, ∃ j ∈ s, j.1 ≤ N ∧
          c < |iteratedFDeriv ℝ j.1 (fun w => Q (1, (e w).val)) y (fun _ => j.2)| := by
  let σ := fun y => (e y).val
  have hGU : e.source ∩ σ ⁻¹' U ∈ 𝓝 z :=
    inter_mem (e.open_source.mem_nhds hz)
      ((hean z hz).continuousAt (hU.mem_nhds hzu))
  obtain ⟨δ,hδ,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hGU
  have hK : IsCompact (Metric.closedBall z δ) := isCompact_closedBall z δ
  obtain ⟨s,N,c,hc,hfloor⟩ := all_unit_affine_host_jet_floor σ hK
    (fun y hy => hean y (hball hy).1)
    (fun Q hQ y hy => hgerm Q hQ y (hball hy).1 (hball hy).2)
  exact ⟨δ,s,N,c,hδ,hK,fun _ hy => (hball hy).1,fun _ hy => (hball hy).2,hc,hfloor⟩

end CriticalEmbedding.NewBatch01
