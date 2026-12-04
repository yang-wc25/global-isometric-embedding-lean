import CriticalEmbedding.Coefficients.Checks.PrincipalPivot
import CriticalEmbedding.Coefficients.Continuation.FiniteAvailability
import Mathlib.Topology.Instances.Matrix

/-! Fixed absolute rank thresholds on compact marked families of symmetric
forms, at manuscript lines 1322–1335 and 1465–1471. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set Metric

/-- If all baseline symmetric matrices have rank at least the fixed integer
`k`, one parameter radius and one positive determinant margin work on the
whole compact set. The pivot order and its indices may change with the mark
and the parameter. Symmetry away from the baseline is unnecessary. -/
theorem compactPrincipalMinorMargin {𝕜 P W : Type*} [NontriviallyNormedField 𝕜]
    [PseudoMetricSpace P] [TopologicalSpace W] {n : ℕ}
    (F : P × W → Matrix (Fin n) (Fin n) 𝕜) (hF : Continuous F)
    (K : Set W) (hK : IsCompact K) (p₀ : P) (k : ℕ)
    (h₀ : ∀ w ∈ K, (F (p₀, w)).IsSymm ∧ k ≤ (F (p₀, w)).rank) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ closedBall p₀ δ, ∀ w ∈ K,
      (∃ r : ℕ, k ≤ r ∧ ∃ e : Fin r ↪ Fin n, δ < ‖((F (p, w)).submatrix e e).det‖) ∧
        k ≤ (F (p, w)).rank := by
  classical
  let U : Set ((P × ℝ) × W) := {z | ∃ r : ℕ, k ≤ r ∧ ∃ e : Fin r ↪ Fin n,
    z.1.2 < ‖((F (z.1.1, z.2)).submatrix e e).det‖}
  have hf : Continuous (fun z : (P × ℝ) × W => F (z.1.1, z.2)) :=
    hF.comp (continuous_fst.fst.prodMk continuous_snd)
  have hU : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro z ⟨r, hr, e, he⟩
    have hopen : IsOpen {y : (P × ℝ) × W |
        y.1.2 < ‖((F (y.1.1, y.2)).submatrix e e).det‖} :=
      isOpen_lt continuous_fst.snd ((hf.matrix_submatrix e e).matrix_det.norm)
    exact Filter.mem_of_superset (hopen.mem_nhds he) fun y hy => ⟨r, hr, e, hy⟩
  have hbase (w : W) (hw : w ∈ K) : ((p₀, (0 : ℝ)), w) ∈ U := by
    obtain ⟨e, he⟩ := Phase1Check.existsPrincipalPivot (F (p₀, w)) (h₀ w hw).1
    exact ⟨(F (p₀, w)).rank, (h₀ w hw).2, e, norm_pos_iff.mpr he⟩
  obtain ⟨δ, hδ, hball⟩ := compactChartParameterNeighborhood K hK (fun _ : Unit => U)
    (fun _ => hU) (p₀, (0 : ℝ)) (fun _ => hbase)
  refine ⟨δ, hδ, ?_⟩
  intro p hp w hw
  have hprod : (p, δ) ∈ closedBall (p₀, (0 : ℝ)) δ := by
    rw [Metric.mem_closedBall, Prod.dist_eq]
    exact max_le hp (by simp [Real.dist_eq, abs_of_pos hδ])
  obtain ⟨r, hr, e, he⟩ := hball () (show ((p, δ), w) ∈ closedBall (p₀, (0 : ℝ)) δ ×ˢ K from ⟨hprod, hw⟩)
  refine ⟨⟨r, hr, e, he⟩, hr.trans ?_⟩
  have hdet : ((F (p, w)).submatrix e e).det ≠ 0 := norm_pos_iff.mp (hδ.trans he)
  have hrank : ((F (p, w)).submatrix e e).rank = r := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  exact hrank.symm.le.trans ((F (p, w)).rank_submatrix_le e e)

#print axioms compactPrincipalMinorMargin

end CriticalEmbedding.Coefficients.Continuation
