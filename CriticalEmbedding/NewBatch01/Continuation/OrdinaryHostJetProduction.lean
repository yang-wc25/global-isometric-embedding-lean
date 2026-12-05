import CriticalEmbedding.NewBatch01.Continuation.OrdinaryHostProduction
import CriticalEmbedding.NewBatch01.Continuation.OrdinaryHostDimension
import CriticalEmbedding.NewBatch01.Continuation.CompactHostJetGuard

/-!
# A produced ordinary host and its actual compact jet guard

The chart and the positive closed coordinate ball are outputs. The finite jet
menu applies to every normalized original homogeneous quadratic on that same
ball. No uniformity in a varying material parameter is asserted here.
-/

noncomputable section

open Set Filter Topology Module CriticalEmbedding.Coefficients.Continuation
open scoped Matrix.Norms.Frobenius

namespace CriticalEmbedding.NewBatch01

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A transverse analytic Schur block produces the actual ordinary host, a
positive compact coordinate guard through each ordinary point, and one finite
directional derivative floor for all unit original quadratics on this guard. -/
theorem exists_produced_ordinary_host_jet_floor {r : ℕ} (hr : 4 ≤ r)
    (S : E → Matrix (Fin r) (Fin r) ℝ) (T : E →L[ℝ] Matrix (Fin r) (Fin r) ℝ)
    (h0 : S 0 = 0) (ha : AnalyticAt ℝ S 0)
    (hd : HasFDerivAt S T 0) (ht : Function.Surjective T) :
    let P := RectPivotData (r - 2) 2 2 × (Fin (finrank ℝ T.ker) → ℝ)
    ∃ U : Set E, IsOpen U ∧ 0 ∈ U ∧
      ∀ (x : E), x ∈ U → (S x).rank = r - 2 →
        ∃ (e : OpenPartialHomeomorph P {y : E // (S y).rank = r - 2})
          (z : P) (δ : ℝ) (s : Finset (ℕ × P)) (N : ℕ) (c : ℝ),
          0 < δ ∧ z ∈ e.source ∧ (e z).val = x ∧
          IsCompact (Metric.closedBall z δ) ∧
          Metric.closedBall z δ ⊆ e.source ∧
          (∀ y ∈ Metric.closedBall z δ, (e y).val ∈ U) ∧
          AnalyticOnNhd ℝ (fun y => (e y).val) e.source ∧
          finrank ℝ P + 4 = finrank ℝ E ∧ 0 < c ∧
          ∀ (Q : QuadraticForm ℝ (ℝ × E)), homogeneousCoefficientNorm Q = 1 →
            ∀ y ∈ Metric.closedBall z δ, ∃ j ∈ s, j.1 ≤ N ∧
              c < |iteratedFDeriv ℝ j.1 (fun w => Q (1, (e w).val)) y (fun _ => j.2)| := by
  dsimp only
  obtain ⟨U,hU,hU0,hhosts⟩ := exists_analytic_ordinary_hosts hr S T h0 ha hd ht
  refine ⟨U,hU,hU0,?_⟩
  intro x hx hxrank
  obtain ⟨e,⟨hx',hxt⟩,hean,hgerm⟩ := hhosts x hx hxrank
  let a : {y : E // (S y).rank = r - 2} := ⟨x,hx'⟩
  let z := e.symm a
  have hz : z ∈ e.source := e.map_target hxt
  have hez : (e z).val = x := congrArg Subtype.val (e.right_inv hxt)
  have hzu : (e z).val ∈ U := by rw [hez]; exact hx
  obtain ⟨δ,s,N,c,hδ,hK,hsource,hguard,hc,hfloor⟩ :=
    exists_compact_affine_host_jet_guard e U hU z hz hzu hean hgerm
  exact ⟨e,z,δ,s,N,c,hδ,hz,hez,hK,hsource,hguard,hean,
    ordinary_host_dimension_add_four (by omega) T ht,hc,hfloor⟩

end CriticalEmbedding.NewBatch01
