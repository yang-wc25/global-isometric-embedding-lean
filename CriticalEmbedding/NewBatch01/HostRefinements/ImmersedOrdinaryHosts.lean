import CriticalEmbedding.NewBatch01.ActualHosts.OrdinaryImmersion
import CriticalEmbedding.NewBatch01.ActualHosts.QuadraticSublevel
import CriticalEmbedding.NewBatch01.ActualHosts.UnitJetMenu
import CriticalEmbedding.NewBatch01.Continuation.CompactHostJetGuard
import CriticalEmbedding.NewBatch01.Continuation.OrdinaryHostDimension

/-!
# One ordinary host with its actual left inverse and quadratic estimates

The same explicit pivot and submersion chart supplies the derivative splitting,
the original nonzero quadratic germs, and the compact coordinate guard.
-/

noncomputable section

open Module Set Filter Topology MeasureTheory Measure
open CriticalEmbedding.Coefficients.Continuation
open scoped Matrix.Norms.Frobenius

namespace CriticalEmbedding.NewBatch01

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Produce an ordinary host and its analytic ambient left inverse together.
The derivative splitting and the original quadratic germs hold on that same host. -/
theorem exists_immersed_ordinary_hosts {r : ℕ} (hr : 4 ≤ r)
    (S : E → Matrix (Fin r) (Fin r) ℝ) (T : E →L[ℝ] Matrix (Fin r) (Fin r) ℝ)
    (h0 : S 0 = 0) (ha : AnalyticAt ℝ S 0)
    (hd : HasFDerivAt S T 0) (ht : Function.Surjective T) :
    ∃ U : Set E, IsOpen U ∧ 0 ∈ U ∧
      finrank ℝ (RectPivotData (r - 2) 2 2 × (Fin (finrank ℝ T.ker) → ℝ)) + 4 = finrank ℝ E ∧
      (0 : E) ∈ closure {y : E | (S y).rank = r - 2} ∧
      ∀ x ∈ U, (S x).rank = r - 2 →
        ∃ (e : OpenPartialHomeomorph
            (RectPivotData (r - 2) 2 2 × (Fin (finrank ℝ T.ker) → ℝ))
            {y : E // (S y).rank = r - 2})
          (Ψ : E → RectPivotData (r - 2) 2 2 × (Fin (finrank ℝ T.ker) → ℝ))
          (z : RectPivotData (r - 2) 2 2 × (Fin (finrank ℝ T.ker) → ℝ)),
          z ∈ e.source ∧ (e z).val = x ∧
          (∀ u ∈ e.source,
            AnalyticAt ℝ (fun w => (e w).val) u ∧ AnalyticAt ℝ Ψ (e u).val ∧
            (Ψ ∘ (fun w => (e w).val) =ᶠ[𝓝 u] id) ∧
            (fderiv ℝ Ψ (e u).val).comp (fderiv ℝ (fun w => (e w).val) u) =
              ContinuousLinearMap.id ℝ _ ∧
            Function.Injective (fderiv ℝ (fun w => (e w).val) u)) ∧
          ∀ (Q : QuadraticForm ℝ (ℝ × E)), Q ≠ 0 →
            ∀ u ∈ e.source, (e u).val ∈ U →
              ¬ (fun w => Q (1, (e w).val)) =ᶠ[𝓝 u] 0 := by
  let Z := RectPivotData (r - 2) 2 2 × (Fin (finrank ℝ T.ker) → ℝ)
  obtain ⟨Uq, hUq, hUq0, hgerm⟩ :=
    exists_ordinary_host_germ_neighborhood_of_analytic_submersion (Z := Z) hr S T h0 ha hd ht
  obtain ⟨A, H, _, hH, hH0, _, hHan, hHinv⟩ :=
    exists_analytic_submersion_openChart S T h0 ha hd ht
  let U := H.source ∩ Uq
  refine ⟨U, H.open_source.inter hUq, ⟨hH0, hUq0⟩,
    ordinary_host_dimension_add_four (by omega) T ht,
    zero_mem_closure_ordinary_of_analytic_submersion S T h0 ha hd ht, ?_⟩
  intro x hx hxrank
  have hfirst : ∀ y, (H y).1 = S y := fun y => congrArg Prod.fst (hH y)
  let p : Matrix (Fin r) (Fin r) ℝ → Prop := fun M => M.rank = r - 2
  let seed : {y : E // (S y).rank = r - 2} := ⟨x, hxrank⟩
  let R := submersionPredicateChart H S hfirst p seed
  have hdim : (r - 2) + 2 = r := Nat.sub_add_cancel (by omega)
  obtain ⟨row, col, hpivot⟩ := exists_ordinaryPivotChart hdim (R seed)
  let e := ordinaryImmersionChart H S hfirst row col seed
  let Ψ := ordinaryImmersionRead H row col
  have hxTarget : seed ∈ e.target := by
    change seed ∈ R.source ∩ R ⁻¹' (ordinaryPivotChart row col (Fin (finrank ℝ T.ker) → ℝ)).target
    exact ⟨hx.1, hpivot⟩
  let z := e.symm seed
  have hz : z ∈ e.source := e.map_target hxTarget
  have hez : (e z).val = x := congrArg Subtype.val (e.right_inv hxTarget)
  refine ⟨e, Ψ, z, hz, hez, ?_, ?_⟩
  · intro u hu
    exact (ordinaryImmersionChart_split_derivative H S hfirst row col seed hHan hHinv u hu).2
  · intro Q hQ u hu hzu
    exact hgerm e u hu hzu.2 Q hQ

/-- Preserve one generated chart, its ambient left inverse and a single compact
ball while deriving both finite jets and coordinate Haar sublevel estimates. -/
theorem exists_immersed_ordinary_host_estimates {r : ℕ} (hr : 4 ≤ r)
    (S : E → Matrix (Fin r) (Fin r) ℝ) (T : E →L[ℝ] Matrix (Fin r) (Fin r) ℝ)
    (h0 : S 0 = 0) (ha : AnalyticAt ℝ S 0)
    (hd : HasFDerivAt S T 0) (ht : Function.Surjective T) :
    ∃ U : Set E, IsOpen U ∧ 0 ∈ U ∧
      finrank ℝ (RectPivotData (r - 2) 2 2 × (Fin (finrank ℝ T.ker) → ℝ)) + 4 = finrank ℝ E ∧
      (0 : E) ∈ closure {y : E | (S y).rank = r - 2} ∧
      ∀ x ∈ U, (S x).rank = r - 2 →
        ∃ (e : OpenPartialHomeomorph
            (RectPivotData (r - 2) 2 2 × (Fin (finrank ℝ T.ker) → ℝ))
            {y : E // (S y).rank = r - 2})
          (Ψ : E → RectPivotData (r - 2) 2 2 × (Fin (finrank ℝ T.ker) → ℝ))
          (z : RectPivotData (r - 2) 2 2 × (Fin (finrank ℝ T.ker) → ℝ))
          (δ : ℝ) (s : Finset (ℕ × (RectPivotData (r - 2) 2 2 × (Fin (finrank ℝ T.ker) → ℝ))))
          (N : ℕ) (c : ℝ),
          0 < δ ∧ z ∈ e.source ∧ (e z).val = x ∧
          IsCompact (Metric.closedBall z δ) ∧ Metric.closedBall z δ ⊆ e.source ∧
          (∀ w ∈ Metric.closedBall z δ, (e w).val ∈ U) ∧
          (∀ u ∈ e.source,
            AnalyticAt ℝ (fun w => (e w).val) u ∧ AnalyticAt ℝ Ψ (e u).val ∧
            (Ψ ∘ (fun w => (e w).val) =ᶠ[𝓝 u] id) ∧
            (fderiv ℝ Ψ (e u).val).comp (fderiv ℝ (fun w => (e w).val) u) =
              ContinuousLinearMap.id ℝ _ ∧
            Function.Injective (fderiv ℝ (fun w => (e w).val) u)) ∧ 0 < c ∧
          (∀ (Q : QuadraticForm ℝ (ℝ × E)), homogeneousCoefficientNorm Q = 1 →
            ∀ w ∈ Metric.closedBall z δ, ∃ j ∈ s, j.1 ≤ N ∧
              c < |iteratedFDeriv ℝ j.1 (fun u => Q (1, (e u).val)) w (fun _ => j.2)|) ∧
          ∀ μ : Measure (RectPivotData (r - 2) 2 2 × (Fin (finrank ℝ T.ker) → ℝ)),
            IsAddHaarMeasure μ →
            ∃ (C ε : ℝ) (A : ℕ), 0 < C ∧ 0 < ε ∧ 0 < A ∧
              ∀ (Q : QuadraticForm ℝ (ℝ × E)), homogeneousCoefficientNorm Q = 1 →
                ∀ t : ℝ, 0 < t → t < ε →
                  μ {w ∈ Metric.closedBall z δ | |Q (1, (e w).val)| ≤ t} ≤
                    ENNReal.ofReal (C * t ^ ((A : ℝ)⁻¹)) := by
  obtain ⟨U, hU, hU0, hdim, hacc, hosts⟩ := exists_immersed_ordinary_hosts hr S T h0 ha hd ht
  refine ⟨U, hU, hU0, hdim, hacc, ?_⟩
  intro x hx hxrank
  obtain ⟨e, Ψ, z, hz, hez, hregular, hgerm⟩ := hosts x hx hxrank
  have han : AnalyticOnNhd ℝ (fun w => (e w).val) e.source := fun u hu => (hregular u hu).1
  have hzu : (e z).val ∈ U := by rw [hez]; exact hx
  obtain ⟨δ, s, N, c, hδ, hK, hsub, hguard, hc, hfloor⟩ :=
    exists_compact_affine_host_jet_guard e U hU z hz hzu han hgerm
  refine ⟨e, Ψ, z, δ, s, N, c, hδ, hz, hez, hK, hsub, hguard, hregular, hc, hfloor, ?_⟩
  intro μ hμ
  let : IsAddHaarMeasure μ := hμ
  let : Nontrivial (RectPivotData (r - 2) 2 2 × (Fin (finrank ℝ T.ker) → ℝ)) :=
    ordinary_pivot_model_nontrivial hr
  exact all_unit_affine_host_sublevel_bound μ (fun w => (e w).val) hK
    (fun w hw => han w (hsub hw))
    (fun Q hQ w hw => hgerm Q hQ w (hsub hw) (hguard w hw))

end CriticalEmbedding.NewBatch01
