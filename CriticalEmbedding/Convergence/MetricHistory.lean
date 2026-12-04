import CriticalEmbedding.Convergence.GradientTable
import CriticalEmbedding.Convergence.ErrorTransferJets
import CriticalEmbedding.Convergence.Smoothing.TensorSectionCoordinates

/-! The true unnormalized history defect at an attained position, TeX 3608–3614. -/

noncomputable section
open Manifold Bundle Set GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology
namespace CriticalEmbedding.Convergence
open Correction.Phase1 Smoothing Installation

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) metricHistoryChartSeminorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- An observed coefficient of the divided defect of precisely the given
metric and actual ambient map. Both slots use the same inverse chart. -/
def historyCoefficient
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _))
    (μ : ℝ) (F : M → E (criticalDim n)) (e : OpenPartialHomeomorph M (E n)) (v w : E n) :
    E n → ℝ := chartBilinCoefficient e (fun p => (μ^2)⁻¹ • originalResidual g F p) v w

/-- The coefficient at the true installed position equals the original
reference defect minus the reference pairing and the self-pairing of W. -/
theorem historyCoefficient_eq
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _))
    {μ : ℝ} (hμ : μ ≠ 0) (F W : M → E (criticalDim n))
    (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F)
    (hW : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ W)
    (e : OpenPartialHomeomorph M (E n)) (v w : E n) :
    historyCoefficient g μ (F + μ • W) e v w = historyCoefficient g μ F e v w -
      μ⁻¹ • chartBilinCoefficient e (metricCrossTerm (I := 𝓘(ℝ,E n)) F W) v w -
      (1/2 : ℝ) • chartBilinCoefficient e (metricCrossTerm (I := 𝓘(ℝ,E n)) W W) v w := by
  funext z
  let p := e.symm z
  have h := normalized_actual_metric_transfer F F (F-F) W hF hF (hF.sub hF) hW
    μ hμ (by simp) p (g.inner p).toLinearMap₁₂
  rw [metricCrossTerm_sub_left F F W hF hF p] at h
  let V := inverseChartTangent e z v
  let U := inverseChartTangent e z w
  have hvw := congrArg (fun T : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ,E n) p) => T V U) h
  have hself : inducedMetric (I := 𝓘(ℝ,E n)) W p V U =
      (1/2 : ℝ) * metricCrossTerm (I := 𝓘(ℝ,E n)) W W p V U := by
    let A := actualAmbientDerivative (I := 𝓘(ℝ,E n)) W p
    change inner ℝ (A V) (A U) = 1/2 * (inner ℝ (A V) (A U) + inner ℝ (A V) (A U))
    ring
  change ((μ^2)⁻¹ • ((g.inner p).toLinearMap₁₂ - inducedMetric (I := 𝓘(ℝ,E n)) (F+μ•W) p)) V U =
    ((μ^2)⁻¹ • ((g.inner p).toLinearMap₁₂ - inducedMetric (I := 𝓘(ℝ,E n)) F p)) V U -
      μ⁻¹ * metricCrossTerm (I := 𝓘(ℝ,E n)) F W p V U -
      (1/2 : ℝ) * metricCrossTerm (I := 𝓘(ℝ,E n)) W W p V U
  simpa only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_self, sub_zero, hself] using hvw

omit [IsManifold 𝓘(ℝ,E n) ∞ M] in
theorem weighted_history_cross_jet
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (P W : M → E (criticalDim n))
    (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ P)
    (hW : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ W)
    {y : E n} (hy : y ∈ e.target) (v w : E n) (k : ℕ) {u A B : ℝ} (hu : 0 ≤ u)
    (hA : ∀ j ≤ k, u^j * ‖iteratedFDeriv ℝ (j+1) (P ∘ (e.symm : E n → M)) y‖ ≤ A)
    (hB : ∀ j ≤ k, u^j * ‖iteratedFDeriv ℝ (j+1) (W ∘ (e.symm : E n → M)) y‖ ≤ B) :
    u^k * ‖iteratedFDeriv ℝ k (chartBilinCoefficient e (metricCrossTerm
      (I := 𝓘(ℝ,E n)) P W) v w) y‖ ≤ 2*(‖v‖*‖w‖)*(2:ℝ)^k*A*B := by
  have h := Filter.eventually_of_mem (e.open_target.mem_nhds hy)
    (metricCrossTerm_chart_eqOn e he P W hP hW v w)
  have hjet := (Filter.EventuallyEq.iteratedFDeriv ℝ h k).eq_of_nhds
  rw [hjet]
  have hc := contMDiffOn_symm_of_mem_maximalAtlas he
  exact weighted_crossGram_jet_le e.open_target hy _ _
    (hP.comp_contMDiffOn hc).contDiffOn (hW.comp_contMDiffOn hc).contDiffOn v w k hu hA hB

/-- Exact coefficient price for the same original metric. There is one factor
of the reciprocal of μ in the reference pairing, and no such factor in the
quadratic term. The price is uniform over all orders up to m. -/
theorem weighted_historyCoefficient_le
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _))
    {μ : ℝ} (hμ : μ ≠ 0) (F W : M → E (criticalDim n))
    (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F)
    (hW : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ W)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    {y : E n} (hy : y ∈ e.target) (v w : E n) (k m : ℕ) (hk : k ≤ m)
    {u PH PF PW : ℝ} (hu : 0 ≤ u) (hPF : 0 ≤ PF) (hPW : 0 ≤ PW)
    (regular : ContDiffAt ℝ k (historyCoefficient g μ F e v w) y)
    (base : u^k * ‖iteratedFDeriv ℝ k (historyCoefficient g μ F e v w) y‖ ≤ PH*‖v‖*‖w‖)
    (reference : ∀ j ≤ k, u^j * ‖iteratedFDeriv ℝ (j+1) (F ∘ (e.symm : E n → M)) y‖ ≤ PF)
    (position : ∀ j ≤ k, u^j * ‖iteratedFDeriv ℝ (j+1) (W ∘ (e.symm : E n → M)) y‖ ≤ PW) :
    u^k * ‖iteratedFDeriv ℝ k (historyCoefficient g μ (F+μ•W) e v w) y‖ ≤
      (PH + (2:ℝ)^m * (2 * |μ⁻¹| * PF * PW + PW^2)) * ‖v‖ * ‖w‖ := by
  let c := chartBilinCoefficient e (metricCrossTerm (I := 𝓘(ℝ,E n)) F W) v w
  let s := chartBilinCoefficient e (metricCrossTerm (I := 𝓘(ℝ,E n)) W W) v w
  have hc : ContDiffAt ℝ k c y := ((metricCrossTerm_chart_contDiffOn e he F W hF hW v w).contDiffAt
    (e.open_target.mem_nhds hy)).of_le (by simp)
  have hs : ContDiffAt ℝ k s y := ((metricCrossTerm_chart_contDiffOn e he W W hW hW v w).contDiffAt
    (e.open_target.mem_nhds hy)).of_le (by simp)
  have cc := weighted_history_cross_jet e he F W hF hW hy v w k hu reference position
  have ss := weighted_history_cross_jet e he W W hW hW hy v w k hu position position
  change u^k * ‖iteratedFDeriv ℝ k c y‖ ≤ _ at cc
  change u^k * ‖iteratedFDeriv ℝ k s y‖ ≤ _ at ss
  rw [historyCoefficient_eq g hμ F W hF hW e v w]
  change u^k * ‖iteratedFDeriv ℝ k
    ((historyCoefficient g μ F e v w - μ⁻¹ • c) - (1/2 : ℝ) • s) y‖ ≤ _
  have scaledC : ContDiffAt ℝ k (μ⁻¹ • c) y := hc.const_smul (μ⁻¹ : ℝ)
  have scaledS : ContDiffAt ℝ k ((1/2 : ℝ) • s) y := hs.const_smul (1/2 : ℝ)
  have part : ContDiffAt ℝ k (historyCoefficient g μ F e v w - μ⁻¹ • c) y := regular.sub scaledC
  rw [iteratedFDeriv_sub_apply part scaledS,
    iteratedFDeriv_sub_apply regular scaledC, iteratedFDeriv_const_smul_apply hc,
    iteratedFDeriv_const_smul_apply hs]
  have tri := (norm_sub_le (iteratedFDeriv ℝ k (historyCoefficient g μ F e v w) y -
    μ⁻¹ • iteratedFDeriv ℝ k c y) ((1/2 : ℝ) • iteratedFDeriv ℝ k s y)).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at tri
  calc
    _ ≤ u^k * (‖iteratedFDeriv ℝ k (historyCoefficient g μ F e v w) y‖ +
        |μ⁻¹| * ‖iteratedFDeriv ℝ k c y‖ + (1/2 : ℝ) * ‖iteratedFDeriv ℝ k s y‖) :=
      mul_le_mul_of_nonneg_left tri (pow_nonneg hu _)
    _ = u^k * ‖iteratedFDeriv ℝ k (historyCoefficient g μ F e v w) y‖ +
          |μ⁻¹| * (u^k * ‖iteratedFDeriv ℝ k c y‖) +
          (1/2 : ℝ) * (u^k * ‖iteratedFDeriv ℝ k s y‖) := by ring
    _ ≤ PH*‖v‖*‖w‖ + |μ⁻¹| * (2*(‖v‖*‖w‖)*(2:ℝ)^k*PF*PW) +
        (1/2 : ℝ)*(2*(‖v‖*‖w‖)*(2:ℝ)^k*PW*PW) :=
      add_le_add (add_le_add base (mul_le_mul_of_nonneg_left cc (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left ss (by norm_num))
    _ = (PH + (2:ℝ)^k * (2 * |μ⁻¹| * PF * PW + PW^2)) * ‖v‖ * ‖w‖ := by ring
    _ ≤ _ := by gcongr; norm_num

private theorem compact_jet_price {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f : X → Z) {T : Set X}
    (hT : IsCompact T) (hf : ∀ y ∈ T, ContDiffAt ℝ ∞ f y) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ m, ∀ y ∈ T, ‖iteratedFDeriv ℝ k f y‖ ≤ C := by
  have each (k : ℕ) : ∃ c : ℝ, ∀ y ∈ T, ‖iteratedFDeriv ℝ k f y‖ ≤ c := by
    apply hT.exists_bound_of_continuousOn
    intro y hy
    exact ((hf y hy).iteratedFDeriv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  choose c hc using each
  refine ⟨∑ j ∈ Finset.range (m+1), max 0 (c j),
    Finset.sum_nonneg (fun _ _ => le_max_left _ _), ?_⟩
  intro k hk y hy
  exact ((hc k y hy).trans (le_max_right _ _)).trans
    (Finset.single_le_sum (f := fun j => max 0 (c j))
      (fun _ _ => le_max_left _ _) (Finset.mem_range.mpr (by omega)))

omit [IsManifold 𝓘(ℝ,E n) ∞ M] in
private theorem installedPrefix_contMDiff (W V : ℕ → M → E (criticalDim n))
    (W₀ : M → E (criticalDim n)) (hW₀ : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ W₀)
    (start N : ℕ) (hw : W start = W₀)
    (step : ∀ l ≤ N, W (start+l+1) = W (start+l) + V (start+l))
    (hv : ∀ l ≤ N, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (V (start+l))) :
    ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (W (start+(N+1))) := by
  have hW (j : ℕ) (hj : j ≤ N+1) :
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (W (start+j)) := by
    induction j with
    | zero => simpa only [Nat.add_zero, hw] using hW₀
    | succ j ih =>
      rw [← Nat.add_assoc, step j (by omega)]
      exact (ih (by omega)).add (hv j (by omega))
  exact hW _ le_rfl

/-- A common bound is fixed before any continuation by taking compact maxima
of the reference map, the original reference defect and the starting position.
The supplied model representative is identified with the original reference
defect on each observing germ; its derivative bounds are proved on the
compact set. The velocity estimates are required only for attained steps. -/
theorem exists_uniform_history_price_of_reference
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _))
    {μ : ℝ} (hμ : μ ≠ 0) (F W₀ : M → E (criticalDim n))
    (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F)
    (hW₀ : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ W₀)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    {T : Set (E n)} (hT : IsCompact T) (hTe : T ⊆ e.target)
    (baseForm : E n → E n →L[ℝ] E n →L[ℝ] ℝ)
    (baseSmooth : ∀ y ∈ T, ContDiffAt ℝ ∞ baseForm y)
    (repr : ∀ y ∈ T, ∀ v w, historyCoefficient g μ F e v w =ᶠ[𝓝 y] fun z => baseForm z v w)
    (r m : ℕ) {x β C L : ℝ} (hx : 0 < x) (hx1 : x < 1) (hβ0 : 0 ≤ β)
    (hβ : 2*β ≤ blockExponent r/4096) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    let A := blockExponent r+2*β
    let h := fun l : ℕ => x^((65/32 : ℝ)^l)
    let a := fun l : ℕ => (h l)^A
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (W V : ℕ → M → E (criticalDim n)) (start N : ℕ), W start = W₀ →
      (∀ l ≤ N, W (start+l+1) = W (start+l) + V (start+l)) →
      (∀ l ≤ N, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (V (start+l))) →
      ∀ y ∈ T,
      (∀ k ≤ 2, ‖iteratedFDeriv ℝ (k+1) (W (start+(N+1)) ∘ (e.symm : E n → M)) y‖ ≤ L) →
      (∀ l ≤ N, ∀ i ≤ m, (a l)^(i+2) *
        ‖iteratedFDeriv ℝ (i+2) (fderiv ℝ (V (start+l) ∘ (e.symm : E n → M))) y‖ ≤
          C * (h l)^(2/5 : ℝ)) →
      ∀ k ≤ m, ∀ v w, (a N)^k * ‖iteratedFDeriv ℝ k
        (historyCoefficient g μ (F+μ•W (start+(N+1))) e v w) y‖ ≤ K * ‖v‖ * ‖w‖ := by
  intro A h a
  have chartReg {P : M → E (criticalDim n)}
      (hp : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ P) (y) (hy : y ∈ T) :
      ContDiffAt ℝ ∞ (P ∘ (e.symm : E n → M)) y :=
    (hp.contMDiffAt.comp y (contMDiffAt_symm_of_mem_maximalAtlas he (hTe hy))).contDiffAt
  obtain ⟨PF, hPF, fund⟩ := compact_jet_price (F ∘ (e.symm : E n → M)) hT (chartReg hF) (m+1)
  obtain ⟨PH, hPH, paid⟩ := compact_jet_price baseForm hT baseSmooth m
  obtain ⟨PW, hPW, grad⟩ := exists_uniform_installed_gradient_table W₀ (e.symm : E n → M)
    hT (chartReg hW₀) r m hx hx1 hβ0 hβ hC hL
  refine ⟨PH + (2:ℝ)^m * (2 * |μ⁻¹| * PF * PW + PW^2), by positivity, ?_⟩
  intro W V start N hw step hv y hy low velocity k hk v w
  have ha0 : 0 ≤ a N := Real.rpow_nonneg (Real.rpow_nonneg hx.le _) _
  have hA : 0 ≤ A := by dsimp [A]; linarith only [blockExponent_pos r, hβ0]
  have ha1 : a N ≤ 1 := Real.rpow_le_one (Real.rpow_nonneg hx.le _)
    (Real.rpow_le_one hx.le hx1.le (by positivity)) hA
  have hW := installedPrefix_contMDiff W V W₀ hW₀ start N hw step hv
  have gradPaid := grad W V start N hw step y hy (fun l hl => chartReg (hv l hl) y hy) low velocity
  have hB : ContDiffAt ℝ k baseForm y := (baseSmooth y hy).of_le (by simp)
  have hrepr := repr y hy v w
  apply weighted_historyCoefficient_le g hμ F (W (start+(N+1))) hF hW e he
    (hTe hy) v w k m hk ha0 hPF hPW
  · exact ((hB.clm_apply contDiffAt_const).clm_apply contDiffAt_const).congr_of_eventuallyEq hrepr
  · rw [(hrepr.iteratedFDeriv ℝ k).eq_of_nhds]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ha0 ha1)).trans
      ((bilinear_coefficient_jet_norm_le hB v w).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (paid k hk y hy) (norm_nonneg v))
          (norm_nonneg w)))
  · intro j hj
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ha0 ha1)).trans
      (fund (j+1) (by omega) y hy)
  · intro j hj
    exact gradPaid j (hj.trans hk)

/-- The original divided residual in the continuous bilinear coordinate space. -/
def chartHistoryTensor
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _))
    (μ : ℝ) (F : M → E (criticalDim n)) (e : OpenPartialHomeomorph M (E n)) : E n → ChartForm (E n) :=
  (μ^2)⁻¹ • chartTensorField e (originalResidual g F)

theorem chartHistoryTensor_apply
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _))
    (μ : ℝ) (F : M → E (criticalDim n)) (e : OpenPartialHomeomorph M (E n)) (z v w : E n) :
    chartHistoryTensor g μ F e z v w = historyCoefficient g μ F e v w z := rfl

theorem chartHistoryTensor_contDiffOn
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _))
    (μ : ℝ) (F : M → E (criticalDim n)) (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) :
    ContDiffOn ℝ ∞ (chartHistoryTensor g μ F e) e.target :=
  (chartTensorField_originalResidual_contDiffOn e he g F hF).const_smul ((μ^2)⁻¹ : ℝ)

/-- The same full tensor price applies at entrance for every inherited width,
and at every nonempty attained prefix for its actual last outgoing width. -/
theorem exists_uniform_original_metric_history
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _))
    {μ : ℝ} (hμ : μ ≠ 0) (F W₀ : M → E (criticalDim n))
    (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F)
    (hW₀ : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ W₀)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    {T : Set (E n)} (hT : IsCompact T) (hTe : T ⊆ e.target)
    (r m : ℕ) {x β C L : ℝ} (hx : 0 < x) (hx1 : x < 1) (hβ0 : 0 ≤ β)
    (hβ : 2*β ≤ blockExponent r/4096) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    let A := blockExponent r+2*β
    let h := fun l : ℕ => x^((65/32 : ℝ)^l)
    let a := fun l : ℕ => (h l)^A
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∀ y ∈ T, ∀ k ≤ m,
        u^k * ‖iteratedFDeriv ℝ k (chartHistoryTensor g μ (F+μ•W₀) e) y‖ ≤ K) ∧
      ∀ (W V : ℕ → M → E (criticalDim n)) (start N : ℕ), W start = W₀ →
      (∀ l ≤ N, W (start+l+1) = W (start+l) + V (start+l)) →
      (∀ l ≤ N, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (V (start+l))) →
      ∀ y ∈ T,
      (∀ k ≤ 2, ‖iteratedFDeriv ℝ (k+1) (W (start+(N+1)) ∘ (e.symm : E n → M)) y‖ ≤ L) →
      (∀ l ≤ N, ∀ i ≤ m, (a l)^(i+2) *
        ‖iteratedFDeriv ℝ (i+2) (fderiv ℝ (V (start+l) ∘ (e.symm : E n → M))) y‖ ≤
          C * (h l)^(2/5 : ℝ)) →
      ∀ k ≤ m, (a N)^k * ‖iteratedFDeriv ℝ k
        (chartHistoryTensor g μ (F+μ•W (start+(N+1))) e) y‖ ≤ K := by
  intro A h a
  have hbase := chartHistoryTensor_contDiffOn g μ F hF e he
  obtain ⟨K, hK, price⟩ := exists_uniform_history_price_of_reference g hμ F W₀ hF hW₀ e he hT hTe
    (chartHistoryTensor g μ F e) (fun _ hy => hbase.contDiffAt (e.open_target.mem_nhds (hTe hy)))
    (fun _ _ _ _ => Filter.Eventually.of_forall fun _ => rfl) r m hx hx1 hβ0 hβ hC hL
  have initial := chartHistoryTensor_contDiffOn g μ (F+μ•W₀)
    (hF.add (contMDiff_const_rescale W₀ hW₀ μ)) e he
  obtain ⟨I, _, initialPaid⟩ := compact_jet_price (chartHistoryTensor g μ (F+μ•W₀) e) hT
    (fun _ hy => initial.contDiffAt (e.open_target.mem_nhds (hTe hy))) m
  refine ⟨max I K, hK.trans (le_max_right _ _), ?_, ?_⟩
  · intro u hu hu1 y hy k hk
    exact ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hu hu1)).trans
      (initialPaid k hk y hy)).trans (le_max_left _ _)
  · intro W V start N hw step hv y hy low vel k hk
    have endSmooth := installedPrefix_contMDiff W V W₀ hW₀ start N hw step hv
    have hs := chartHistoryTensor_contDiffOn g μ (F+μ•W (start+(N+1)))
      (hF.add (contMDiff_const_rescale _ endSmooth μ)) e he
    apply le_trans _ (le_max_right I K)
    apply weighted_bilinear_jet_norm_le ((hs.contDiffAt (e.open_target.mem_nhds (hTe hy))).of_le (by simp))
      (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hx _) _) hK
    exact price W V start N hw step hv y hy low vel k hk

/-- One price before every chart choice and every finite continuation, including an empty observing family. -/
theorem exists_uniform_original_metric_atlas_history {ι : Type*} [Fintype ι]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _))
    {μ : ℝ} (hμ : μ ≠ 0) (F W₀ : M → E (criticalDim n))
    (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F)
    (hW₀ : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ W₀)
    (e : ι → OpenPartialHomeomorph M (E n)) (he : ∀ ob, e ob ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (T : ι → Set (E n)) (hT : ∀ ob, IsCompact (T ob)) (hTe : ∀ ob, T ob ⊆ (e ob).target)
    (r m : ℕ) {x β C L : ℝ} (hx : 0 < x) (hx1 : x < 1) (hβ0 : 0 ≤ β)
    (hβ : 2*β ≤ blockExponent r/4096) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    let A := blockExponent r+2*β
    let h := fun l : ℕ => x^((65/32 : ℝ)^l)
    let a := fun l : ℕ => (h l)^A
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ob,
      (∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∀ y ∈ T ob, ∀ k ≤ m,
        u^k * ‖iteratedFDeriv ℝ k (chartHistoryTensor g μ (F+μ•W₀) (e ob)) y‖ ≤ K) ∧
      ∀ (W V : ℕ → M → E (criticalDim n)) (start N : ℕ), W start = W₀ →
      (∀ l ≤ N, W (start+l+1) = W (start+l) + V (start+l)) →
      (∀ l ≤ N, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (V (start+l))) →
      ∀ y ∈ T ob,
      (∀ k ≤ 2, ‖iteratedFDeriv ℝ (k+1) (W (start+(N+1)) ∘ ((e ob).symm : E n → M)) y‖ ≤ L) →
      (∀ l ≤ N, ∀ i ≤ m, (a l)^(i+2) *
        ‖iteratedFDeriv ℝ (i+2) (fderiv ℝ (V (start+l) ∘ ((e ob).symm : E n → M))) y‖ ≤
          C * (h l)^(2/5 : ℝ)) →
      ∀ k ≤ m, (a N)^k * ‖iteratedFDeriv ℝ k
        (chartHistoryTensor g μ (F+μ•W (start+(N+1))) (e ob)) y‖ ≤ K := by
  intro A h a
  have localPrice (ob : ι) := exists_uniform_original_metric_history g hμ F W₀ hF hW₀
    (e ob) (he ob) (hT ob) (hTe ob) r m hx hx1 hβ0 hβ hC hL
  choose c nonneg initial prolonged using localPrice
  have leSum (ob : ι) : c ob ≤ ∑ t, c t :=
    Finset.single_le_sum (s := Finset.univ) (f := c) (fun t _ => nonneg t) (Finset.mem_univ ob)
  refine ⟨∑ t, c t, Finset.sum_nonneg (fun i _ => nonneg i), fun ob => ⟨?_, ?_⟩⟩
  · intro u hu hu1 y hy k hk
    exact (initial ob u hu hu1 y hy k hk).trans (leSum ob)
  · intro W V start N hw step hv y hy low vel k hk
    exact (prolonged ob W V start N hw step hv y hy low vel k hk).trans (leSum ob)

#print axioms historyCoefficient_eq
#print axioms weighted_history_cross_jet
#print axioms weighted_historyCoefficient_le
#print axioms exists_uniform_history_price_of_reference
#print axioms chartHistoryTensor_apply
#print axioms chartHistoryTensor_contDiffOn
#print axioms exists_uniform_original_metric_history
#print axioms exists_uniform_original_metric_atlas_history
end CriticalEmbedding.Convergence
end
