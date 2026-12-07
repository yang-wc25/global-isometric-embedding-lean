import CriticalEmbedding.Correction.Phase1.QuarticCorrection
import CriticalEmbedding.Endpoint.DerivativeSeries
import CriticalEmbedding.Endpoint.ChartBudgetClass
import CriticalEmbedding.Convergence.Smoothing.TensorSectionCoordinates
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Linear and quadratic changes of the original physical metric along one
sequence. A single absolutely summable budget for the actual displacement
differentials pays for both terms in the operator norm of the tangent fiber. -/

noncomputable section
open Manifold IsManifold Bundle Set Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff BigOperators Topology NNReal ENNReal Manifold

namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1200000

/-- An absolutely summable nonnegative charge controls its squares, with
the total squared as an explicit upper bound. -/
theorem physicalQuadraticBudget (a : ℕ → ℝ≥0) (ha : Summable fun j ↦ (a j : ℝ))
    (B : ℝ) :
    let S := ∑' j, (a j : ℝ)
    let fee := fun j ↦ 2 * B * (a j : ℝ) + (a j : ℝ)^2
    Summable (fun j ↦ (a j : ℝ)^2) ∧ Summable fee ∧ (∑' j, fee j) ≤ 2*B*S + S^2 := by
  intro S fee
  have term (j : ℕ) : (a j : ℝ) ≤ S := by
    change (a j : ℝ) ≤ ∑' i : ℕ, (a i : ℝ)
    have oneTerm := ha.sum_le_tsum ({j} : Finset ℕ) (fun k _ ↦ (a k).property)
    rw [Finset.sum_singleton] at oneTerm
    exact Eq.mp (by rfl) oneTerm
  have bound (j : ℕ) : (a j : ℝ)^2 ≤ S * (a j : ℝ) := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (term j) (a j).property
  have square : Summable (fun j ↦ (a j : ℝ)^2) :=
    (ha.mul_left S).of_nonneg_of_le (fun j ↦ sq_nonneg _) bound
  have total : (∑' j, (a j : ℝ)^2) ≤ S^2 := by
    calc
      _ ≤ ∑' j : ℕ, S * (a j : ℝ) := square.tsum_le_tsum bound (ha.mul_left S)
      _ = S * S := ha.tsum_mul_left S
      _ = S^2 := (pow_two S).symm
  refine ⟨square, (ha.mul_left (2*B)).add square, ?_⟩
  change (∑' j : ℕ, (2*B*(a j : ℝ) + (a j : ℝ)^2)) ≤ 2*B*S + S^2
  rw [(ha.mul_left (2*B)).tsum_add square, ha.tsum_mul_left]
  change 2*B*S + (∑' j, (a j : ℝ)^2) ≤ 2*B*S + S^2
  exact add_le_add le_rfl total

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, E n)
local notation "IY" => 𝓘(ℝ, E (criticalDim n))
local notation "MetricData" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

def physicalGramAt (F : M → Y) (x : M) : TangentForm X x :=
  continuousTensorSection (inducedMetric (I := IM) F) x

def physicalCrossAt (F U : M → Y) (x : M) : TangentForm X x :=
  continuousTensorSection (metricCrossTerm (I := IM) F U) x

def physicalMetricChange (F : ℕ → M → Y) (x : M) (j : ℕ) : TangentForm X x :=
  physicalGramAt (F (j+1)) x - physicalGramAt (F j) x

theorem physicalMetricChange_telescope (F : ℕ → M → Y) (x : M) (N : ℕ) :
    ∑ j ∈ Finset.range N, physicalMetricChange F x j = physicalGramAt (F N) x - physicalGramAt (F 0) x := by
  induction N with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty]
    exact (sub_self (physicalGramAt (F 0) x)).symm
  | succ N ih => rw [Finset.sum_range_succ, ih]; unfold physicalMetricChange; abel

private theorem gramPair_opNorm {T V : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (D E : T →L[ℝ] V) :
    ‖(nativeRealInner V).bilinearComp D E‖ ≤ ‖D‖*‖E‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg D) (norm_nonneg E))
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  change ‖inner ℝ (D u) (E w)‖ ≤ ‖D‖*‖E‖*‖u‖*‖w‖
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul (D.le_opNorm u) (E.le_opNorm w)
    (norm_nonneg _) (by positivity)).trans_eq (by ring))

private theorem physicalVelocity_step (F U : ℕ → M → Y)
    (step : ∀ j x, F (j+1) x = F j x + U j x)
    (hF : ContMDiff IM IY ∞ (F 0)) (hU : ∀ j, ContMDiff IM IY ∞ (U j)) :
    ∀ j x, actualVelocity (I := IM) (F (j+1)) x =
      actualVelocity (I := IM) (F j) x + actualVelocity (I := IM) (U j) x := by
  have maps (j : ℕ) : F (j+1) = F j + U j := funext (step j)
  have reg (j : ℕ) : ContMDiff IM IY ∞ (F j) := by
    induction j with
    | zero => exact hF
    | succ j ih => rw [maps j]; exact ih.add (hU j)
  intro j x
  rw [maps j]
  exact ambientDerivative_add (F j) (U j) (reg j) (hU j) x

theorem physicalMetricChange_split (F U : ℕ → M → Y)
    (step : ∀ j x, F (j+1) x = F j x + U j x)
    (hF : ContMDiff IM IY ∞ (F 0)) (hU : ∀ j, ContMDiff IM IY ∞ (U j)) (x : M) (j : ℕ) :
    physicalMetricChange F x j = physicalCrossAt (F j) (U j) x + physicalGramAt (U j) x := by
  ext u w
  let D := actualVelocity (I := IM) (F j) x
  let V := actualVelocity (I := IM) (U j) x
  change inner ℝ (actualVelocity (I := IM) (F (j+1)) x u) (actualVelocity (I := IM) (F (j+1)) x w) -
    inner ℝ (D u) (D w) = (inner ℝ (D u) (V w) + inner ℝ (V u) (D w)) + inner ℝ (V u) (V w)
  rw [physicalVelocity_step F U step hF hU j x]
  change inner ℝ (D u + V u) (D w + V w) - _ = _
  rw [inner_add_left, inner_add_right, inner_add_right]
  ring

-- Expose the standard operator norm of the same Riemannian tangent fiber
-- directly at the tensor abbreviation used by the metric series.
local instance (priority := 2100) physicalMetricFiberSeminorm
    [RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _)] (x : M) :
    SeminormedAddCommGroup (TangentForm (E n) x) := by
  let T := TangentSpace 𝓘(ℝ,E n) x
  letI : NormedAddCommGroup T := inferInstanceAs (NormedAddCommGroup (TangentSpace 𝓘(ℝ,E n) x))
  letI : NormedSpace ℝ T := inferInstanceAs (NormedSpace ℝ (TangentSpace 𝓘(ℝ,E n) x))
  letI : NormedAddCommGroup (T →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  exact (show NormedAddCommGroup (T →L[ℝ] (T →L[ℝ] ℝ)) from
    ContinuousLinearMap.toNormedAddCommGroup).toSeminormedAddCommGroup

local instance (priority := 2400) physicalMetricFiberNorm
    [RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _)] (x : M) :
    Norm (TangentForm (E n) x) := (physicalMetricFiberSeminorm x).toSeminormedAddGroup.toNorm

local instance (priority := 2400) physicalTangentDualContinuousAdd
    [RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _)] :
    ∀ x : M, ContinuousAdd (TangentSpace 𝓘(ℝ,E n) x →L[ℝ] ℝ) := by
  intro x
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E n) x →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  infer_instance

section Intrinsic
variable [RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _)]

/-- This is the ambient derivative inequality supplied to the height endpoint,
in its original extended-norm tangent slots. -/
theorem physicalVelocity_opNorm_of_budget {F : M → Y} (x : M) (a : ℝ≥0)
    (h : ∀ u : TangentSpace IM x, ‖mfderiv IM IY F x u‖ₑ ≤ (a : ℝ≥0∞) * ‖u‖ₑ) :
    ‖actualVelocity (I := IM) F x‖ ≤ (a : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ a.property
  intro u
  have q := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp)) (h u)
  change ‖(NormedSpace.fromTangentSpace (𝕜 := ℝ) (F x)) (mfderiv IM IY F x u)‖ ≤ (a : ℝ)*‖u‖
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_enorm, norm_tangentSpace_vectorSpace] at q
  exact q

/-- The linear strain, the Gram self-pairing, and their actual tensor
increment have absolutely summable fiber operator norms. The same numeric
series pays for the total variation of the induced metrics. -/
structure PhysicalMetricSeriesAt (F U : ℕ → M → Y) (x : M) (a : ℕ → ℝ≥0) (B : ℝ) : Prop where
  velocity : ∀ j, ‖actualVelocity (I := IM) (F j) x‖ ≤ B
  linear : ∀ j, ‖physicalCrossAt (F j) (U j) x‖ ≤ 2 * B * a j
  quadratic : ∀ j, ‖physicalGramAt (U j) x‖ ≤ (a j : ℝ)^2
  change : ∀ j, ‖physicalMetricChange F x j‖ ≤ 2 * B * a j + (a j : ℝ)^2
  linearSummable : Summable fun j ↦ ‖physicalCrossAt (F j) (U j) x‖
  quadraticSummable : Summable fun j ↦ ‖physicalGramAt (U j) x‖
  changeSummable : Summable fun j ↦ ‖physicalMetricChange F x j‖
  variation : (∑' j, ‖physicalMetricChange F x j‖) ≤ 2 * B * (∑' j, (a j : ℝ)) + (∑' j, (a j : ℝ))^2

theorem physicalMetricSeriesAt_of_budget (F U : ℕ → M → Y)
    (step : ∀ j x, F (j+1) x = F j x + U j x)
    (hF : ContMDiff IM IY ∞ (F 0)) (hU : ∀ j, ContMDiff IM IY ∞ (U j))
    (a : ℕ → ℝ≥0) (ha : Summable fun j ↦ (a j : ℝ)) (x : M)
    (hD : ∀ j (u : TangentSpace IM x), ‖mfderiv IM IY (U j) x u‖ₑ ≤ (a j : ℝ≥0∞) * ‖u‖ₑ)
    {C₀ : ℝ} (initial : ‖actualVelocity (I := IM) (F 0) x‖ ≤ C₀) :
    PhysicalMetricSeriesAt F U x a (C₀ + ∑' j, (a j : ℝ)) := by
  let D := fun j ↦ actualVelocity (I := IM) (F j) x
  let V := fun j ↦ actualVelocity (I := IM) (U j) x
  let B := C₀ + ∑' j, (a j : ℝ)
  have paid (j : ℕ) : ‖V j‖ ≤ a j := physicalVelocity_opNorm_of_budget x (a j) (hD j)
  have finiteBound (N : ℕ) : ‖D N‖ ≤ C₀ + ∑ j ∈ Finset.range N, (a j : ℝ) := by
    induction N with
    | zero => simpa using initial
    | succ N ih =>
      change ‖actualVelocity (I := IM) (F (N+1)) x‖ ≤ _
      rw [physicalVelocity_step F U step hF hU N x, Finset.sum_range_succ, ← add_assoc]
      change ‖D N+V N‖ ≤ (C₀+∑ j ∈ Finset.range N, (a j : ℝ))+(a N : ℝ)
      exact (ContinuousLinearMap.opNorm_add_le (D N) (V N)).trans (add_le_add ih (paid N))
  have uniform (j : ℕ) : ‖D j‖ ≤ B := (finiteBound j).trans
    (add_le_add (le_refl C₀) (ha.sum_le_tsum (Finset.range j) (fun k _ ↦ (a k).property)))
  have hB : 0 ≤ B := (show 0 ≤ ‖D 0‖ from norm_nonneg (D 0)).trans (uniform 0)
  have cross (j : ℕ) : ‖physicalCrossAt (F j) (U j) x‖ ≤ 2*B*a j := by
    have split : physicalCrossAt (F j) (U j) x =
        (nativeRealInner Y).bilinearComp (D j) (V j) + (nativeRealInner Y).bilinearComp (V j) (D j) := by
      ext u w; rfl
    rw [split]
    calc
      _ ≤ ‖D j‖*‖V j‖ + ‖V j‖*‖D j‖ :=
        (norm_add_le _ _).trans (add_le_add (gramPair_opNorm _ _) (gramPair_opNorm _ _))
      _ ≤ B * (a j : ℝ) + (a j : ℝ) * B := add_le_add
        (mul_le_mul (uniform j) (paid j) (show 0 ≤ ‖V j‖ from norm_nonneg (V j)) hB)
        (mul_le_mul (paid j) (uniform j) (show 0 ≤ ‖D j‖ from norm_nonneg (D j)) (a j).property)
      _ = _ := by ring
  have gram (j : ℕ) : ‖physicalGramAt (U j) x‖ ≤ (a j : ℝ)^2 := by
    have same : physicalGramAt (U j) x = (nativeRealInner Y).bilinearComp (V j) (V j) := by ext u w; rfl
    rw [same, pow_two]
    exact (gramPair_opNorm _ _).trans
      (mul_le_mul (paid j) (paid j) (show 0 ≤ ‖V j‖ from norm_nonneg (V j)) (a j).property)
  have full (j : ℕ) : ‖physicalMetricChange F x j‖ ≤ 2*B*a j + (a j : ℝ)^2 := by
    rw [physicalMetricChange_split F U step hF hU x j]
    exact (norm_add_le _ _).trans (add_le_add (cross j) (gram j))
  obtain ⟨squares, fees, total⟩ := physicalQuadraticBudget a ha B
  have variation := fees.of_nonneg_of_le (fun j ↦ norm_nonneg _) full
  exact ⟨uniform, cross, gram, full, (ha.mul_left (2*B)).of_nonneg_of_le (fun j ↦ norm_nonneg _) cross,
    squares.of_nonneg_of_le (fun j ↦ norm_nonneg _) gram, variation, (variation.tsum_le_tsum full fees).trans total⟩

/-- The norm-convergent operator series lands in the actual prescribed
metric whenever the residual of these same maps tends to zero in each
pair of tangent directions. -/
theorem PhysicalMetricSeriesAt.hasSum_originalMetric {F U : ℕ → M → Y} {x : M}
    {a : ℕ → ℝ≥0} {B : ℝ} (table : PhysicalMetricSeriesAt F U x a B) (g : MetricData)
    (residual : ∀ u w : TangentSpace IM x,
      Tendsto (fun j ↦ originalResidual g (F j) x u w) atTop (𝓝 0)) :
    HasSum (physicalMetricChange F x) (g.inner x - physicalGramAt (F 0) x) := by
  have hs : Summable (physicalMetricChange F x) := table.changeSummable.of_norm
  have finite := hs.hasSum.tendsto_sum_nat
  simp only [physicalMetricChange_telescope] at finite
  have identify : (∑' j, physicalMetricChange F x j) = g.inner x - physicalGramAt (F 0) x := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro w
    let ev : TangentForm X x →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ w).comp
      (ContinuousLinearMap.apply ℝ (TangentSpace IM x →L[ℝ] ℝ) u)
    have test := (ev.continuous.tendsto _).comp finite
    let c := g.inner x u w - physicalGramAt (F 0) x u w
    have ht : Tendsto (fun j ↦ c - originalResidual g (F j) x u w) atTop (𝓝 c) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := c)).sub (residual u w)
    have original : Tendsto (fun j ↦ ev (physicalGramAt (F j) x - physicalGramAt (F 0) x)) atTop (𝓝 c) :=
      ht.congr' (Eventually.of_forall fun j ↦ by
        change (g.inner x u w - inducedMetric (I := IM) (F 0) x u w) -
          (g.inner x u w - inducedMetric (I := IM) (F j) x u w) =
          inducedMetric (I := IM) (F j) x u w - inducedMetric (I := IM) (F 0) x u w
        ring)
    exact tendsto_nhds_unique test original
  rw [← identify]
  exact hs.hasSum

end Intrinsic

/-- One compactness estimate on the installed initial map supplies the
uniform velocity constant. The auxiliary metric here is precisely the
metric defining the displacement budget. -/
theorem exists_initial_physicalVelocity_bound [CompactSpace M] (auxiliary : MetricData)
    (F : M → Y) (hF : ContMDiff IM IY ∞ F) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖actualVelocity (I := IM) F x‖ ≤ C := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨C, hC, bound⟩ := Endpoint.exists_uniform_intrinsic_chart_budget auxiliary
    (fun _ : Unit ↦ F) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
    (fun x ↦ by
      let e := chartAt X x
      let f := F ∘ (e.symm : X → M)
      have hreg : ContDiffOn ℝ ∞ f e.target :=
        (hF.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x))).contDiffOn
      have hz : e x ∈ e.target := e.map_source (mem_chart_source X x)
      obtain ⟨K, hK, hsub, compact⟩ := local_compact_nhds (e.open_target.mem_nhds hz)
      obtain ⟨A, hA⟩ := compact.exists_bound_of_continuousOn (hreg.continuousOn.mono hsub)
      have cont : ContinuousOn (iteratedFDeriv ℝ 1 f) K :=
        (ContinuousOn.continuousOn_iteratedFDeriv hreg e.open_target (by simp)).mono hsub
      obtain ⟨L, hL⟩ := compact.exists_bound_of_continuousOn cont
      refine ⟨interior K, isOpen_interior, mem_interior_iff_mem_nhds.mpr hK, A, L, ?_⟩
      intro _ z hm
      have hm' := interior_subset hm
      refine ⟨(hreg.contDiffAt (e.open_target.mem_nhds (hsub hm'))).differentiableAt (by simp), ?_, ?_⟩
      · change ‖f z‖ ≤ A*1
        rw [mul_one]
        exact hA z hm'
      · change ‖fderiv ℝ f z‖ ≤ L*1
        rw [mul_one, ← norm_iteratedFDeriv_one]
        exact hL z hm')
  refine ⟨C, hC, ?_⟩
  intro x
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  have hv := (mfderiv IM IY F x).le_opNorm v
  rw [norm_tangentSpace_vectorSpace] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right (by simpa only [mul_one] using (bound () x).2) (norm_nonneg v))

/-- Original-metric telescoping on the actual scheduled iterates. The
per-operation differential charge is the same one used by the height
endpoint. A finite initial chart bound and its single sum determine the
uniform velocity and nonlinear variation constants. Only the original
residual on the finite basis is needed to identify the infinite sum. -/
theorem physicalMetricSeries_of_increment_budgets [CompactSpace M] (g auxiliary : MetricData)
    (F U : ℕ → M → Y) (step : ∀ j x, F (j+1) x = F j x + U j x)
    (hF : ContMDiff IM IY ∞ (F 0)) (hU : ∀ j, ContMDiff IM IY ∞ (U j))
    (a : ℕ → ℝ≥0) (ha : Summable fun j ↦ (a j : ℝ))
    (μ : ℝ) (h : ℕ → ℝ) (hpos : 0 < h 0) (hsmall : h 0 < 1)
    (hnext : ∀ j, h (j+1) = h j ^ (65/32 : ℝ))
    (hres : ∀ x : M, ∃ e : Module.Basis (Fin n) ℝ (TangentSpace IM x), ∀ i k, ∃ C : ℝ,
      ∀ᶠ j in atTop, ‖originalResidual g (F j) x (e i) (e k)‖ ≤ (μ^2 * h j) * C) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    (∀ j x (v : TangentSpace IM x), ‖mfderiv IM IY (U j) x v‖ₑ ≤ (a j : ℝ≥0∞) * ‖v‖ₑ) →
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ (∀ x, ‖actualVelocity (I := IM) (F 0) x‖ ≤ C₀) ∧
      ∀ x, PhysicalMetricSeriesAt F U x a (C₀ + ∑' j, (a j : ℝ)) ∧
        HasSum (physicalMetricChange F x) (g.inner x - physicalGramAt (F 0) x) ∧
        (∑' j, physicalCrossAt (F j) (U j) x) + (∑' j, physicalGramAt (U j) x) =
          g.inner x - physicalGramAt (F 0) x := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro hD
  obtain ⟨C₀, hC₀, first⟩ := exists_initial_physicalVelocity_bound auxiliary (F 0) hF
  obtain ⟨_, _, decay⟩ := Endpoint.amplitude_of_power_recurrence h (65/32) (by norm_num) hpos hsmall hnext
  refine ⟨C₀, hC₀, first, ?_⟩
  intro x
  have table := physicalMetricSeriesAt_of_budget F U step hF hU a ha x (fun j ↦ hD j x) (first x)
  obtain ⟨e, he⟩ := hres x
  have residual (u w : TangentSpace IM x) : Tendsto (fun j ↦ originalResidual g (F j) x u w) atTop (𝓝 0) := by
    obtain ⟨D, paid⟩ := Endpoint.originalResidual_bound_of_basis g F (fun j ↦ μ^2*h j) x e he u w
    have ht : Tendsto (fun j ↦ (μ^2*h j)*D) atTop (𝓝 0) := by simpa using (decay.const_mul (μ^2)).mul_const D
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [paid, ht.eventually (gt_mem_nhds hε)] with j hj small
    simpa only [dist_zero_right] using hj.trans_lt small
  have sum := table.hasSum_originalMetric g residual
  have both := table.linearSummable.of_norm.hasSum.add table.quadraticSummable.of_norm.hasSum
  have same : (fun j ↦ physicalCrossAt (F j) (U j) x + physicalGramAt (U j) x) = physicalMetricChange F x :=
    funext fun j ↦ (physicalMetricChange_split F U step hF hU x j).symm
  rw [same] at both
  exact ⟨table, sum, both.unique sum⟩

#print axioms physicalQuadraticBudget
#print axioms physicalMetricChange_split
#print axioms PhysicalMetricSeriesAt.hasSum_originalMetric
#print axioms physicalMetricSeries_of_increment_budgets

/-- Direct consumer of the existing paid physical increment record. In
particular the nonlinear series needs no additional summability or
amplitude smallness beyond the actual physical history. -/
theorem physicalMetricSeries_of_paid_budgets [CompactSpace M] (g auxiliary : MetricData)
    (F U : ℕ → M → Y) (step : ∀ j x, F (j+1) x = F j x + U j x)
    (hF : ContMDiff IM IY ∞ (F 0)) (hU : ∀ j, ContMDiff IM IY ∞ (U j))
    (a : ℕ → ℝ≥0) (value : ℕ → ℝ) (ρ : ℝ) (paid : Endpoint.AmbientIncrementBudgets auxiliary U ρ a value)
    (μ : ℝ) (h : ℕ → ℝ) (hpos : 0 < h 0) (hsmall : h 0 < 1)
    (hnext : ∀ j, h (j+1) = h j ^ (65/32 : ℝ))
    (hres : ∀ x : M, ∃ e : Module.Basis (Fin n) ℝ (TangentSpace IM x), ∀ i k, ∃ C : ℝ,
      ∀ᶠ j in atTop, ‖originalResidual g (F j) x (e i) (e k)‖ ≤ (μ^2 * h j) * C) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ (∀ x, ‖actualVelocity (I := IM) (F 0) x‖ ≤ C₀) ∧ ∀ x,
      PhysicalMetricSeriesAt F U x a (C₀ + ∑' j, (a j : ℝ)) ∧
      (∑' j, ‖physicalMetricChange F x j‖) ≤ 2 * (C₀ + ρ) * ρ + ρ^2 ∧
      HasSum (physicalMetricChange F x) (g.inner x - physicalGramAt (F 0) x) ∧
      (∑' j, physicalCrossAt (F j) (U j) x) + (∑' j, physicalGramAt (U j) x) =
        g.inner x - physicalGramAt (F 0) x := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨C₀, nonneg, initial, measured⟩ := physicalMetricSeries_of_increment_budgets g auxiliary F U step
    hF hU a paid.derivativeSummable μ h hpos hsmall hnext hres paid.derivativeStep
  refine ⟨C₀, nonneg, initial, ?_⟩
  intro x
  obtain ⟨table, sum, components⟩ := measured x
  let S := ∑' j, (a j : ℝ)
  have hS : 0 ≤ S := tsum_nonneg fun j ↦ (a j).property
  have hSρ : S ≤ ρ := paid.derivativeBudget
  have hρ := hS.trans hSρ
  have lt : 2*(C₀+S)*S ≤ 2*(C₀+ρ)*ρ := mul_le_mul
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl C₀) hSρ) (by norm_num)) hSρ hS (by positivity)
  exact ⟨table, table.variation.trans (add_le_add lt (pow_le_pow_left₀ hS hSρ 2)), sum, components⟩

#print axioms physicalMetricSeries_of_paid_budgets

end CriticalEmbedding.Convergence
end
