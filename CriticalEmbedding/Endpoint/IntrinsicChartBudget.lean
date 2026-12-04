import CriticalEmbedding.Reference.HeightPathControl
import CriticalEmbedding.Convergence.Checks.ScaleMargins

/-!
# Uniform value and intrinsic derivative budgets from physical charts

Each chart buffer and its two costs work for an entire family of maps. The
index may include both a smallness parameter and an operation number. A finite
cover gives constants for that same family in the chosen auxiliary metric.
The value and derivative weights are separate, as at TeX 3664–3672, 3702–3710.
-/

noncomputable section

open Bundle Manifold Filter Set Topology
open scoped BigOperators ContDiff Manifold NNReal

namespace CriticalEmbedding.Endpoint

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "IV" => 𝓘(ℝ, E N)

omit [CompactSpace M] in
/-- At a source point of the chart, the derivative of the physical map is the
Euclidean derivative of its representative composed with the chart derivative.
The latter has output in the ordinary coordinate norm. -/
private theorem mvfderiv_from_chart (f : M → E N) {x y : M}
    (hy : y ∈ (extChartAt IM x).source)
    (hf : DifferentiableAt ℝ (f ∘ (extChartAt IM x).symm) (extChartAt IM x y)) :
    mvfderiv IM f y =
      (fderiv ℝ (f ∘ (extChartAt IM x).symm) (extChartAt IM x y)).comp
        (mvfderiv IM (extChartAt IM x) y) := by
  let chart := extChartAt IM x
  let rep := f ∘ chart.symm
  have hrep : f =ᶠ[𝓝 y] rep ∘ chart := by
    filter_upwards [extChartAt_source_mem_nhds' hy] with z hz
    exact congrArg f (chart.left_inv hz).symm
  have heq : mvfderiv IM f y = mvfderiv IM (rep ∘ chart) y := hrep.mfderiv_eq
  have hchart : MDifferentiableAt IM IM chart y :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hy)
  have hrep' : MDifferentiableAt IM IV rep (chart y) := hf.mdifferentiableAt
  rw [heq, mvfderiv_comp y hrep' hchart, mvfderiv_eq_fderiv]
  rfl

/-- One constant works for all indices and points when each chart's two
bounds already work for all indices on one neighborhood. No global bound on
the supplied local chart constants is assumed. -/
theorem exists_uniform_intrinsic_chart_budget {ι : Type*}
    (auxiliary : Reference.Draft.Metric n M) (U : ι → M → E N)
    (valueWeight derivativeWeight : ι → ℝ)
    (hv : ∀ i, 0 ≤ valueWeight i) (hd : ∀ i, 0 ≤ derivativeWeight i)
    (hchart : ∀ x : M, ∃ O : Set (E n), IsOpen O ∧ extChartAt IM x x ∈ O ∧
      ∃ A B : ℝ, ∀ i, ∀ z ∈ O,
        DifferentiableAt ℝ (U i ∘ (extChartAt IM x).symm) z ∧
        ‖(U i ∘ (extChartAt IM x).symm) z‖ ≤ A * valueWeight i ∧
        ‖fderiv ℝ (U i ∘ (extChartAt IM x).symm) z‖ ≤ B * derivativeWeight i) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, ‖U i x‖ ≤ C * valueWeight i ∧
      ‖mfderiv IM IV (U i) x‖ ≤ C * derivativeWeight i := by
  classical
  let : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (E n) (TangentSpace IM : M → Type _) :=
    ⟨auxiliary.inner, auxiliary.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let good (C : ℝ) := {y : M | ∀ i, ‖U i y‖ ≤ C * valueWeight i ∧
    ‖mfderiv IM IV (U i) y‖ ≤ C * derivativeWeight i}
  have hlocal (x : M) : ∃ C : ℝ, good C ∈ 𝓝 x := by
    obtain ⟨O, hO, hx, A, B, hOB⟩ := hchart x
    obtain ⟨T, _, hchartD⟩ := eventually_norm_mfderiv_extChartAt_lt IM x
    let chart := extChartAt IM x
    have hpre : chart ⁻¹' O ∈ 𝓝 x := (continuousAt_extChartAt x).preimage_mem_nhds (hO.mem_nhds hx)
    refine ⟨max |A| (|B| * T), ?_⟩
    filter_upwards [hpre, extChartAt_source_mem_nhds (I := IM) x, hchartD] with y hy hsrc hyD
    intro i
    obtain ⟨hreg, hval, hdiff⟩ := hOB i (chart y) hy
    constructor
    · change ‖U i (chart.symm (chart y))‖ ≤ A * valueWeight i at hval
      rw [chart.left_inv hsrc] at hval
      exact hval.trans (mul_le_mul_of_nonneg_right ((le_abs_self A).trans (le_max_left _ _)) (hv i))
    · have hcalc := mvfderiv_from_chart (U i) hsrc hreg
      have htop : ‖mfderiv IM IV (U i) y‖ ≤ ‖mvfderiv IM (U i) y‖ := by
        apply (mfderiv IM IV (U i) y).opNorm_le_bound (mvfderiv IM (U i) y).opNorm_nonneg
        intro v
        rw [norm_tangentSpace_vectorSpace]
        exact (mvfderiv IM (U i) y).le_opNorm v
      have hcoord : ‖mvfderiv IM chart y‖ ≤ T := hyD.le
      calc
        _ ≤ ‖mvfderiv IM (U i) y‖ := htop
        _ ≤ ‖fderiv ℝ (U i ∘ chart.symm) (chart y)‖ * ‖mvfderiv IM chart y‖ := by
          rw [hcalc]
          exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (|B| * derivativeWeight i) * T := by
          apply mul_le_mul (hdiff.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (hd i)))
            hcoord (mvfderiv IM chart y).opNorm_nonneg (mul_nonneg (abs_nonneg _) (hd i))
        _ = (|B| * T) * derivativeWeight i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hd i)
  choose C hC using hlocal
  obtain ⟨cover, hc⟩ := finite_cover_nhds (U := fun x ↦ good (C x)) hC
  refine ⟨∑ x ∈ cover, |C x|, Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _), ?_⟩
  intro i y
  have hy : y ∈ ⋃ x ∈ cover, good (C x) := hc.symm ▸ Set.mem_univ y
  obtain ⟨x, hx, hgood⟩ := Set.mem_iUnion₂.mp hy
  have hle : C x ≤ ∑ z ∈ cover, |C z| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun z _ ↦ abs_nonneg (C z)) hx)
  exact ⟨((hgood i).1).trans (mul_le_mul_of_nonneg_right hle (hv i)),
    ((hgood i).2).trans (mul_le_mul_of_nonneg_right hle (hd i))⟩

/-- The observed grade is at least three at every block. Uniform graded
buffers for all parameter values therefore supply the complete first-order
budget, including the initial operations. -/
theorem intrinsic_budget_of_graded_chart_family {P : Type*}
    (auxiliary : Reference.Draft.Metric n M) (U : P → ℕ → M → E N)
    (weight : ℕ → P → ℕ → ℝ) (hv : ∀ p j, 0 ≤ weight 0 p j)
    (hd : ∀ p j, 0 ≤ weight 1 p j)
    (blocks : P → ℕ → Finset ℕ) (width : P → ℕ → ℝ)
    (hcover : ∀ p j, ∃ r, j ∈ blocks p r)
    (hchart : ∀ x : M, ∃ O : Set (E n), IsOpen O ∧ extChartAt IM x x ∈ O ∧
      (∀ p j, ContDiffOn ℝ ∞ (U p j ∘ (extChartAt IM x).symm) O) ∧
      (∀ k : ℕ, k ≤ 1 → ∃ C : ℝ, ∀ p r, k ≤ Convergence.Checks.observedGrade (width p r) →
        ∀ j ∈ blocks p r, ∀ z ∈ O,
          ‖iteratedFDerivWithin ℝ k (U p j ∘ (extChartAt IM x).symm) O z‖ ≤ C * weight k p j)) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p j x, ‖U p j x‖ ≤ C * weight 0 p j ∧
      ‖mfderiv IM IV (U p j) x‖ ≤ C * weight 1 p j ∧
      ∀ v : TangentSpace IM x, ‖mfderiv IM IV (U p j) x v‖ₑ ≤
        ENNReal.ofReal (C * weight 1 p j) * ‖v‖ₑ := by
  let : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨C, hC, hbudget⟩ := exists_uniform_intrinsic_chart_budget auxiliary
    (fun q : P × ℕ ↦ U q.1 q.2) (fun q ↦ weight 0 q.1 q.2) (fun q ↦ weight 1 q.1 q.2)
    (fun q ↦ hv q.1 q.2) (fun q ↦ hd q.1 q.2) (fun x ↦ by
      obtain ⟨O, hO, hx, hreg, hjet⟩ := hchart x
      obtain ⟨A, hA⟩ := hjet 0 (by decide)
      obtain ⟨B, hB⟩ := hjet 1 le_rfl
      refine ⟨O, hO, hx, A, B, ?_⟩
      rintro ⟨p, j⟩ z hz
      obtain ⟨r, hj⟩ := hcover p j
      have hOne : 1 ≤ Convergence.Checks.observedGrade (width p r) :=
        (by decide : 1 ≤ 3).trans (le_max_left _ _)
      refine ⟨((hreg p j).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp), ?_, ?_⟩
      · simpa only [norm_iteratedFDerivWithin_zero] using hA p r (Nat.zero_le _) j hj z hz
      · simpa only [iteratedFDerivWithin_of_isOpen 1 hO hz, norm_iteratedFDeriv_one] using
          hB p r hOne j hj z hz)
  refine ⟨C, hC, ?_⟩
  intro p j x
  obtain ⟨hval, hD⟩ := hbudget (p, j) x
  refine ⟨hval, hD, ?_⟩
  intro v
  apply ((mfderiv IM IV (U p j) x).le_opENorm v).trans
  apply mul_le_mul' _ le_rfl
  let price : ℝ≥0 := ⟨C * weight 1 p j, mul_nonneg hC (hd p j)⟩
  change ‖mfderiv IM IV (U p j) x‖ₑ ≤ ENNReal.ofReal (price : ℝ)
  rw [ENNReal.ofReal_coe_nnreal]
  exact ENNReal.coe_le_coe.mpr (show ‖mfderiv IM IV (U p j) x‖₊ ≤ price from hD)

#print axioms exists_uniform_intrinsic_chart_budget
#print axioms intrinsic_budget_of_graded_chart_family

end CriticalEmbedding.Endpoint
