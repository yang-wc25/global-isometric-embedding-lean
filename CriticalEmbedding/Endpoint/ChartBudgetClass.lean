import CriticalEmbedding.Endpoint.IntrinsicChartBudget
import CriticalEmbedding.Endpoint.SmallCorrectionFamily

/-!
# Pricing a fixed class of physical chart representatives

The buffers and the two local chart constants are fixed before pricing the
native smallness radius (TeX 3457–3469). The map and its two weights remain
unrestricted until after the global constant is chosen. Lines 2301–2307 and
3664–3672 give the physical weights `s * μ * t j` and `μ * t j` for an increment.
The chart bounds for those actual increments are inputs to the estimates below.
-/

noncomputable section

open Manifold Bundle Topology Set
open scoped ENNReal NNReal ContDiff

namespace CriticalEmbedding.Endpoint

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "IV" => 𝓘(ℝ, E N)

/-- Membership uses the actual coordinate representative on the fixed buffer at
every center. Weights may vanish, and the local bounds need no global supremum. -/
def HasPhysicalChartBounds (O : M → Set (E n)) (A B : M → ℝ) (f : M → E N)
    (w₀ w₁ : ℝ) : Prop :=
  0 ≤ w₀ ∧ 0 ≤ w₁ ∧ ∀ x, ∀ z ∈ O x,
    DifferentiableAt ℝ (f ∘ (extChartAt IM x).symm) z ∧
    ‖(f ∘ (extChartAt IM x).symm) z‖ ≤ A x * w₀ ∧
    ‖fderiv ℝ (f ∘ (extChartAt IM x).symm) z‖ ≤ B x * w₁

/-- A bound for every member of the class in the fixed auxiliary metric. -/
def PhysicalChartOperatorBound (auxiliary : Reference.Draft.Metric n M)
    (O : M → Set (E n)) (A B : M → ℝ) (N : ℕ) (C : ℝ) : Prop :=
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  ∀ (f : M → E N) (w₀ w₁ : ℝ), HasPhysicalChartBounds O A B f w₀ w₁ →
    ∀ x : M, ‖f x‖ ≤ C * w₀ ∧ ‖mfderiv IM 𝓘(ℝ, E N) f x‖ ≤ C * w₁ ∧
      ∀ v : TangentSpace IM x, ‖mfderiv IM 𝓘(ℝ, E N) f x v‖ₑ ≤
        ENNReal.ofReal (C * w₁) * ‖v‖ₑ

/-- Index compactness by the class of *all* eligible triples. This puts `C`
before every map, weight, operation, and later smallness parameter. -/
theorem exists_physical_chart_operator_bound [CompactSpace M]
    (auxiliary : Reference.Draft.Metric n M) (O : M → Set (E n)) (A B : M → ℝ)
    (hO : ∀ x, IsOpen (O x)) (hx : ∀ x, extChartAt IM x x ∈ O x) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ PhysicalChartOperatorBound auxiliary O A B N C := by
  let : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let ι := {p : (M → E N) × ℝ × ℝ // HasPhysicalChartBounds O A B p.1 p.2.1 p.2.2}
  obtain ⟨C, hC, hh⟩ := exists_uniform_intrinsic_chart_budget auxiliary
    (fun i : ι ↦ i.val.1) (fun i ↦ i.val.2.1) (fun i ↦ i.val.2.2)
    (fun i ↦ i.property.1) (fun i ↦ i.property.2.1)
    (fun x ↦ ⟨O x, hO x, hx x, A x, B x, fun i ↦ i.property.2.2 x⟩)
  refine ⟨C + 1, by linarith, ?_⟩
  intro f w₀ w₁ hm x
  let i : ι := ⟨(f, w₀, w₁), hm⟩
  obtain ⟨hv, hd⟩ := hh i x
  have hle : C ≤ C + 1 := by linarith
  have hval : ‖f x‖ ≤ (C + 1) * w₀ := hv.trans (mul_le_mul_of_nonneg_right hle hm.1)
  have hder : ‖mfderiv IM 𝓘(ℝ, E N) f x‖ ≤ (C + 1) * w₁ :=
    hd.trans (mul_le_mul_of_nonneg_right hle hm.2.1)
  refine ⟨hval, hder, ?_⟩
  intro v
  apply ((mfderiv IM 𝓘(ℝ, E N) f x).le_opENorm v).trans
  apply mul_le_mul' _ le_rfl
  let price : ℝ≥0 := ⟨(C + 1) * w₁, mul_nonneg (by linarith) hm.2.1⟩
  change ‖mfderiv IM 𝓘(ℝ, E N) f x‖ₑ ≤ ENNReal.ofReal (price : ℝ)
  rw [ENNReal.ofReal_coe_nnreal]
  exact ENNReal.coe_le_coe.mpr (show ‖mfderiv IM 𝓘(ℝ, E N) f x‖₊ ≤ price from hder)

/-- The cost fields consumed by `PhysicalCorrectionHistory`, valid for any finite
Euclidean target. The norm of each tangent vector is taken in `auxiliary`. -/
structure AmbientIncrementBudgets (auxiliary : Reference.Draft.Metric n M)
    (U : ℕ → M → E N) (ρ : ℝ) (derivativeCost : ℕ → ℝ≥0) (valueCost : ℕ → ℝ) : Prop where
  valueNonneg : ∀ j, 0 ≤ valueCost j
  derivativeSummable : Summable (fun j ↦ (derivativeCost j : ℝ))
  valueSummable : Summable valueCost
  derivativeBudget : (∑' j, (derivativeCost j : ℝ)) ≤ ρ
  valueBudget : (∑' j, valueCost j) ≤ ρ
  valueStep : ∀ j x, ‖U j x‖ ≤ valueCost j
  derivativeStep :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    ∀ j x (v : TangentSpace IM x), ‖mfderiv IM IV (U j) x v‖ₑ ≤ (derivativeCost j : ℝ≥0∞) * ‖v‖ₑ

/-- Charge the derivative and the value at their different physical scales.
Both resulting cost sequences are summable with total at most the same allowance. -/
theorem ambient_budgets_of_physical_chart_weights (auxiliary : Reference.Draft.Metric n M)
    {O : M → Set (E n)} {A B : M → ℝ} {C r ρ s μ : ℝ} (hC : 0 ≤ C)
    (hh : PhysicalChartOperatorBound auxiliary O A B N C) (hr : 0 ≤ r) (hprice : C * r ≤ ρ)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (t : ℕ → ℝ) (ht : ∀ j, 0 ≤ t j) (hsum : Summable t) (hquota : ∑' j, t j ≤ r)
    (U : ℕ → M → E N) (hU : ∀ j, HasPhysicalChartBounds O A B (U j) ((s * μ) * t j) (μ * t j)) :
    AmbientIncrementBudgets auxiliary U ρ
      (fun j ↦ (C * μ * t j).toNNReal) (fun j ↦ C * (s * μ) * t j) := by
  let : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let derivativeCost := fun j ↦ (C * μ * t j).toNNReal
  let valueCost := fun j ↦ C * (s * μ) * t j
  have hD (j : ℕ) : (derivativeCost j : ℝ) = C * μ * t j :=
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg hC hμ) (ht j))
  have hds : Summable (fun j ↦ (derivativeCost j : ℝ)) := by
    simpa only [hD] using hsum.mul_left (C * μ)
  have hvs : Summable valueCost := hsum.mul_left (C * (s * μ))
  have hDfee : (∑' j, (derivativeCost j : ℝ)) ≤ (C * r) * μ := calc
    _ = (C * μ) * ∑' j, t j := by simp only [hD, hsum.tsum_mul_left]
    _ ≤ (C * μ) * r := mul_le_mul_of_nonneg_left hquota (mul_nonneg hC hμ)
    _ = _ := by ring
  have hVfee : (∑' j, valueCost j) ≤ (C * r) * (s * μ) := calc
    _ = (C * (s * μ)) * ∑' j, t j := hsum.tsum_mul_left _
    _ ≤ (C * (s * μ)) * r := mul_le_mul_of_nonneg_left hquota (mul_nonneg hC (mul_nonneg hs hμ))
    _ = _ := by ring
  obtain ⟨hdb, hvb⟩ := physical_cost_sums_of_native_bounds derivativeCost valueCost
    hC hC hr hμ hs₁ hμ₁ hprice hprice hDfee hVfee
  refine ⟨fun j ↦ mul_nonneg (mul_nonneg hC (mul_nonneg hs hμ)) (ht j), hds, hvs, hdb, hvb, ?_, ?_⟩
  · intro j x
    simpa only [mul_assoc] using (hh _ _ _ (hU j) x).1
  · intro j x v
    change _ ≤ ENNReal.ofReal (C * μ * t j) * ‖v‖ₑ
    simpa only [mul_assoc] using (hh _ _ _ (hU j) x).2.2 v

/-- A disjoint exhaustive assignment of operations preserves the actual total
weight. The series estimate retains the smallness of the total block quota. -/
theorem tsum_le_of_finite_block_quotas (t quota : ℕ → ℝ) (blocks : ℕ → Finset ℕ)
    (ht : 0 ≤ t) (hq : Summable quota) (hcover : ∀ j, ∃! r, j ∈ blocks r)
    (hblock : ∀ r, ∑ j ∈ blocks r, t j ≤ quota r) :
    Summable t ∧ (∑' j, t j) ≤ ∑' r, quota r := by
  have hsum := Convergence.Checks.summable_of_block_quotas t quota blocks ht hq hcover hblock
  let sets := fun r ↦ (blocks r : Set ℕ)
  let e := Set.sigmaEquiv sets hcover
  have hσ : Summable (fun p : Σ r, sets r ↦ t (e p)) := e.summable_iff.mpr hsum
  have hg := ((summable_partition ht (s := sets) hcover).mp hsum).2
  have hfee (r : ℕ) : (∑' j : sets r, t j) ≤ quota r := by
    change (∑' j : ↥(blocks r), t j) ≤ quota r
    simpa [tsum_fintype, Finset.sum_attach] using hblock r
  refine ⟨hsum, ?_⟩
  calc
    (∑' j, t j) = ∑' p, t (e p) := (e.tsum_eq t).symm
    _ = ∑' r, ∑' j : sets r, t j := hσ.tsum_sigma
    _ ≤ ∑' r, quota r := hg.tsum_le_tsum hfee hq

/-- The class determines `C`, and a prescribed ambient allowance determines the
positive native allowance. Both choices precede the scales, weights, and maps.
The producer pays its actual finite blocks from one summable quota. -/
theorem exists_chart_budget_before_corrections [CompactSpace M]
    (auxiliary : Reference.Draft.Metric n M) (O : M → Set (E n)) (A B : M → ℝ)
    (hO : ∀ x, IsOpen (O x)) (hx : ∀ x, extChartAt IM x x ∈ O x) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ PhysicalChartOperatorBound auxiliary O A B N C ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ r : ℝ, 0 < r ∧ C * r ≤ ρ ∧
        ∀ (s μ : ℝ), 0 ≤ s → s ≤ 1 → 0 ≤ μ → μ ≤ 1 →
        ∀ (t quota : ℕ → ℝ) (blocks : ℕ → Finset ℕ), 0 ≤ t → Summable quota →
          (∑' k, quota k) ≤ r → (∀ j, ∃! k, j ∈ blocks k) →
          (∀ k, ∑ j ∈ blocks k, t j ≤ quota k) →
        ∀ U : ℕ → M → E N,
          (∀ j, HasPhysicalChartBounds O A B (U j) ((s * μ) * t j) (μ * t j)) →
          AmbientIncrementBudgets auxiliary U ρ
            (fun j ↦ (C * μ * t j).toNNReal) (fun j ↦ C * (s * μ) * t j) := by
  obtain ⟨C, hC, hop⟩ := exists_physical_chart_operator_bound auxiliary O A B hO hx N
  refine ⟨C, hC, hop, ?_⟩
  intro ρ hρ
  have hprice : C * (ρ / C) = ρ := by field_simp
  refine ⟨ρ / C, div_pos hρ hC, hprice.le, ?_⟩
  intro s μ hs hs₁ hμ hμ₁ t quota blocks ht hq hquota hcover hblock U hU
  obtain ⟨hsum, hle⟩ := tsum_le_of_finite_block_quotas t quota blocks ht hq hcover hblock
  exact ambient_budgets_of_physical_chart_weights auxiliary hC.le hop (div_pos hρ hC).le
    hprice.le hs hs₁ hμ hμ₁ t ht hsum (hle.trans hquota) U hU

#print axioms exists_physical_chart_operator_bound
#print axioms ambient_budgets_of_physical_chart_weights
#print axioms tsum_le_of_finite_block_quotas
#print axioms exists_chart_budget_before_corrections

end CriticalEmbedding.Endpoint
