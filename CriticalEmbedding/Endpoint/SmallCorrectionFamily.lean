import CriticalEmbedding.Endpoint.DerivativeSeries
import CriticalEmbedding.Endpoint.ReferenceInstallationBridge

/-!
# Choosing the height budget before installing the correction sequence

In manuscript lines 3457–3469 the two height reserves and low-order comparison
constants have been priced when the radius is chosen. The initial physical map,
its error, and the positive scales can then depend on the chosen radius. Lines
2301–2307 and 3664–3676 use the physical increments produced by this installation.

Here the family is indexed by an **ambient** allowance for the sums of the actual
derivative and value costs. Native comparison constants and the factors `μ` and
`s*μ` must be included when producing those costs. The spatial scale is already
accounted for by the physical value bounds. The independent prescribed metric and
the auxiliary metric defining the derivative norm are fixed for the whole family.
-/

noncomputable section

open Filter Manifold Bundle Topology
open scoped ENNReal NNReal ContDiff

namespace CriticalEmbedding.Endpoint

universe u

variable {n a : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "V" => E (criticalDim n)
local notation "IV" => 𝓘(ℝ, V)

/-- A single installed history at a selected physical allowance. Its fields only
concern finite iterates, their ambient increments, and summable scalar budgets. -/
structure PhysicalCorrectionHistory (g auxiliary : Reference.Draft.Metric n M) (ρ : ℝ) where
  F : ℕ → M → V
  U : ℕ → M → V
  step : ∀ j x, F (j + 1) x = F j x + U j x
  smoothStart : ContMDiff IM IV ∞ (F 0)
  t : ℕ → ℝ
  quota : ℕ → ℝ
  blocks : ℕ → Finset ℕ
  widthExponent : ℕ → ℝ
  widthZero : widthExponent 0 = 1 / 32768
  widthNext : ∀ r, widthExponent (r + 1) = (129 / 130 : ℝ) * widthExponent r
  tNonneg : 0 ≤ t
  quotaSummable : Summable quota
  cover : ∀ j, ∃! r, j ∈ blocks r
  blockCost : ∀ r, ∑ j ∈ blocks r, t j ≤ quota r
  graded : ∀ x : M, ∃ O : Set (E n),
    IsOpen O ∧ extChartAt IM x x ∈ O ∧
    (∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) O) ∧
    (∀ k : ℕ, ∃ C : ℝ, ∀ r, k ≤ Convergence.Checks.observedGrade (widthExponent r) →
      ∀ j ∈ blocks r, ∀ y ∈ O,
      ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt IM x).symm) O y‖ ≤ C * t j)
  μ : ℝ
  μpos : 0 < μ
  h : ℕ → ℝ
  amplitudePositive : 0 < h 0
  amplitudeSmall : h 0 < 1
  amplitudeNext : ∀ j, h (j + 1) = (h j) ^ (65 / 32 : ℝ)
  originalResidual : ∀ x : M, ∃ e : Module.Basis (Fin n) ℝ (TangentSpace IM x),
    ∀ i k, ∃ C : ℝ, ∀ᶠ j in atTop,
      ‖Installation.originalResidual g (F j) x (e i) (e k)‖ ≤ (μ ^ 2 * h j) * C
  derivativeCost : ℕ → ℝ≥0
  valueCost : ℕ → ℝ
  valueNonneg : ∀ j, 0 ≤ valueCost j
  derivativeSummable : Summable (fun j ↦ (derivativeCost j : ℝ))
  valueSummable : Summable valueCost
  derivativeBudget : (∑' j, (derivativeCost j : ℝ)) ≤ ρ
  valueBudget : (∑' j, valueCost j) ≤ ρ
  valueStep : ∀ j x, ‖U j x‖ ≤ valueCost j
  derivativeStep :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    ∀ j x (v : TangentSpace IM x),
      ‖mfderiv IM IV (U j) x v‖ₑ ≤ (derivativeCost j : ℝ≥0∞) * ‖v‖ₑ

/-- Reserve the two constants before asking for an installation. In particular a
different positive radius can produce a different initial map and error. -/
def SmallCorrectionFamily (g auxiliary : Reference.Draft.Metric n M)
    (project : V →L[ℝ] E a) (cb db : ℝ) : Prop :=
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  ∀ ρ : ℝ, 0 < ρ → ∃ D : PhysicalCorrectionHistory g auxiliary ρ,
    Reference.Draft.heightMargins (fun x ↦ project (D.F 0 x))
      (fun x y ↦ (riemannianEDist IM x y).toReal) cb db

/-- Explicit choice valid also for a zero projection or a source with at most one component. -/
theorem exists_projected_height_allowance {C cb db : ℝ} (hC : 0 ≤ C)
    (hc : 0 < cb) (hd : 0 < db) :
    ∃ ρ : ℝ, 0 < ρ ∧ C * ρ < cb ∧ 2 * (C * ρ) < db := by
  let ρ := min cb (db / 2) / (C + 1)
  have hden : 0 < C + 1 := by linarith
  have hρ : 0 < ρ := div_pos (lt_min hc (by linarith)) hden
  have hmul : (C + 1) * ρ = min cb (db / 2) := by
    dsimp [ρ]
    field_simp
  have hlt : C * ρ < min cb (db / 2) :=
    (mul_lt_mul_of_pos_right (show C < C + 1 by linarith) hρ).trans_eq hmul
  exact ⟨ρ, hρ, hlt.trans_le (min_le_left _ _),
    by linarith [hlt.trans_le (min_le_right cb (db / 2))]⟩

/-- Convert the two native allowances on lines 2301–2307 and 3457–3463 into
the two ambient sums used in `PhysicalCorrectionHistory`. The comparison constants
and native radius can be priced first. Every later `s, μ ∈ (0,1]` obeys that price. -/
theorem physical_cost_sums_of_native_bounds
    (derivativeCost : ℕ → ℝ≥0) (valueCost : ℕ → ℝ) {C₁ C₀ r ρ s μ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀) (hr : 0 ≤ r) (hμ : 0 ≤ μ)
    (hs₁ : s ≤ 1) (hμ₁ : μ ≤ 1) (hDprice : C₁ * r ≤ ρ) (hVprice : C₀ * r ≤ ρ)
    (hD : (∑' j, (derivativeCost j : ℝ)) ≤ (C₁ * r) * μ)
    (hV : (∑' j, valueCost j) ≤ (C₀ * r) * (s * μ)) :
    (∑' j, (derivativeCost j : ℝ)) ≤ ρ ∧ (∑' j, valueCost j) ≤ ρ := by
  have hsμ : s * μ ≤ 1 :=
    (show s * μ ≤ μ by simpa using mul_le_mul_of_nonneg_right hs₁ hμ).trans hμ₁
  exact ⟨hD.trans ((mul_le_of_le_one_right (mul_nonneg hC₁ hr) hμ₁).trans hDprice),
    hV.trans ((mul_le_of_le_one_right (mul_nonneg hC₀ hr) hsμ).trans hVprice)⟩

variable [CompactSpace M] [T2Space M]

/-- Final application for one history and its own installed height reserve. -/
theorem PhysicalCorrectionHistory.embedding {g auxiliary : Reference.Draft.Metric n M} {ρ : ℝ}
    (D : PhysicalCorrectionHistory g auxiliary ρ) (project : V →L[ℝ] E a) {cb db : ℝ}
    (hL : ‖project‖ * ρ < cb) (hη : 2 * (‖project‖ * ρ) < db) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    Reference.Draft.heightMargins (fun x ↦ project (D.F 0 x))
        (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
      let P := fun x ↦ D.F 0 x + ∑' j, D.U j x
      ContMDiff IM IV ∞ P ∧ IsEmbedding P ∧
        (∀ x : M, Function.Injective (mfderiv IM IV P x)) ∧
        GlobalEmbedding.Paper.inducedMetric (I := IM) P = fun x ↦ (g.inner x).toLinearMap₁₂ := by
  let : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro hb
  exact physicalSeries_embedding_of_derivative_budgets g auxiliary D.F D.U D.step D.smoothStart
    D.t D.quota D.blocks D.widthExponent D.widthZero D.widthNext D.tNonneg D.quotaSummable
    D.cover D.blockCost D.graded D.μ D.μpos D.h D.amplitudePositive D.amplitudeSmall
    D.amplitudeNext D.originalResidual project D.derivativeCost D.valueCost D.valueNonneg
    D.derivativeSummable D.valueSummable (mul_le_mul_of_nonneg_left D.derivativeBudget (norm_nonneg _))
    (mul_le_mul_of_nonneg_left D.valueBudget (norm_nonneg _)) D.valueStep hb hL hη D.derivativeStep

/-- Select the allowance first and the physical history second. The result retains
that particular history and identifies its explicit sum all the way to the original metric. -/
theorem exists_small_correction_history_with_embedding
    (g auxiliary : Reference.Draft.Metric n M) (project : V →L[ℝ] E a)
    {cb db : ℝ} (hc : 0 < cb) (hd : 0 < db)
    (family : SmallCorrectionFamily g auxiliary project cb db) :
    ∃ ρ : ℝ, 0 < ρ ∧ ‖project‖ * ρ < cb ∧ 2 * (‖project‖ * ρ) < db ∧
      ∃ D : PhysicalCorrectionHistory g auxiliary ρ,
        let P := fun x ↦ D.F 0 x + ∑' j, D.U j x
        ContMDiff IM IV ∞ P ∧ IsEmbedding P ∧
          (∀ x : M, Function.Injective (mfderiv IM IV P x)) ∧
          GlobalEmbedding.Paper.inducedMetric (I := IM) P = fun x ↦ (g.inner x).toLinearMap₁₂ := by
  let : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, hL, hη⟩ := exists_projected_height_allowance (norm_nonneg project) hc hd
  obtain ⟨D, hb⟩ := family ρ hρ
  refine ⟨ρ, hρ, hL, hη, D, ?_⟩
  exact D.embedding project hL hη hb

/-- The existence statement at the prescribed critical dimension for a family
already produced at this source and metric. -/
theorem exists_embedding_of_small_correction_family
    (g auxiliary : Reference.Draft.Metric n M) (project : V →L[ℝ] E a)
    {cb db : ℝ} (hc : 0 < cb) (hd : 0 < db)
    (family : SmallCorrectionFamily g auxiliary project cb db) :
    ∃ P : M → V, ContMDiff IM IV ∞ P ∧ IsEmbedding P ∧
      (∀ x : M, Function.Injective (mfderiv IM IV P x)) ∧
      GlobalEmbedding.Paper.inducedMetric (I := IM) P = fun x ↦ (g.inner x).toLinearMap₁₂ := by
  obtain ⟨_, _, _, _, D, hD⟩ :=
    exists_small_correction_history_with_embedding g auxiliary project hc hd family
  exact ⟨fun x ↦ D.F 0 x + ∑' j, D.U j x, hD⟩

/-- The finite installation used for one correction history. Only its raw projected
height is fixed. Its *entire* final map is the first iterate of the correction. -/
structure FiniteInstallationTo (auxiliary : Reference.Draft.Metric n M) (b : M → E a)
    (project : V →L[ℝ] E a) (start : M → V) (L η : ℝ) where
  K : ℕ
  F : ℕ → M → V
  U : ℕ → M → V
  lip : ℕ → ℝ≥0
  value : ℕ → ℝ
  rawHeight : ∀ x, project (F 0 x) = b x
  installed : F K = start
  step : ∀ j < K, ∀ x, F (j + 1) x = F j x + U j x
  regular : ∀ j < K, ContMDiff IM 𝓘(ℝ, E a) 1 (fun x ↦ project (U j x))
  derivativeBound :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    ∀ j < K, ∀ x, ‖mfderiv IM 𝓘(ℝ, E a) (fun y ↦ project (U j y)) x‖ ≤ (lip j : ℝ)
  valueBound : ∀ j < K, ∀ x, ‖project (U j x)‖ ≤ value j
  derivativeBudget : (∑ j ∈ Finset.range K, (lip j : ℝ)) ≤ L
  valueBudget : (∑ j ∈ Finset.range K, value j) ≤ η

/-- Price the raw map and choose the allowance *before* requesting either the
finite installation or the correction. The producer need only deliver a history at
this one allowance. Both statements about its endpoint refer to the literal same map. -/
theorem exists_raw_reserves_for_correction
    (g auxiliary : Reference.Draft.Metric n M) (b : M → E a) (project : V →L[ℝ] E a)
    (hs : ContMDiff IM 𝓘(ℝ, E a) 1 b) (hi : Function.Injective b)
    (hd : ∀ x : M, Function.Injective (mfderiv IM 𝓘(ℝ, E a) b x)) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    ∃ cb db ρ : ℝ, Reference.Draft.heightMargins b (fun x y ↦ (riemannianEDist IM x y).toReal) cb db ∧
      0 < ρ ∧ ‖project‖ * ρ < cb / 2 ∧ 2 * (‖project‖ * ρ) < db / 2 ∧
      ∀ D : PhysicalCorrectionHistory g auxiliary ρ,
        FiniteInstallationTo auxiliary b project (D.F 0) (cb / 2) (db / 4) →
          let P := fun x ↦ D.F 0 x + ∑' j, D.U j x
          ContMDiff IM IV ∞ P ∧ IsEmbedding P ∧
            (∀ x : M, Function.Injective (mfderiv IM IV P x)) ∧
            GlobalEmbedding.Paper.inducedMetric (I := IM) P = fun x ↦ (g.inner x).toLinearMap₁₂ := by
  let : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨cb, db, hb, reserve⟩ :=
    exists_heightMargins_before_finite_installation auxiliary b hs hi hd
  obtain ⟨ρ, hρ, hL, hη⟩ := exists_projected_height_allowance (norm_nonneg project)
    (show 0 < cb / 2 by linarith [hb.1]) (show 0 < db / 2 by linarith [hb.2.1])
  refine ⟨cb, db, ρ, hb, hρ, hL, hη, ?_⟩
  intro D I
  apply D.embedding project hL hη
  have hm := reserve (criticalDim n) I.K project I.F I.U I.lip I.value (cb / 2) (db / 4)
    I.rawHeight I.step I.regular I.derivativeBound I.valueBound I.derivativeBudget I.valueBudget
    (by linarith [hb.1]) (by linarith [hb.2.1])
  simpa only [I.installed, show cb - cb / 2 = cb / 2 by ring,
    show db - 2 * (db / 4) = db / 2 by ring] using hm

#print axioms physical_cost_sums_of_native_bounds
#print axioms exists_projected_height_allowance
#print axioms PhysicalCorrectionHistory.embedding
#print axioms exists_small_correction_history_with_embedding
#print axioms exists_embedding_of_small_correction_family
#print axioms exists_raw_reserves_for_correction

end CriticalEmbedding.Endpoint
