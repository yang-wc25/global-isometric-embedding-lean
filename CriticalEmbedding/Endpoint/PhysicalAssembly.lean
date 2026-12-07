import CriticalEmbedding.Convergence.FullTensorTransfer
import CriticalEmbedding.Convergence.MetricHistory
import CriticalEmbedding.Convergence.PhysicalResidualBounds
import CriticalEmbedding.Endpoint.ChartBudgetClass
import CriticalEmbedding.Endpoint.ChartBuffer
import CriticalEmbedding.Endpoint.ScheduledSeries
import CriticalEmbedding.Reference.CriticalSeed

/-!
# From the attained physical operations to the critical-dimensional endpoint

The output of L03 is a bound on the whole outgoing original-metric tensor.
At a fixed point its observing material chart may change at every operation.
The finite atlas controls evaluation on any fixed pair of tangent vectors.
Only the block entrance pays the remaining power of the amplitude.

The resulting estimates construct the existing physical correction history
from its actual maps, native jets and measured block entrances. The last
theorem uses the projected height of the critical reference itself and
deducts the two finite installation costs before charging this history.
-/

noncomputable section

open Bundle Manifold Filter Topology Set GlobalEmbedding.Offline
open scoped ContDiff BigOperators ENNReal NNReal

namespace CriticalEmbedding.Endpoint

open Convergence.Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) assemblyChartFormSeminorm
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    SeminormedAddCommGroup (ChartForm Y) :=
  inferInstanceAs (SeminormedAddCommGroup (Y →L[ℝ] (Y →L[ℝ] ℝ)))

universe u v

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "V" => E (criticalDim n)
local notation "IV" => 𝓘(ℝ, V)

/-- Order zero of the full L03 contraction, with the comparison velocity
inserted into the original unsmoothed position. The first derivatives of
the two physical displacements suffice for this particular order. -/
theorem outgoing_history_tensor_of_comparison
    (g : Reference.Draft.Metric n M) (F Fbar Werr velocity : M → V)
    (hF : ContMDiff IM IV ∞ F) (hFbar : ContMDiff IM IV ∞ Fbar)
    (hWerr : ContMDiff IM IV ∞ Werr) (hV : ContMDiff IM IV ∞ velocity)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (D Dbar : Correction.Phase1.SymmetricTensorSection (I := IM) (M := M))
    (hDbar : ContMDiff IM ((𝓘(ℝ, E n)).prod 𝓘(ℝ, ChartForm (E n))) ∞
      (fun x ↦ TotalSpace.mk' (ChartForm (E n)) x (continuousTensorSection Dbar.val x)))
    {μ h a b ε C R A B : ℝ} (hμ : μ ≠ 0) (hh : 0 < h) (hh1 : h ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 1) (hwidth : a / b ≤ h ^ ε)
    (hε : 0 ≤ ε) (m : ℕ) (hgrade : 4.88 ≤ ε * (m : ℝ))
    (hdiff : F - Fbar = μ • Werr)
    (hdef : ∀ z ∈ e.target, (μ ^ 2)⁻¹ • Installation.originalResidual g F (e.symm z) =
      h • D.val (e.symm z))
    (z : E n) (hz : z ∈ e.target) (hC : 0 ≤ C) (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hmoment : ‖chartTensorField e (D.val - Dbar.val) z‖ ≤ C * h ^ (ε * (m : ℝ)))
    (hcomparison : ‖chartTensorField e
      (Correction.Phase1.comparisonResidual (I := IM) h μ Dbar Fbar velocity) z‖ ≤
        R * h ^ (2 + 1 / 8 : ℝ))
    (hdisplacement : ‖iteratedFDeriv ℝ 1 (Werr ∘ (e.symm : E n → M)) z‖ ≤
      A * b ^ 2 * h ^ (ε * ((m + 2 : ℕ) : ℝ)))
    (hvelocity : ‖iteratedFDeriv ℝ 1 (velocity ∘ (e.symm : E n → M)) z‖ ≤
      B * h ^ (2 / 5 : ℝ)) :
    ‖Convergence.chartHistoryTensor g μ (F + μ • velocity) e z‖ ≤
      (C + R + 2 * (2 : ℝ) ^ m * A * B) * h ^ (65 / 32 + 1 / 64 : ℝ) := by
  have ht := Convergence.actual_transfer_full_tensor_contraction e he g F Fbar Werr velocity
    hF hFbar hWerr hV h μ hμ hdiff D Dbar hDbar hdef z hz m 0 (Nat.zero_le _)
    hh hh1 ha hb hb1 hwidth hε hgrade hC hR hA hB
    (by simpa only [pow_zero, one_mul, mul_one, Nat.sub_zero, norm_iteratedFDeriv_zero]
        using hmoment)
    (by simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hcomparison)
    (fun j hj ↦ by
      obtain rfl := Nat.eq_zero_of_le_zero hj
      simpa only [pow_zero, one_mul, mul_one, Nat.sub_zero] using hdisplacement)
    (fun j hj ↦ by
      obtain rfl := Nat.eq_zero_of_le_zero hj
      simpa only [pow_zero, one_mul] using hvelocity)
  have hcoord : chartTensorField e (fun x ↦ (μ ^ 2)⁻¹ •
        Installation.originalResidual g (F + μ • velocity) x) =
      Convergence.chartHistoryTensor g μ (F + μ • velocity) e :=
    chartTensorField_smul e _ _
  simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, hcoord] using ht

/-- One chart prices evaluation on a fixed pair. The price depends on
preimages of these two vectors under the actual inverse-chart derivative,
and applies to every tensor, regardless of its regularity. -/
theorem exists_chart_tensor_pair_price
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (x : M) (hx : x ∈ e.source) (v w : TangentSpace IM x) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ H : ∀ y : M, LinearMap.BilinForm ℝ (TangentSpace IM y),
      ‖H x v w‖ ≤ D * ‖chartTensorField e H (e x)‖ := by
  have hpre : ∀ p q : TangentSpace IM (e.symm (e x)),
      ∃ D : ℝ, 0 ≤ D ∧ ∀ H : ∀ y : M, LinearMap.BilinForm ℝ (TangentSpace IM y),
        ‖H (e.symm (e x)) p q‖ ≤ D * ‖chartTensorField e H (e x)‖ := by
    intro p q
    have hsur := Convergence.inverseChartTangent_surjective e he (e.map_source hx)
    obtain ⟨a, rfl⟩ := hsur p
    obtain ⟨b, rfl⟩ := hsur q
    refine ⟨‖a‖ * ‖b‖, mul_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
    intro H
    let L := chartTensorField e H (e x)
    change ‖L a b‖ ≤ ‖a‖ * ‖b‖ * ‖L‖
    calc
      _ ≤ ‖L a‖ * ‖b‖ := (L a).le_opNorm b
      _ ≤ (‖L‖ * ‖a‖) * ‖b‖ := mul_le_mul_of_nonneg_right (L.le_opNorm a) (norm_nonneg _)
      _ = _ := by ring
  rw [e.left_inv hx] at hpre
  exact hpre v w

/-- Simultaneously price every chart in the finite material atlas at this
point. Charts omitting the point incur zero cost. No invertibility or norm
bound for a global tangent frame is required. -/
theorem exists_finite_atlas_tensor_pair_price {ι : Type v} [Finite ι]
    (atlas : ι → OpenPartialHomeomorph M (E n))
    (hatlas : ∀ i, atlas i ∈ IsManifold.maximalAtlas IM ∞ M)
    (x : M) (v w : TangentSpace IM x) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i, x ∈ (atlas i).source →
      ∀ H : ∀ y : M, LinearMap.BilinForm ℝ (TangentSpace IM y),
        ‖H x v w‖ ≤ D * ‖chartTensorField (atlas i) H (atlas i x)‖ := by
  classical
  letI := Fintype.ofFinite ι
  have hlocal (i : ι) : ∃ D : ℝ, 0 ≤ D ∧ (x ∈ (atlas i).source →
      ∀ H : ∀ y : M, LinearMap.BilinForm ℝ (TangentSpace IM y),
        ‖H x v w‖ ≤ D * ‖chartTensorField (atlas i) H (atlas i x)‖) := by
    by_cases hx : x ∈ (atlas i).source
    · obtain ⟨D, hD, h⟩ := exists_chart_tensor_pair_price (atlas i) (hatlas i) x hx v w
      exact ⟨D, hD, fun _ ↦ h⟩
    · exact ⟨0, le_rfl, fun h ↦ (hx h).elim⟩
  choose D hD hprice using hlocal
  refine ⟨∑ i, D i, Finset.sum_nonneg (fun i _ ↦ hD i), ?_⟩
  intro i hx H
  exact (hprice i hx H).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k _ ↦ hD k) (Finset.mem_univ i)) (norm_nonneg _))

/-- Shrink the block admission cap once for both the geometric movement sum
and the residual constant of this block. The cap can be chosen before the
entrance amplitude or the length of the attained block is known. -/
theorem exists_joint_transfer_entry_cap (C A : ℝ) {quota : ℝ} (hq : 0 < quota) :
    ∃ cap : ℝ, 0 < cap ∧ cap < 1 ∧ ∀ x : ℝ, 0 < x → x ≤ cap →
      C * x ^ (1 / 3 : ℝ) / (1 - x ^ ((1 / 3 : ℝ) * (65 / 32 - 1))) ≤ quota ∧
      A * x ^ (1 / 64 : ℝ) ≤ 1 := by
  obtain ⟨t, ht, ht1, hmove⟩ := Convergence.exists_block_budget_threshold C hq
  have hlim : Tendsto (fun x : ℝ ↦ A * x ^ (1 / 64 : ℝ)) (𝓝 0) (𝓝 0) := by
    have hp := (tendsto_id (x := (𝓝 (0 : ℝ)))).rpow_const_nhds_zero
      (p := (1 / 64 : ℝ)) (by norm_num)
    simpa only [id_eq, mul_zero] using hp.const_mul A
  obtain ⟨b, hb, hball⟩ := Metric.mem_nhds_iff.mp (hlim.eventually_lt_const zero_lt_one)
  refine ⟨min t (b / 2), lt_min ht (by positivity), (min_le_left ..).trans_lt ht1, ?_⟩
  intro x hx hcap
  refine ⟨hmove x hx (hcap.trans (min_le_left ..)), ?_⟩
  have small : x < b := (hcap.trans (min_le_right ..)).trans_lt (by linarith only [hb])
  have member : x ∈ Metric.ball (0 : ℝ) b := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx] using small
  exact (hball member).le

/-- An outgoing estimate on the updated original metric, in any one of the
attained charts at this observation. Its chart index can depend on the
operation and point. The scalar constant is the one priced for that block. -/
def OutgoingAtlasTransfer {ι : Type v}
    (g : Reference.Draft.Metric n M) (F : ℕ → M → V)
    (atlas : ι → OpenPartialHomeomorph M (E n)) (entry : ℕ → ℕ)
    (μ : ℝ) (h A : ℕ → ℝ) : Prop :=
  ∀ x : M, ∀ᶠ j in atTop, ∃ i, x ∈ (atlas i).source ∧
    ‖Convergence.chartHistoryTensor g μ (F (j + 1)) (atlas i) (atlas i x)‖ ≤
      A (stageIndex entry j) * h j ^ (65 / 32 + 1 / 64 : ℝ)

/-- A block's residual charge decreases from its entrance throughout the
block, including its last step, whose successor can begin the next block. -/
theorem transfer_charge_le_at_entry
    (entry : ℕ → ℕ) (hz : entry 0 = 0) (h A : ℕ → ℝ)
    (h0 : 0 < h 0) (h1 : h 0 < 1) (hnext : ∀ j, h (j + 1) = h j ^ (65 / 32 : ℝ))
    (hA : ∀ r, 0 ≤ A r) (paid : ∀ r, A r * h (entry r) ^ (1 / 64 : ℝ) ≤ 1)
    (j : ℕ) : A (stageIndex entry j) * h j ^ (1 / 64 : ℝ) ≤ 1 := by
  let r := stageIndex entry j
  have hle : entry r ≤ j := stageIndex_entered entry hz j
  have horder : h j ≤ h (entry r) := by
    rw [Convergence.amplitude_closed_form h h0 hnext j,
      Convergence.amplitude_closed_form h h0 hnext (entry r)]
    exact Real.rpow_le_rpow_of_exponent_ge h0 h1.le
      (pow_le_pow_right₀ (by norm_num) hle)
  have hpos : 0 < h j := by
    rw [Convergence.amplitude_closed_form h h0 hnext j]
    exact Real.rpow_pos_of_pos h0 _
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le horder (by norm_num)) (hA r)).trans
    (paid r)

/-- L03 on the attained successor in a changing material chart implies the
basis-slot estimates required by the physical-series endpoint. The basis is
chosen only at the point; its vectors stay fixed as the operation varies. -/
theorem originalResidual_basis_of_outgoing_atlas {ι : Type v} [Finite ι]
    (g : Reference.Draft.Metric n M) (F : ℕ → M → V)
    (atlas : ι → OpenPartialHomeomorph M (E n))
    (hatlas : ∀ i, atlas i ∈ IsManifold.maximalAtlas IM ∞ M)
    (entry : ℕ → ℕ) (hz : entry 0 = 0) (μ : ℝ) (hμ : 0 < μ) (h A : ℕ → ℝ)
    (h0 : 0 < h 0) (h1 : h 0 < 1) (hnext : ∀ j, h (j + 1) = h j ^ (65 / 32 : ℝ))
    (hA : ∀ r, 0 ≤ A r) (paid : ∀ r, A r * h (entry r) ^ (1 / 64 : ℝ) ≤ 1)
    (hout : OutgoingAtlasTransfer g F atlas entry μ h A) :
    ∀ x : M, ∃ basis : Module.Basis (Fin n) ℝ (TangentSpace IM x),
      ∀ k l, ∃ D : ℝ, ∀ᶠ j in atTop,
        ‖Installation.originalResidual g (F j) x (basis k) (basis l)‖ ≤ (μ ^ 2 * h j) * D := by
  intro x
  let basis := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map (tangentSpaceCastModel IM x).symm.toLinearEquiv
  refine ⟨basis, ?_⟩
  intro k l
  obtain ⟨D, hD, hcost⟩ := exists_finite_atlas_tensor_pair_price atlas hatlas x (basis k) (basis l)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hout x)
  refine ⟨D, eventually_atTop.2 ⟨K + 1, ?_⟩⟩
  rintro (_ | j) hj
  · omega
  · obtain ⟨i, hx, hraw⟩ := hK j (by omega)
    let T := Installation.originalResidual g (F (j + 1))
    let H := (μ ^ 2)⁻¹ • T
    let R := T x (basis k) (basis l)
    have hcoord : chartTensorField (atlas i) H =
        Convergence.chartHistoryTensor g μ (F (j + 1)) (atlas i) := chartTensorField_smul _ _ _
    have slot := hcost i hx H
    rw [hcoord] at slot
    change ‖(μ ^ 2)⁻¹ * R‖ ≤ _ at slot
    have hμsq : 0 < μ ^ 2 := pow_pos hμ _
    have hp : 0 < h j := by
      rw [Convergence.amplitude_closed_form h h0 hnext j]
      exact Real.rpow_pos_of_pos h0 _
    let r := stageIndex entry j
    have hfee := transfer_charge_le_at_entry entry hz h A h0 h1 hnext hA paid j
    calc
      ‖R‖ = μ ^ 2 * ‖(μ ^ 2)⁻¹ * R‖ := by
        rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hμsq.le), ← mul_assoc,
          mul_inv_cancel₀ hμsq.ne', one_mul]
      _ ≤ μ ^ 2 * (D * (A r * h j ^ (65 / 32 + 1 / 64 : ℝ))) :=
        mul_le_mul_of_nonneg_left (slot.trans (mul_le_mul_of_nonneg_left hraw hD)) hμsq.le
      _ = (μ ^ 2 * h (j + 1)) * (D * (A r * h j ^ (1 / 64 : ℝ))) := by
        rw [hnext, Real.rpow_add hp]
        ring
      _ ≤ (μ ^ 2 * h (j + 1)) * D := by
        have hinner : D * (A r * h j ^ (1 / 64 : ℝ)) ≤ D := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hfee hD
        apply mul_le_mul_of_nonneg_left hinner
        rw [hnext]
        exact mul_nonneg hμsq.le (Real.rpow_nonneg hp.le _)

/-- At each observation use a material chart and a fixed native window.
The operation maps in the equality and the jets in the bound have the same
index. The spatial and displacement scales are those of the physical history. -/
def NativeBlockJets (U : ℕ → M → V) (s : {r : ℝ // 0 < r}) (μ : ℝ)
    (t : ℕ → ℝ) (blocks : ℕ → Finset ℕ) (grade : ℕ → ℕ) : Prop :=
  ∀ x : M, ∃ e : OpenPartialHomeomorph M (E n), e ∈ IsManifold.maximalAtlas IM ∞ M ∧
    x ∈ e.source ∧ ∃ (native : ℕ → E n → V) (c : E n) (P O : Set (E n)),
      IsOpen P ∧ e x ∈ P ∧ IsOpen O ∧ MapsTo (fun z ↦ (s : ℝ)⁻¹ • (z - c)) P O ∧
      (∀ j, ContDiffOn ℝ ∞ (native j) O) ∧
      (∀ j, EqOn (U j ∘ e.symm) (fun z ↦ ((s : ℝ) * μ) •
        native j ((s : ℝ)⁻¹ • (z - c))) P) ∧
      (∀ k : ℕ, ∃ D : ℝ, ∀ r, k ≤ grade r → ∀ j ∈ blocks r, ∀ y ∈ O,
        ‖iteratedFDeriv ℝ k (native j) y‖ ≤ D * t j)

/-- For every derivative order the physical series receives a buffer in the
preferred chart. Both scales are fixed throughout the actual operation history. -/
theorem NativeBlockJets.physical {U : ℕ → M → V} {s : {r : ℝ // 0 < r}} {μ : ℝ}
    {t : ℕ → ℝ} {blocks : ℕ → Finset ℕ} {grade : ℕ → ℕ}
    (jets : NativeBlockJets U s μ t blocks grade) (hμ : 0 ≤ μ) (ht : 0 ≤ t) :
    ∀ x : M, ∃ O : Set (E n), IsOpen O ∧ extChartAt IM x x ∈ O ∧
      (∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) O) ∧
      (∀ k : ℕ, ∃ D : ℝ, ∀ r, k ≤ grade r → ∀ j ∈ blocks r, ∀ y ∈ O,
        ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt IM x).symm) O y‖ ≤ D * t j) := by
  intro x
  obtain ⟨e, he, hx, native, c, P, O, hP, hPx, hO, hscale, hn, hid, hb⟩ := jets x
  exact chartJets_of_material_atlas x e he hx U native s μ hμ c hP hPx hO hscale
    hn hid t ht blocks grade hb

/-- Construct the canonical history from physical operations. The block and
residual entrance caps, the chart costs at orders zero and one, and the
native displacement jets are inputs about finite operations. Summability,
all-order preferred-chart control, tangent costs, and the fixed-basis
original-metric estimates are proved for this particular recurrence. -/
def correctionHistoryOfAtlasOperations [CompactSpace M] {ι : Type v} [Finite ι]
    (g auxiliary : Reference.Draft.Metric n M) (F U : ℕ → M → V)
    (step : ∀ j x, F (j + 1) x = F j x + U j x) (smoothStart : ContMDiff IM IV ∞ (F 0))
    (atlas : ι → OpenPartialHomeomorph M (E n))
    (hatlas : ∀ i, atlas i ∈ IsManifold.maximalAtlas IM ∞ M)
    (entry : ℕ → ℕ) (he : StrictMono entry) (hz : entry 0 = 0)
    (h C A quota : ℕ → ℝ) (h0 : 0 < h 0) (h1 : h 0 < 1)
    (hnext : ∀ j, h (j + 1) = h j ^ (65 / 32 : ℝ))
    (hC : ∀ r, 0 ≤ C r) (hA : ∀ r, 0 ≤ A r) (hq : Summable quota)
    (entrance : ∀ r, C r * h (entry r) ^ (1 / 3 : ℝ) /
      (1 - h (entry r) ^ ((1 / 3 : ℝ) * (65 / 32 - 1))) ≤ quota r ∧
      A r * h (entry r) ^ (1 / 64 : ℝ) ≤ 1)
    (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hout : OutgoingAtlasTransfer g F atlas entry μ h A)
    (O : M → Set (E n)) (B₀ B₁ : M → ℝ) (P radius allowance : ℝ)
    (hP : 0 ≤ P) (price : PhysicalChartOperatorBound auxiliary O B₀ B₁ (criticalDim n) P)
    (hr : 0 ≤ radius) (hprice : P * radius ≤ allowance) (hfeasible : (∑' r, quota r) ≤ radius)
    (low : ∀ j, let t := C (stageIndex entry j) * h j ^ (1 / 3 : ℝ)
      HasPhysicalChartBounds O B₀ B₁ (U j) (((s : ℝ) * μ) * t) (μ * t))
    (jets : NativeBlockJets U s μ (fun j ↦ C (stageIndex entry j) * h j ^ (1 / 3 : ℝ))
      (fun r ↦ Finset.Ico (entry r) (entry (r + 1)))
      (fun r ↦ Convergence.Checks.observedGrade (Convergence.blockExponent r))) :
    PhysicalCorrectionHistory g auxiliary allowance := by
  let t := fun j ↦ C (stageIndex entry j) * h j ^ (1 / 3 : ℝ)
  let blocks := fun r ↦ Finset.Ico (entry r) (entry (r + 1))
  have control := scheduled_control_bounds entry he hz h C quota h0 h1 hnext hC
    (fun r ↦ (entrance r).1)
  have ht : 0 ≤ t := control.1
  have hblock : ∀ r, ∑ j ∈ blocks r, t j ≤ quota r := control.2
  have hcover := scheduled_block_cover entry he hz
  have sumControl := tsum_le_of_finite_block_quotas t quota blocks ht hq hcover hblock
  have fees := ambient_budgets_of_physical_chart_weights auxiliary hP price hr hprice
    s.property.le hs hμ.le hμ1 t ht sumControl.1 (sumControl.2.trans hfeasible) U low
  exact {
    F := F
    U := U
    step := step
    smoothStart := smoothStart
    t := t
    quota := quota
    blocks := blocks
    widthExponent := Convergence.blockExponent
    widthZero := Convergence.blockExponent_zero
    widthNext := Convergence.blockExponent_succ
    tNonneg := ht
    quotaSummable := hq
    cover := hcover
    blockCost := hblock
    graded := jets.physical hμ.le ht
    μ := μ
    μpos := hμ
    h := h
    amplitudePositive := h0
    amplitudeSmall := h1
    amplitudeNext := hnext
    originalResidual := originalResidual_basis_of_outgoing_atlas g F atlas hatlas entry hz μ hμ
      h A h0 h1 hnext hA (fun r ↦ (entrance r).2) hout
    derivativeCost := fun j ↦ (P * μ * t j).toNNReal
    valueCost := fun j ↦ P * ((s : ℝ) * μ) * t j
    valueNonneg := fees.valueNonneg
    derivativeSummable := fees.derivativeSummable
    valueSummable := fees.valueSummable
    derivativeBudget := fees.derivativeBudget
    valueBudget := fees.valueBudget
    valueStep := fees.valueStep
    derivativeStep := fees.derivativeStep }

/-- A finite installation starting at a given raw height pays its two actual
charges against the already selected margins. The start of the subsequent
physical recurrence is its whole terminal map. -/
theorem FiniteInstallationTo.heightMargins [CompactSpace M] [T2Space M] {a : ℕ}
    {auxiliary : Reference.Draft.Metric n M} {b : M → E a} {project : V →L[ℝ] E a}
    {start : M → V} {L η cb db : ℝ} (I : FiniteInstallationTo auxiliary b project start L η) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    Reference.Draft.heightMargins b d cb db → L < cb → 2 * η < db →
      Reference.Draft.heightMargins (fun x ↦ project (start x)) d (cb - L) (db - 2 * η) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro d hb hL hη
  have hdelta (x : M) :
      project (start x) - b x = ∑ j ∈ Finset.range I.K, project (I.U j x) := by
    rw [show project (start x) = project (I.F I.K x) from
      congrArg (fun f : M → V ↦ project (f x)) I.installed.symm, ← I.rawHeight x]
    calc
      _ = ∑ j ∈ Finset.range I.K, (project (I.F (j + 1) x) - project (I.F j x)) :=
        (Finset.sum_range_sub (fun j ↦ project (I.F j x)) I.K).symm
      _ = _ := Finset.sum_congr rfl fun j hj ↦ by simp [I.step j (Finset.mem_range.mp hj)]
  apply heightMargins_of_perturbation b _ d hb hL hη
  · intro x y hxy
    rw [hdelta, hdelta, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Finset.range I.K, ‖project (I.U j x) - project (I.U j y)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range I.K, (I.lip j : ℝ) * d x y := by
        apply Finset.sum_le_sum
        intro j hj
        have hlt := Finset.mem_range.mp hj
        exact Reference.height_norm_sub_le_intrinsic auxiliary (I.regular j hlt) (I.lip j)
          (I.derivativeBound j hlt) x y hxy
      _ = (∑ j ∈ Finset.range I.K, (I.lip j : ℝ)) * d x y := (Finset.sum_mul _ _ _).symm
      _ ≤ L * d x y := mul_le_mul_of_nonneg_right I.derivativeBudget ENNReal.toReal_nonneg
  · intro x
    rw [hdelta]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj ↦
      I.valueBound j (Finset.mem_range.mp hj) x).trans I.valueBudget)

/-- From a horizontal start, produce the strictly short critical reference,
its fixed readout and positive reserves before the first installation.
At these reserves the same canonical physical series has all four target
properties, for any finite installation and continuation meeting their
operation estimates. The prescribed metric supplies the auxiliary distance. -/
theorem exists_critical_reference_with_physical_assembly [CompactSpace M] [T2Space M]
    (hn : 7 ≤ n) (g : Reference.Draft.Metric n M) (horizontal : Reference.Draft.horizontalStart n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let project := Reference.criticalHeightReadout n hn
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ raw : M → V, ContMDiff IM IV ∞ raw ∧ IsClosedEmbedding raw ∧
      (∀ x, Function.Injective (mfderiv IM IV raw x)) ∧
      (∀ x v, (1 / 4 : ℝ) * g.inner x v v ≤ g.inner x v v -
        GlobalEmbedding.Paper.inducedMetric (I := IM) raw x v v) ∧
      ∃ cb db allowance : ℝ, Reference.Draft.heightMargins (project ∘ raw) d cb db ∧
        0 < allowance ∧ ‖project‖ * allowance < cb / 2 ∧ 2 * (‖project‖ * allowance) < db / 2 ∧
        ∀ D : PhysicalCorrectionHistory g g allowance,
          FiniteInstallationTo g (project ∘ raw) project (D.F 0) (cb / 2) (db / 4) →
            let P := fun x ↦ D.F 0 x + ∑' j, D.U j x
            ContMDiff IM IV ∞ P ∧ IsEmbedding P ∧
              (∀ x, Function.Injective (mfderiv IM IV P x)) ∧
              GlobalEmbedding.Paper.inducedMetric (I := IM) P = fun x ↦ (g.inner x).toLinearMap₁₂ := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro project d
  obtain ⟨raw, hreg, hemb, himm, hshort, cb, db, hheight, _⟩ :=
    Reference.exists_strictly_short_critical_embedding_of_horizontalStart hn g horizontal
  obtain ⟨allowance, hpos, hL, hη⟩ := exists_projected_height_allowance (norm_nonneg project)
    (show 0 < cb / 2 by linarith [hheight.1]) (show 0 < db / 2 by linarith [hheight.2.1])
  refine ⟨raw, hreg, hemb, himm, hshort, cb, db, allowance, hheight, hpos, hL, hη, ?_⟩
  intro D I
  apply D.embedding project hL hη
  have hm := I.heightMargins hheight (by linarith [hheight.1]) (by linarith [hheight.2.1])
  simpa only [show cb - cb / 2 = cb / 2 by ring, show db - 2 * (db / 4) = db / 2 by ring]
    using hm

end CriticalEmbedding.Endpoint
