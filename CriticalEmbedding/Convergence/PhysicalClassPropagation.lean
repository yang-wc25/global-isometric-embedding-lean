import CriticalEmbedding.Convergence.SmoothedPhysicalExit

/-!
# The actual standardized class is preserved by one finite correction

The state predicates below use the prescribed metric at the actual position,
and all the positive position derivatives on the fixed outer sampling windows.
The entrance threshold is selected from the block prices before any input
map.  One joint finite correction then preserves the current grade.  The
initial class at zero accumulated displacement is derived from the original
installed reference defect, rather than supplied as an unrelated predicate.
-/

noncomputable section

open Manifold Bundle Set Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence

open Correction.Phase1 Installation Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) propagatedClassFormSeminorm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] : SeminormedAddCommGroup (ChartForm X) :=
  inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι]

local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IV" => 𝓘(ℝ, V)
local notation "MetricData" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

variable (A : TransferAtlas n M ι) (b : TransferBlock)

/-- Exactly the standardized tensor and positive higher-position tables in
the manuscript. The zeroth tensor is included; the position table starts at one. -/
structure StandardPhysicalClass (g : MetricData) (Fstar W : M → V) (μ h u : ℝ) : Prop where
  tensor : ∀ a, ∀ z ∈ atlasTaylorWindow A.part A.chart a A.radius, ∀ k ≤ b.grade,
    u ^ k * ‖iteratedFDeriv ℝ k (chartTensorField (A.chart a)
      (originalTransferDemand g (installedPosition Fstar W μ) μ h).val) z‖ ≤ 1
  position : ∀ a, ∀ z ∈ atlasTaylorWindow A.part A.chart a A.radius, ∀ i, 1 ≤ i → i ≤ b.grade →
    u ^ i * ‖iteratedFDeriv ℝ (3 + i) (W ∘ (A.chart a).symm) z‖ ≤ 1

theorem TransferBlock.grade_pos (b : TransferBlock) : 0 < b.grade := by
  by_contra h
  have hz : b.grade = 0 := Nat.eq_zero_of_not_pos h
  have hs := b.grade_slack
  norm_num [hz] at hs

/-- The top Taylor inputs are consequences of the actual current class. -/
theorem StandardPhysicalClass.sourceTables {g : MetricData} {Fstar W : M → V} {μ h u : ℝ}
    (standard : StandardPhysicalClass A b g Fstar W μ h u) :
    TransferSourceTables A b g Fstar W μ h u := by
  refine ⟨fun a z hz ↦ standard.tensor a z hz b.grade le_rfl, ?_⟩
  intro a z hz
  rw [Nat.add_comm b.grade 3]
  exact standard.position a z hz b.grade b.grade_pos le_rfl

/-- All outer sampling windows lie in the genuine target of their chart. -/
theorem TransferAtlas.outer_window_subset_target (a : ι) :
    atlasTaylorWindow A.part A.chart a A.radius ⊆ (A.chart a).target := by
  obtain ⟨_, _, _, inside, _, _, _, _⟩ := atlasTaylorWindow_spec A.part A.chart A.cutoff
    A.radius_pos (fun i ↦ (A.regular i).2.2) A.plateau
  exact fun _ hz ↦ inside a (subset_closure hz)

private theorem class_jet_norm_smul {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ}
    (c : ℝ) (L : U [×k]→L[ℝ] Z) : ‖c • L‖ = |c| * ‖L‖ := by
  rw [norm_smul, Real.norm_eq_abs]

/-- Normalization of the original tensor commutes with all spatial jets.
The same actual map occurs on both sides. -/
theorem normalizedTransferDemand_jet_eq (g : MetricData) (F : M → V) (μ : ℝ)
    (hF : ContMDiff IM IV ∞ F) (e : OpenPartialHomeomorph M X)
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) (z : X) (hz : z ∈ e.target)
    (k : ℕ) (w : ℝ) {h : ℝ} (hh : 0 < h) :
    w ^ k * ‖iteratedFDeriv ℝ k (chartTensorField e (originalTransferDemand g F μ h).val) z‖ =
      (w ^ k * ‖iteratedFDeriv ℝ k (chartHistoryTensor g μ F e) z‖) / h := by
  have reg : ContDiffAt ℝ k (chartHistoryTensor g μ F e) z :=
    ((chartHistoryTensor_contDiffOn g μ F hF e he).contDiffAt (e.open_target.mem_nhds hz)).of_le (by simp)
  have eq : chartTensorField e (originalTransferDemand g F μ h).val =
      h⁻¹ • chartHistoryTensor g μ F e := by
    change chartTensorField e (h⁻¹ • ((μ ^ 2)⁻¹ • originalResidual g F)) = _
    simp only [chartTensorField_smul, chartHistoryTensor]
  rw [eq, iteratedFDeriv_const_smul_apply reg,
    class_jet_norm_smul h⁻¹ (iteratedFDeriv ℝ k (chartHistoryTensor g μ F e) z),
    abs_of_pos (inv_pos.mpr hh)]
  ring

/-- Each of the two positive-order placement costs is paid with one half.
The extra one in the velocity price also covers a zero velocity price. -/
def classPositionAllowance (b : TransferBlock) : ℝ :=
  min (1 / 2) (min ((1 / 2 : ℝ) ^ b.ε⁻¹)
    ((2 * ((b.velocityPrice : ℝ) + 1))⁻¹ ^ ((1 / 3 : ℝ)⁻¹)))

theorem classPositionAllowance_spec (b : TransferBlock) :
    0 < classPositionAllowance b ∧ classPositionAllowance b < 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ classPositionAllowance b →
        h ^ b.ε + (b.velocityPrice : ℝ) * h ^ (1 / 3 : ℝ) ≤ 1 := by
  have hC : 0 ≤ (b.velocityPrice : ℝ) := b.velocityPrice.property
  have hC1 : 0 < (b.velocityPrice : ℝ) + 1 := by linarith
  refine ⟨lt_min (by norm_num) (lt_min (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (inv_pos.mpr (mul_pos (by norm_num) hC1)) _)),
    (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro h hh ht
  have ht₁ : h ≤ (1 / 2 : ℝ) ^ b.ε⁻¹ :=
    ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht₂ : h ≤ (2 * ((b.velocityPrice : ℝ) + 1))⁻¹ ^ ((1 / 3 : ℝ)⁻¹) :=
    ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  have old : h ^ b.ε ≤ 1 / 2 := by
    have hbound := Real.rpow_le_rpow hh.le ht₁ b.ε_pos.le
    rwa [Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) b.ε_pos.ne'] at hbound
  have velocity : h ^ (1 / 3 : ℝ) ≤ (2 * ((b.velocityPrice : ℝ) + 1))⁻¹ := by
    have hbound := Real.rpow_le_rpow hh.le ht₂ (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [Real.rpow_inv_rpow (inv_nonneg.mpr (by positivity))
      (by norm_num : (1 / 3 : ℝ) ≠ 0)] at hbound
  have fresh : (b.velocityPrice : ℝ) * h ^ (1 / 3 : ℝ) ≤ 1 / 2 := calc
    _ ≤ (b.velocityPrice : ℝ) * (2 * ((b.velocityPrice : ℝ) + 1))⁻¹ :=
      mul_le_mul_of_nonneg_left velocity hC
    _ ≤ ((b.velocityPrice : ℝ) + 1) * (2 * ((b.velocityPrice : ℝ) + 1))⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (by positivity))
    _ = _ := by field_simp [hC1.ne'] <;> ring
  linarith

/-- A single threshold simultaneously pays the unsmoothed tensor and the
whole current higher-position table, before the maps and scales are chosen. -/
def classPropagationThreshold : ℝ :=
  min (unsmoothedTransferThreshold A b) (classPositionAllowance b)

theorem classPropagationThreshold_spec :
    0 < classPropagationThreshold A b ∧
      classPropagationThreshold A b ≤ unsmoothedTransferThreshold A b ∧
      classPropagationThreshold A b < 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ classPropagationThreshold A b →
        h ^ b.ε + (b.velocityPrice : ℝ) * h ^ (1 / 3 : ℝ) ≤ 1 := by
  have allowance := classPositionAllowance_spec b
  exact ⟨lt_min (unsmoothedTransferThreshold_spec A b).1 allowance.1, min_le_left _ _,
    (min_le_right _ _).trans_lt allowance.2.1,
    fun h hh ht ↦ allowance.2.2 h hh (ht.trans (min_le_right _ _))⟩

theorem classPropagationThreshold_of_radius (A' : TransferAtlas n M ι) (radius : A.radius = A'.radius) :
    classPropagationThreshold A b = classPropagationThreshold A' b := by
  simp only [classPropagationThreshold, unsmoothedTransferThreshold_of_radius A b A' radius]

/-- The same realized correction propagates all current normalized tensor
orders and all current positive position orders. The scale inequalities are
derived from the block's numerical exponent rules, including inherited widths. -/
theorem standardPhysicalClass_next
    (g : MetricData) (Fstar W U : M → V)
    (hstar : ContMDiff IM IV ∞ Fstar) (hW : ContMDiff IM IV ∞ W)
    (hU : ContMDiff IM IV ∞ U) {μ h β B : ℝ} (hμ : μ ≠ 0)
    (r : ℕ) (heps : b.ε = blockExponent r / 2048)
    (hh : 0 < h) (hentry : h ≤ classPropagationThreshold A b)
    (hβ₀ : 0 ≤ β) (hβ : 2 * β ≤ blockExponent r / 4096)
    (hB₀ : 0 ≤ B) (hB : B ≤ blockExponent r * ((64 / 129) * (1 + 1 / 4096)))
    (incoming : StandardPhysicalClass A b g Fstar W μ h (h ^ B))
    (observations : ∀ a, ∀ z ∈ atlasTaylorWindow A.part A.chart a A.radius,
      TransferObservation A b (A.chart a) z)
    (correction : ∀ a, ∀ z ∈ atlasTaylorWindow A.part A.chart a A.radius,
      ExitCorrectionAt A b b.grade g Fstar W U μ h (h ^ B)
        (h ^ (blockExponent r + 2 * β)) (A.chart a) z) :
    StandardPhysicalClass A b g Fstar (W + U) μ (h ^ (65 / 32 : ℝ))
      (h ^ (blockExponent r + 2 * β)) := by
  let α := blockExponent r + 2 * β
  let v := h ^ α
  have small := classPropagationThreshold_spec A b
  have hh1 : h ≤ 1 := (hentry.trans_lt small.2.2.1).le
  have htransfer : h ≤ unsmoothedTransferThreshold A b := hentry.trans small.2.1
  have hu : 0 < h ^ B := Real.rpow_pos_of_pos hh _
  have hu1 : h ^ B ≤ 1 := Real.rpow_le_one hh.le hh1 hB₀
  have hv : 0 < v := Real.rpow_pos_of_pos hh _
  have decay := operation_decay_powers hh hh1 hβ₀ hβ hB
  have ratio : v / h ^ B ≤ h ^ b.ε := by
    apply (show v / h ^ B ≤ h ^ (blockExponent r / 2) by
      simpa only [pow_one] using decay.1 1 (by omega)).trans
    apply Real.rpow_le_rpow_of_exponent_ge hh hh1
    rw [heps]
    linarith only [blockExponent_pos r]
  have hnext : ContMDiff IM IV ∞ (installedPosition Fstar (W + U) μ) :=
    hstar.add (contMDiff_const_rescale (W + U) (hW.add hU) μ)
  have nextEq : installedPosition Fstar (W + U) μ = installedPosition Fstar W μ + μ • U := by
    simp only [installedPosition, smul_add, add_assoc]
  refine ⟨?_, ?_⟩
  · intro a z hz k hk
    have htarget := A.outer_window_subset_target a hz
    rw [normalizedTransferDemand_jet_eq g _ μ hnext (A.chart a) (A.maximal a)
      z htarget k v (Real.rpow_pos_of_pos hh _)]
    apply unsmoothedTransfer_normalize A b hh htransfer
    have out := unsmoothedTransfer_full_jet A b g Fstar W U hstar hW hU hμ hh htransfer
      hu hu1 hv ratio (incoming.sourceTables A b) (A.chart a) (A.maximal a) z htarget
      (observations a z hz) ((correction a z hz).current A b le_rfl) k hk
    rw [← nextEq] at out
    change v ^ k * ‖iteratedFDeriv ℝ k (chartTensorField (A.chart a)
      ((μ ^ 2)⁻¹ • originalResidual g (installedPosition Fstar (W + U) μ))) z‖ ≤ _ at out
    rw [chartTensorField_smul] at out
    exact out
  · intro a z hz i hi him
    have htarget := A.outer_window_subset_target a hz
    have hcoord := contMDiffAt_symm_of_mem_maximalAtlas (A.maximal a) htarget
    have update : (W + U) ∘ (A.chart a).symm =
        W ∘ (A.chart a).symm + U ∘ (A.chart a).symm := rfl
    rw [update]
    have placed := exitPosition_under_history_price (W ∘ (A.chart a).symm)
      (U ∘ (A.chart a).symm) z b.grade i hi him
      ((hW.contMDiffAt.comp z hcoord).contDiffAt.of_le (by simp))
      ((hU.contMDiffAt.comp z hcoord).contDiffAt.of_le (by simp))
      hh hh1 b.ε_pos.le zero_le_one ratio (incoming.position a z hz i hi him)
      (correction a z hz).2
    apply placed.trans
    rw [one_mul]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left decay.2.1 b.velocityPrice.property)).trans
      (small.2.2.2 h hh hentry)

/-- The normalized class of the initial zero displacement follows from the
actual installed metric error. Position derivatives are zero in every order. -/
theorem standardPhysicalClass_initial
    (g : MetricData) (Fstar : M → V) (hstar : ContMDiff IM IV ∞ Fstar)
    (μ : ℝ) {h₀ : ℝ} (hh : 0 < h₀)
    (initialError : ∀ a, ∀ z ∈ atlasTaylorWindow A.part A.chart a A.radius, ∀ k ≤ b.grade,
      ‖iteratedFDeriv ℝ k (chartHistoryTensor g μ Fstar (A.chart a)) z‖ ≤ h₀) :
    StandardPhysicalClass A b g Fstar (fun _ ↦ 0) μ h₀ 1 := by
  have initialMap : installedPosition Fstar (fun _ ↦ 0) μ = Fstar := by
    funext x
    simp [installedPosition]
  refine ⟨?_, ?_⟩
  · intro a z hz k hk
    rw [initialMap, normalizedTransferDemand_jet_eq g Fstar μ hstar
      (A.chart a) (A.maximal a) z (A.outer_window_subset_target a hz) k 1 hh]
    simp only [one_pow, one_mul]
    exact (div_le_iff₀ hh).2 (by simpa only [one_mul] using initialError a z hz k hk)
  · intro a z hz i hi him
    change (1:ℝ)^i * ‖iteratedFDeriv ℝ (3+i) (fun _ : X ↦ (0:V)) z‖ ≤ 1
    rw [iteratedFDeriv_const_of_ne (by omega : 3+i ≠ 0) (0:V)]
    simp

end CriticalEmbedding.Convergence
