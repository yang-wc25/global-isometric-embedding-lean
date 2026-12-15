import CriticalEmbedding.Feedback.Neon2SplitFourthTensorBridge
import CriticalEmbedding.Feedback.PhysicalOrderMean
import CriticalEmbedding.Feedback.PhysicalMeasuredLayer
import CriticalEmbedding.Feedback.PhysicalPrimaryDraw
import CriticalEmbedding.Feedback.HistoryObservedPrimary
import CriticalEmbedding.Feedback.RadialPaymentInputs
import CriticalEmbedding.Convergence.UniformPhysicalThresholds

/-!
# Round-2 Room-to-Primary Layer Producer & Stage-2 Refinement Tower

Connects the Round-1 tight split-stage fourth-order zero-frequency tensor
(`Neon2SplitFourthTensorBridge.split_fourth_zero_tensor_tight_priced`) directly to:
1. **Arbitrary-Target Refinement Tower (`realize_bands_from`, `refinement_band_of_priced_tensor`)**:
   generalizes `BandResidual.realize_bands` / `PhysicalOrderMean.installed_grid_mean_at` from
   `T 0 = site.demand` to ANY symmetric tensor `T₀ : Tensor` satisfying
   `PhysicalBand.Priced site T₀ (historyGrade depth' N_out need 0) v C₀`, with configurable
   depth `stage2RefinementDepth stage` (`1/8 + 4 * blockExponent stage ≤ (blockExponent stage / 4096) * depth'`).
2. **Right-Register (`Sum.inr`) Scaling, Relabelling & Stage-2 Mean Assembly**:
   Constructs `P := totalRight family (fun i ↦ A_tight * s i)` on `Sum.inr` (`P.weight.mean = 0`,
   `HasOnlyRightLabels P`, `HasRightComponent P`, `MixedPrimaryCover`, room palette bound,
   tight slot-1 `observedVelocityWindow` at `price.loss + L_A`) and `M_fine := scaleMeans A_tight M₀`,
   proving the exact Stage-2 fourth zero-form shift `mixedFourthZeroForm_right_append` and
   producing an actual `CommonGridFourthNormalMeans` and `MaterialGridMeanData ... 2` for
   `(X, Y.appendModes P, Z.appendModes R)`!
3. **Pre-State Derivative-Order Lift (`stage2HighOrder`)**:
   Sets `m_high := historyGrade (stage2RefinementDepth stage) m_exit need 0` (strictly pre-state),
   wires `Neon2SplitFourthTensorBridge.split_fourth_zero_tensor_tight_priced` at `m_high` directly
   into the Stage-2 refinement tower at ONE SINGLE `par := pricedGridParameters ... stage m_high rawRates cost`
   and ONE SINGLE `site`, producing Stage-2 `CommonGridFourthNormalMeans` and
   `MaterialGridMeanData ... stage m_exit ... U (A₀.output.appendModes P) (A₁.output.appendModes R) 2`
   from actual `RegisteredSplitStage`s `A₀, A₁`!
4. **`FundedUpdatedRoomRows` → `site.reference` Normal Charts & Single-Step Room Producer**:
   Proves `physicalMixedSite_reference_eq_ag_smoothed` (identifying `FundedUpdatedRoomRows`'s
   `Fbar` with `(physicalMixedSite ...).reference` via `chartSmoothing_nativeOuterCutoff` +
   `physicalUniformThreshold_buffer`), isolates the minimal honest room-step leaf `PrepaidRoomStepLeaf`,
   and uses ONE shared `PhysicalMeasuredLayer.measured_layer` producer for BOTH Stage-0 primary `X`
   on `Sum.inl` AND Stage-2 `(P, M_fine)` on `Sum.inr` on the exact same failed state `(r, p)`.
5. **Primary `X` (on `Sum.inl`) & Stage-2 `P` (on `Sum.inr`) Draw Packages**:
   Connects `PhysicalPrimaryDraw.primary_draw_cover` + `HistoryObservedPrimary.history_observed_primary`
   + `totalRight_cover` + `totalRight_observedVelocityWindow_scale_promote` +
   `primaryComponents_of_homogeneous_bounds` to deliver `PrimaryFeedbackComponents`,
   `MixedPrimaryCover`, room palette bounds, and fine-width `observedVelocityWindow` for BOTH
   `X` (`Sum.inl`) and `P` (`Sum.inr`) on one merged phase table `mergeLeftRightPhases`.
-/

noncomputable section

open Set Function Metric Filter MeasureTheory Manifold IsManifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical

namespace CriticalEmbedding.Feedback.Neon2RoomToPrimary

open CriticalEmbedding.Phase1 CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
  CriticalEmbedding.Endpoint CriticalEmbedding.Installation CriticalEmbedding.Correction.Phase1
  CriticalEmbedding.Correction.IntegerCarriers CriticalEmbedding.Feedback
  CriticalEmbedding.Feedback.PhysicalBand CriticalEmbedding.Feedback.Neon2SplitFourthTensor
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
  CriticalEmbedding.Endpoint.PhysicalSampleRoom
  CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets RealizedNormalMean

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-! ## Section 1: Pure Exponent, Mean-Price, and Right-Register (`Sum.inr`) Helpers -/

section PureExponentsAndPrices

local notation "Pos" => {s : ℝ // 0 < s}

/-- For any stage and any real exponent goal, there is a positive natural depth `k`
such that `goal ≤ (blockExponent stage / 4096) * k`. -/
theorem refinement_depth_of_goal (stage : ℕ) (goal : ℝ) :
    ∃ k : ℕ, 0 < k ∧ goal ≤ (blockExponent stage / 4096) * (k : ℝ) := by
  have hstep : 0 < blockExponent stage / 4096 := div_pos (blockExponent_pos stage) (by norm_num)
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (goal / (blockExponent stage / 4096))
  refine ⟨k₀ + 1, Nat.succ_pos k₀, ?_⟩
  have hlt : goal / (blockExponent stage / 4096) < ((k₀ + 1 : ℕ) : ℝ) := by
    exact hk₀.trans (by exact_mod_cast Nat.lt_succ_self k₀)
  exact ((div_lt_iff₀ hstep).mp hlt).le.trans (by rw [mul_comm])

/-- Strictly pre-state refinement depth for Stage-2 fine primary/mean assembly,
chosen so `r ^ depth' ≤ h ^ (1 / 8 + 4 * blockExponent stage)`. -/
def stage2RefinementDepth (stage : ℕ) : ℕ :=
  (refinement_depth_of_goal stage (1 / 8 + 4 * blockExponent stage)).choose

theorem stage2RefinementDepth_pos (stage : ℕ) : 0 < stage2RefinementDepth stage :=
  (refinement_depth_of_goal stage (1 / 8 + 4 * blockExponent stage)).choose_spec.1

theorem stage2RefinementDepth_spec (stage : ℕ) :
    1 / 8 + 4 * blockExponent stage ≤
      (blockExponent stage / 4096) * (stage2RefinementDepth stage : ℝ) :=
  (refinement_depth_of_goal stage (1 / 8 + 4 * blockExponent stage)).choose_spec.2

/-- Strictly pre-state derivative order lift `m_high := historyGrade depth' m_exit need 0`,
depending only on `(stage, m_exit, need)`. -/
def stage2HighOrder (stage m_exit : ℕ) (need : ℕ → ℕ) : ℕ :=
  historyGrade (stage2RefinementDepth stage) m_exit need 0

theorem stage2HighOrder_le_sourceOrder (n stage m_exit : ℕ) (need : ℕ → ℕ) :
    stage2HighOrder stage m_exit need ≤
      quarticFeedbackSourceOrder (stage2HighOrder stage m_exit need)
        (nativeGridFeedbackDepth n stage) 2 := by
  unfold quarticFeedbackSourceOrder quarticFeedbackBase
  omega

theorem stage2_m_exit_le_highOrder (stage m_exit : ℕ) (need : ℕ → ℕ) :
    m_exit ≤ stage2HighOrder stage m_exit need := by
  have hpos := stage2RefinementDepth_pos stage
  have hgrad := history_grade (stage2RefinementDepth stage) m_exit need
  let lastPred : Fin (stage2RefinementDepth stage) := ⟨stage2RefinementDepth stage - 1, by omega⟩
  have hlast : lastPred.succ = Fin.last (stage2RefinementDepth stage) := by
    ext; simp [lastPred]; omega
  have hstep := (hgrad.2 lastPred).2.2.1
  have htop := (hgrad.2 lastPred).2.2.2
  rw [hlast, hgrad.1] at hstep
  change m_exit ≤ historyGrade (stage2RefinementDepth stage) m_exit need 0
  omega

/-- Monotonicity of `meanObservationPrice` in the derivative order `m`. -/
theorem meanObservationPrice_mono {n : ℕ} (f : CriticalEmbedding.E n → CriticalEmbedding.E (criticalDim n))
    (z : CriticalEmbedding.E n) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {δ : ℝ} (hδ : 0 ≤ δ) :
    meanObservationPrice f z m₁ δ ≤ meanObservationPrice f z m₂ δ := by
  unfold meanObservationPrice
  refine max_le_max le_rfl ?_
  let emb : Fin (m₁ + 3) ↪ Fin (m₂ + 3) :=
    ⟨Fin.castLE (Nat.add_le_add_right hm 3), Fin.castLE_injective _⟩
  have hsum :
      (∑ j : Fin (m₁ + 3), δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ f) z‖) =
        ∑ k ∈ Finset.univ.map emb, δ ^ k.val * ‖iteratedFDeriv ℝ k.val (fderiv ℝ f) z‖ := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ rfl
  rw [hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
    mul_nonneg (pow_nonneg hδ _) (norm_nonneg _)

/-- Positive scalar homogeneity of `meanObservationPrice` for smooth chart maps on an open set. -/
theorem meanObservationPrice_const_smul {n : ℕ}
    (f : CriticalEmbedding.E n → CriticalEmbedding.E (criticalDim n))
    {O : Set (CriticalEmbedding.E n)} (hO : IsOpen O) {z : CriticalEmbedding.E n} (hz : z ∈ O)
    (m : ℕ) (δ c : ℝ) (hc : 0 ≤ c) (hf : ContDiffOn ℝ ∞ f O) :
    meanObservationPrice (fun x ↦ c • f x) z m δ = c * meanObservationPrice f z m δ := by
  unfold meanObservationPrice
  have hsmul_fderiv : Filter.EventuallyEq (𝓝 z) (fderiv ℝ (fun x ↦ c • f x)) (fun x ↦ c • fderiv ℝ f x) := by
    filter_upwards [hO.mem_nhds hz] with x hx
    have hdiff : DifferentiableAt ℝ f x :=
      ((hf x hx).differentiableWithinAt (by simp)).differentiableAt (hO.mem_nhds hx)
    exact (hdiff.hasFDerivAt.const_smul c).fderiv
  have hfderiv_reg : ContDiffAt ℝ ∞ (fderiv ℝ f) z :=
    (hf.contDiffAt (hO.mem_nhds hz)).fderiv_right (m := ∞) (by simp)
  have hterm (j : Fin (m + 3)) :
      δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ (fun x ↦ c • f x)) z‖ =
        c * (δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ f) z‖) := by
    rw [Filter.EventuallyEq.iteratedFDeriv_eq hsmul_fderiv j.val]
    have hregj : ContDiffAt ℝ (j.val : ℕ) (fderiv ℝ f) z := hfderiv_reg.of_le (by simp)
    change δ ^ j.val * ‖iteratedFDeriv ℝ j.val (c • fderiv ℝ f) z‖ = _
    rw [iteratedFDeriv_const_smul_apply' hregj, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_max_of_nonneg _ _ hc]

/-- Tight fourth-order amplitude `A_tight = δ^(-3) * h^(-2 * L_A * τ)` is bounded above by
`h ^ (-4 * blockExponent stage)` whenever `site.exponent = e + 2 * β`, `2 * β ≤ e / 4096`,
and `L_A * τ < e / 300`. -/
theorem stage2_tight_scale_le {stage : ℕ} {h β τ L_A : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hβ : 2 * β ≤ blockExponent stage / 4096)
    (hLA : L_A * τ < blockExponent stage / 300) :
    let e := blockExponent stage
    let δ := h ^ (e + 2 * β)
    let A_tight := δ ^ (-3 : ℝ) * h ^ (-2 * L_A * τ)
    0 < A_tight ∧ A_tight ≤ h ^ (-4 * e) := by
  intro e δ A_tight
  have hδpos : 0 < δ := Real.rpow_pos_of_pos hh _
  have hApos : 0 < A_tight := mul_pos (Real.rpow_pos_of_pos hδpos _) (Real.rpow_pos_of_pos hh _)
  refine ⟨hApos, ?_⟩
  have hAeq : A_tight = h ^ (-(3 * e + 6 * β + 2 * (L_A * τ))) := by
    dsimp only [A_tight, δ]
    rw [← Real.rpow_mul hh.le, ← Real.rpow_add hh]
    congr 1
    ring
  rw [hAeq]
  apply Real.rpow_le_rpow_of_exponent_ge hh hh1
  have he : 0 < e := blockExponent_pos stage
  linarith only [he, hβ, hLA]

/-- With `depth' = stage2RefinementDepth stage` and `r = h ^ (e / 4096)`,
`A_tight * r ^ depth' ≤ h ^ (1 / 8)`. -/
theorem stage2_tight_error_paid {stage : ℕ} {h β τ L_A : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hβ : 2 * β ≤ blockExponent stage / 4096)
    (hLA : L_A * τ < blockExponent stage / 300) :
    let e := blockExponent stage
    let δ := h ^ (e + 2 * β)
    let A_tight := δ ^ (-3 : ℝ) * h ^ (-2 * L_A * τ)
    let r := h ^ (e / 4096)
    A_tight * r ^ (stage2RefinementDepth stage) ≤ h ^ (1 / 8 : ℝ) := by
  intro e δ A_tight r
  have hA := (stage2_tight_scale_le hh hh1 hβ hLA).2
  have hr : r ^ (stage2RefinementDepth stage) ≤ h ^ (1 / 8 + 4 * e) := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (stage2RefinementDepth_spec stage)
  calc
    A_tight * r ^ (stage2RefinementDepth stage)
        ≤ h ^ (-4 * e) * h ^ (1 / 8 + 4 * e) :=
          mul_le_mul hA hr (pow_nonneg (Real.rpow_nonneg hh.le _) _) (Real.rpow_nonneg hh.le _)
    _ = h ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_add hh]
          congr 1
          ring

/-- Strictly pre-state movement cap paying `C_mov * h^(-2 * loss) ≤ M_mov * h^(-1/40)`
for ANY `loss` with `2 * loss ≤ 1 / 80` (in particular any `L_A * τ < blockExponent stage / 300`). -/
def stage2MovementCap (C_mov M_mov : ℝ) (hM : 0 < M_mov) : Pos :=
  let B := max 1 C_mov
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 C_mov)
  ⟨min (1 / 2) ((M_mov / B) ^ (80 : ℝ)),
    lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hM hB) _)⟩

theorem stage2MovementCap_spec {C_mov M_mov : ℝ} (hM : 0 < M_mov)
    {h loss : ℝ} (hh : 0 < h) (hle : h ≤ (stage2MovementCap C_mov M_mov hM : ℝ))
    (hloss : 2 * loss ≤ 1 / 80) :
    C_mov * h ^ (-2 * loss) ≤ M_mov * h ^ (-(1 / 40 : ℝ)) := by
  let B := max 1 C_mov
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 C_mov)
  have hhalf : h ≤ 1 / 2 := hle.trans (min_le_left _ _)
  have hh1 : h ≤ 1 := hhalf.trans (by norm_num)
  have hpow : h ^ (1 / 80 : ℝ) ≤ M_mov / B := by
    have hbase := hle.trans (min_le_right _ _)
    have hr := Real.rpow_le_rpow hh.le hbase (by norm_num : (0 : ℝ) ≤ 1 / 80)
    rwa [← Real.rpow_mul (div_pos hM hB).le, show (80 : ℝ) * (1 / 80 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hr
  have hgap : h ^ (1 / 40 - 2 * loss) ≤ h ^ (1 / 80 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith only [hloss])
  have hC : C_mov * h ^ (1 / 40 - 2 * loss) ≤ M_mov := by
    calc
      C_mov * h ^ (1 / 40 - 2 * loss)
          ≤ B * h ^ (1 / 40 - 2 * loss) :=
            mul_le_mul_of_nonneg_right (le_max_right 1 C_mov) (Real.rpow_nonneg hh.le _)
      _ ≤ B * h ^ (1 / 80 : ℝ) := mul_le_mul_of_nonneg_left hgap hB.le
      _ ≤ B * (M_mov / B) := mul_le_mul_of_nonneg_left hpow hB.le
      _ = M_mov := by field_simp [hB.ne']
  calc
    C_mov * h ^ (-2 * loss)
        = (C_mov * h ^ (1 / 40 - 2 * loss)) * h ^ (-(1 / 40 : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hh]
          congr 2
          ring
    _ ≤ M_mov * h ^ (-(1 / 40 : ℝ)) :=
          mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hh.le _)

end PureExponentsAndPrices

section RightRegisterAndCrossGram

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Pos" => {s : ℝ // 0 < s}

/-- Right-register primary label `Finsupp.single (Sum.inr j.val) 1`, disjoint from
every left-register label `Sum.inl _`. -/
def rightPrimaryLabel {N : ℕ} (j : Fin N) : Key →₀ ℤ :=
  Finsupp.single (.inr j.val) 1

/-- Every carrier key supported by `W` lies strictly in the left register `Sum.inl`. -/
def HasOnlyLeftLabels (W : Weight) : Prop :=
  ∀ (j : Fin W.weight.count) (k : ℕ), W.label j (.inr k) = 0

/-- Every carrier key supported by `W` lies strictly in the right register `Sum.inr`. -/
def HasOnlyRightLabels (W : Weight) : Prop :=
  ∀ (j : Fin W.weight.count) (k : ℕ), W.label j (.inl k) = 0

/-- Every mode of `W` carries at least one nonzero right-register coordinate `Sum.inr k`. -/
def HasRightComponent (W : Weight) : Prop :=
  ∀ j : Fin W.weight.count, ∃ k : ℕ, W.label j (.inr k) ≠ 0

theorem hasOnlyLeftLabels_of_primaryCover {idx : Type*} [Fintype idx]
    {L : MixedPhysicalSite Key idx n M} {U : Weight}
    (cover : MixedPrimaryCover L U) (hleft : ∀ j, ∃ k : ℕ, cover.primary j = .inl k) :
    HasOnlyLeftLabels U := by
  intro j k
  obtain ⟨k₀, hk₀⟩ := hleft j
  rcases cover.label j with h | h <;>
    rw [h, hk₀, Finsupp.single_eq_of_ne (by simp)]

/-- Merge left-register phases (`Sum.inl`) and right-register phases (`Sum.inr`) into one
single phase table on `ℕ ⊕ ℕ`, leaving `Sum.inl` completely untouched. -/
def mergeLeftRightPhases (φ_L φ_R : Key → M → ℝ) : Key → M → ℝ
  | .inl k => φ_L (.inl k)
  | .inr k => φ_R (.inl k)

/-- Merge left-register wavelengths (`Sum.inl`) and right-register wavelengths (`Sum.inr`)
into one single wavelength table on `ℕ ⊕ ℕ`, leaving `Sum.inl` completely untouched. -/
def mergeLeftRightWaves (tune_L tune_R : Key → ℝ) : Key → ℝ
  | .inl k => tune_L (.inl k)
  | .inr k => tune_R (.inl k)

/-- Right-register superposition of finitely many `PhysicalBand`s: definitionally the same
`QuarticWeight` as `PhysicalBand.total family s`, labelled strictly on `Sum.inr`. -/
def totalRight {I : Type*} [Fintype I] (family : I → PhysicalBand n M) (s : I → ℝ) : Weight :=
  ⟨(PhysicalBand.total family s).weight, rightPrimaryLabel⟩

theorem totalRight_mean_zero {I : Type*} [Fintype I] (family : I → PhysicalBand n M) (s : I → ℝ) :
    (totalRight family s).weight.mean = 0 := rfl

theorem totalRight_hasOnlyRightLabels {I : Type*} [Fintype I]
    (family : I → PhysicalBand n M) (s : I → ℝ) :
    HasOnlyRightLabels (totalRight family s) := by
  intro j k
  change Finsupp.single (Sum.inr j.val) (1 : ℤ) (Sum.inl k) = 0
  exact Finsupp.single_eq_of_ne (by simp)

theorem totalRight_hasRightComponent {I : Type*} [Fintype I]
    (family : I → PhysicalBand n M) (s : I → ℝ) :
    HasRightComponent (totalRight family s) := by
  intro j
  refine ⟨j.val, ?_⟩
  change Finsupp.single (Sum.inr j.val) (1 : ℤ) (Sum.inr j.val) ≠ 0
  rw [Finsupp.single_eq_same]
  exact one_ne_zero

/-- Scaling weights by `A ≥ 0` in `totalRight` multiplies every real and imaginary mode field
by `Real.sqrt A`, preserving `wavelength` and `mean = 0`. -/
theorem totalRight_fields_scale {I : Type*} [Fintype I]
    (family : I → PhysicalBand n M) (s : I → ℝ) {A : ℝ} (hA : 0 ≤ A) (hs : ∀ i, 0 ≤ s i)
    (j : Fin (Fintype.card (PhysicalBand.Label family))) :
    (totalRight family (fun i ↦ A * s i)).weight.realField j =
      Real.sqrt A • (PhysicalBand.total family s).weight.realField j ∧
    (totalRight family (fun i ↦ A * s i)).weight.imagField j =
      Real.sqrt A • (PhysicalBand.total family s).weight.imagField j ∧
    (totalRight family (fun i ↦ A * s i)).weight.wavelength j =
      (PhysicalBand.total family s).weight.wavelength j := by
  have hAs : ∀ i, 0 ≤ A * s i := fun i ↦ mul_nonneg hA (hs i)
  have hre (s' : I → ℝ) (hs' : ∀ i, 0 ≤ s' i) :
      (PhysicalBand.total family s').weight.realField j =
        Real.sqrt (s' (PhysicalBand.read family j).1) • (PhysicalBand.raw family).realPosition j :=
    congrArg (fun P ↦ P.realPosition j) (PhysicalBand.positions family s' hs')
  have him (s' : I → ℝ) (hs' : ∀ i, 0 ≤ s' i) :
      (PhysicalBand.total family s').weight.imagField j =
        Real.sqrt (s' (PhysicalBand.read family j).1) • (PhysicalBand.raw family).imagPosition j :=
    congrArg (fun P ↦ P.imagPosition j) (PhysicalBand.positions family s' hs')
  refine ⟨?_, ?_, rfl⟩
  · change (PhysicalBand.total family (fun i ↦ A * s i)).weight.realField j = _
    rw [hre (fun i ↦ A * s i) hAs, hre s hs, Real.sqrt_mul hA, mul_smul]
  · change (PhysicalBand.total family (fun i ↦ A * s i)).weight.imagField j = _
    rw [him (fun i ↦ A * s i) hAs, him s hs, Real.sqrt_mul hA, mul_smul]

/-- Relabelling `sampledPrimaryLabel` to `rightPrimaryLabel` preserves the carrier table
under `Sum.swap` of phases and wavelengths. -/
private theorem materialIntegerPhase_rightPrimary {N : ℕ} (j : Fin N)
    (φ : Key → X → ℝ) (tune : Key → ℝ) :
    materialIntegerPhase (rightPrimaryLabel j) φ tune =
      materialIntegerPhase (sampledPrimaryLabel j) (φ ∘ Sum.swap) (tune ∘ Sum.swap) := by
  funext z
  simp only [materialIntegerPhase, rightPrimaryLabel, sampledPrimaryLabel,
    Finsupp.prod_single_index (zpow_zero _), Function.comp_apply, Sum.swap_inl]

/-- The zero-frequency self-Gram of `totalRight family s` equals the exact weighted sum
`∑ i, s i * (family i).energy e z u v`, for ANY phases `φ` and wavelengths `tune`. -/
theorem totalRight_diagonal {I : Type*} [Fintype I]
    (family : I → PhysicalBand n M) (s : I → ℝ) (hs : ∀ i, 0 ≤ s i)
    (φ : Key → X → ℝ) (tune : Key → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X) :
    let P := totalRight family s
    P.observedGram P φ tune e z u v = ∑ i, s i * (family i).energy e z u v := by
  intro P
  let W := (PhysicalBand.total family s).weight
  let φ' : Key → X → ℝ := φ ∘ Sum.swap
  let tune' : Key → ℝ := tune ∘ Sum.swap
  have htab : WeightCarrierTable.integer W rightPrimaryLabel φ tune =
      WeightCarrierTable.integer W sampledPrimaryLabel φ' tune' := by
    unfold WeightCarrierTable.integer
    congr 1
    funext j
    exact materialIntegerPhase_rightPrimary j φ tune
  let f : (Key →₀ ℤ) →+ (Key →₀ ℤ) := Finsupp.mapDomain.addMonoidHom Sum.swap
  have hinj : Injective f := by
    intro a b hab
    have hinv : ∀ x : Key →₀ ℤ, f (f x) = x := fun x ↦ by
      change (x.mapDomain Sum.swap).mapDomain Sum.swap = x
      rw [← Finsupp.mapDomain_comp]
      have hcomp : Sum.swap ∘ Sum.swap = (id : Key → Key) := by
        funext k; cases k <;> rfl
      rw [hcomp, Finsupp.mapDomain_id]
    calc a = f (f a) := (hinv a).symm
      _ = f (f b) := congrArg f hab
      _ = b := hinv b
  have hlab : ∀ j : Fin W.count, rightPrimaryLabel j = f (sampledPrimaryLabel j) := fun j ↦ by
    change Finsupp.single (Sum.inr j.val) 1 = (Finsupp.single (Sum.inl j.val) 1).mapDomain Sum.swap
    rw [Finsupp.mapDomain_single]
    rfl
  let a : LiftedWeightCarriers (WeightCarrierTable.integer W rightPrimaryLabel φ tune) (Key →₀ ℤ) :=
    { label := sampledPrimaryLabel
      angle := fun z ↦ (materialIntegerAngle φ tune z).comp f
      reads := fun j z ↦ by
        have hr := (LiftedWeightCarriers.integer W rightPrimaryLabel φ tune).reads j z
        change (WeightCarrierTable.integer W rightPrimaryLabel φ tune).phase j z =
          Complex.exp (((materialIntegerAngle φ tune z (f (sampledPrimaryLabel j)) : ℝ) : ℂ) * Complex.I)
        rw [← hlab j]
        exact hr }
  have hstep1 :
      P.observedGram P φ tune e z u v =
        formalTrigMean (physicalGramCoefficients a a e z u v) :=
    registered_self_gram_mean a (LiftedWeightCarriers.integer W rightPrimaryLabel φ tune)
      f hinj hlab e z u v
  have hstep2 :
      formalTrigMean (physicalGramCoefficients a a e z u v) =
        (PhysicalBand.total family s).observedGram (PhysicalBand.total family s) φ' tune' e z u v := by
    unfold MixedPhysicalWeight.observedGram MixedPhysicalWeight.carriers
    rw [physicalGramCoefficients_mean, physicalGramCoefficients_mean]
    have hvel : ∀ (j : Option (Fin W.count)) (w : X),
        realVelocityCoefficients (WeightCarrierTable.integer W rightPrimaryLabel φ tune) e z w j =
          realVelocityCoefficients (WeightCarrierTable.integer W sampledPrimaryLabel φ' tune') e z w j := by
      intro j w
      rw [htab]
    have hlbl : jointVelocityLabels a a =
        jointVelocityLabels (LiftedWeightCarriers.integer W sampledPrimaryLabel φ' tune')
          (LiftedWeightCarriers.integer W sampledPrimaryLabel φ' tune') := by
      funext t
      cases t with
      | inl o => cases o <;> rfl
      | inr o => cases o <;> rfl
    have hL : jointLeftVelocity (B := W) (WeightCarrierTable.integer W rightPrimaryLabel φ tune) e z u =
        jointLeftVelocity (B := W) (WeightCarrierTable.integer W sampledPrimaryLabel φ' tune') e z u := by
      funext t; cases t with
      | inl o => exact hvel o u
      | inr _ => rfl
    have hR : jointRightVelocity (A := W) (WeightCarrierTable.integer W rightPrimaryLabel φ tune) e z v =
        jointRightVelocity (A := W) (WeightCarrierTable.integer W sampledPrimaryLabel φ' tune') e z v := by
      funext t; cases t with
      | inl _ => rfl
      | inr o => exact hvel o v
    change ∑ i, ∑ j, ((if jointVelocityLabels a a i = jointVelocityLabels a a j then
        (inner ℝ (jointLeftVelocity (B := W) (WeightCarrierTable.integer W rightPrimaryLabel φ tune) e z u i).1
                 (jointRightVelocity (A := W) (WeightCarrierTable.integer W rightPrimaryLabel φ tune) e z v j).1 +
         inner ℝ (jointLeftVelocity (B := W) (WeightCarrierTable.integer W rightPrimaryLabel φ tune) e z u i).2
                 (jointRightVelocity (A := W) (WeightCarrierTable.integer W rightPrimaryLabel φ tune) e z v j).2) / 2
      else 0) + (if jointVelocityLabels a a i + jointVelocityLabels a a j = 0 then
        (inner ℝ (jointLeftVelocity (B := W) (WeightCarrierTable.integer W rightPrimaryLabel φ tune) e z u i).1
                 (jointRightVelocity (A := W) (WeightCarrierTable.integer W rightPrimaryLabel φ tune) e z v j).1 -
         inner ℝ (jointLeftVelocity (B := W) (WeightCarrierTable.integer W rightPrimaryLabel φ tune) e z u i).2
                 (jointRightVelocity (A := W) (WeightCarrierTable.integer W rightPrimaryLabel φ tune) e z v j).2) / 2
      else 0)) =
      ∑ i, ∑ j, ((if jointVelocityLabels (LiftedWeightCarriers.integer W sampledPrimaryLabel φ' tune')
            (LiftedWeightCarriers.integer W sampledPrimaryLabel φ' tune') i =
          jointVelocityLabels (LiftedWeightCarriers.integer W sampledPrimaryLabel φ' tune')
            (LiftedWeightCarriers.integer W sampledPrimaryLabel φ' tune') j then
        (inner ℝ (jointLeftVelocity (B := W) (WeightCarrierTable.integer W sampledPrimaryLabel φ' tune') e z u i).1
                 (jointRightVelocity (A := W) (WeightCarrierTable.integer W sampledPrimaryLabel φ' tune') e z v j).1 +
         inner ℝ (jointLeftVelocity (B := W) (WeightCarrierTable.integer W sampledPrimaryLabel φ' tune') e z u i).2
                 (jointRightVelocity (A := W) (WeightCarrierTable.integer W sampledPrimaryLabel φ' tune') e z v j).2) / 2
      else 0) + (if jointVelocityLabels (LiftedWeightCarriers.integer W sampledPrimaryLabel φ' tune')
            (LiftedWeightCarriers.integer W sampledPrimaryLabel φ' tune') i +
          jointVelocityLabels (LiftedWeightCarriers.integer W sampledPrimaryLabel φ' tune')
            (LiftedWeightCarriers.integer W sampledPrimaryLabel φ' tune') j = 0 then
        (inner ℝ (jointLeftVelocity (B := W) (WeightCarrierTable.integer W sampledPrimaryLabel φ' tune') e z u i).1
                 (jointRightVelocity (A := W) (WeightCarrierTable.integer W sampledPrimaryLabel φ' tune') e z v j).1 -
         inner ℝ (jointLeftVelocity (B := W) (WeightCarrierTable.integer W sampledPrimaryLabel φ' tune') e z u i).2
                 (jointRightVelocity (A := W) (WeightCarrierTable.integer W sampledPrimaryLabel φ' tune') e z v j).2) / 2
      else 0))
    rw [hlbl, hL, hR]
  exact hstep1.trans (hstep2.trans (PhysicalBand.diagonal family s hs φ' tune' e z u v))

/-- Transport any `MixedPrimaryCover` of `PhysicalBand.total family s` to a `MixedPrimaryCover`
of `totalRight family (fun i ↦ A * s i)` on `Sum.inr`, preserving `source`, `body`,
`countRate`, and `loss` identically. -/
def totalRight_cover {idx : Type*} [Fintype idx] {I : Type*} [Fintype I]
    {site : MixedPhysicalSite Key idx n M}
    (family : I → PhysicalBand n M) (s : I → ℝ) {A : ℝ} (hA : 0 ≤ A) (hs : ∀ i, 0 ≤ s i)
    (cover₀ : MixedPrimaryCover site (PhysicalBand.total family s)) :
    MixedPrimaryCover site (totalRight family (fun i ↦ A * s i)) where
  source := cover₀.source
  body := cover₀.body
  primary := fun j ↦ .inr j.val
  closed := cover₀.closed
  realBody := fun j ↦ by
    have hsc := (totalRight_fields_scale family s hA hs j).1
    rw [hsc]
    exact (tsupport_smul_subset_right (fun _ : M ↦ Real.sqrt A) _).trans (cover₀.realBody j)
  imagBody := fun j ↦ by
    have hsc := (totalRight_fields_scale family s hA hs j).2.1
    rw [hsc]
    exact (tsupport_smul_subset_right (fun _ : M ↦ Real.sqrt A) _).trans (cover₀.imagBody j)
  label := fun j ↦ Or.inl rfl
  countRate := cover₀.countRate
  loss := cover₀.loss
  count := cover₀.count

/-- Room palette cardinality bound for `totalRight`: every occupied letter of
`totalRight family (fun i ↦ A * s i)` at an observer point comes from a mode active there,
with cardinality at most `(cover₀.countRate) * h^(-cover₀.loss)`. -/
theorem totalRight_occupiedLetters_le_active {idx : Type*} [Fintype idx] [T2Space M]
    {I : Type*} [Fintype I]
    {site : MixedPhysicalSite Key idx n M}
    (family : I → PhysicalBand n M) (s : I → ℝ) {A : ℝ} (hA : 0 ≤ A) (hs : ∀ i, 0 ≤ s i)
    (cover₀ : MixedPrimaryCover site (PhysicalBand.total family s))
    (b : idx) (z : X) (hz : z ∈ site.obs b) :
    let P := totalRight family (fun i ↦ A * s i)
    ((P.occupiedLetters {(site.chart b).symm z}).card : ℝ) ≤
      (cover₀.countRate : ℝ) * site.amplitude ^ (-(cover₀.loss : ℝ)) := by
  intro P
  let cov := totalRight_cover family s hA hs cover₀
  let act := activeIntegerPacketModes site.chart cov.source cov.body b z
  have hsub : P.occupiedLetters {(site.chart b).symm z} ⊆ act.image cov.primary := by
    intro k hk
    obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk
    have hmem : (site.chart b).symm z ∈ tsupport (P.weight.realField j) ∪ tsupport (P.weight.imagField j) := by
      obtain ⟨x, hx, hxj⟩ := (Finset.mem_filter.mp hj).2
      rw [Set.mem_singleton_iff] at hx
      rwa [← hx]
    have hbody : (site.chart b).symm z ∈ (site.chart (cov.source j)).symm '' cov.body j :=
      hmem.elim (fun h ↦ cov.realBody j h) (fun h ↦ cov.imagBody j h)
    have hact : j ∈ act := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbody⟩
    have hkeq : k = cov.primary j := by
      by_contra hne
      have hz0 : P.label j k = 0 := Finsupp.single_eq_of_ne (Ne.symm hne)
      exact (Finsupp.mem_support_iff.mp hkj) hz0
    exact Finset.mem_image.mpr ⟨j, hact, hkeq.symm⟩
  have hcard : (P.occupiedLetters {(site.chart b).symm z}).card ≤ act.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  exact (Nat.cast_le.mpr hcard).trans (cov.count b z hz)

/-- Replacing the right-register phases/wavelengths (`Sum.inr`) leaves `WeightCarrierTable.integer`
unchanged for any weight `W` whose labels live strictly on `Sum.inl`. -/
theorem carrierTable_mergeLeftRight_left {W : Weight} (hleft : HasOnlyLeftLabels W)
    (φ_L φ_R : Key → M → ℝ) (tune_L tune_R : Key → ℝ) (e : OpenPartialHomeomorph M X) :
    WeightCarrierTable.integer W.weight W.label
        (fun k z ↦ mergeLeftRightPhases φ_L φ_R k (e.symm z)) (mergeLeftRightWaves tune_L tune_R) =
      WeightCarrierTable.integer W.weight W.label
        (fun k z ↦ φ_L k (e.symm z)) tune_L := by
  unfold WeightCarrierTable.integer
  congr 1
  funext j z
  unfold materialIntegerPhase
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  cases k with
  | inl m => rfl
  | inr m =>
    exfalso
    exact (Finsupp.mem_support_iff.mp hk) (hleft j m)

/-- Replacing the right-register phases/wavelengths leaves `observedVelocityWindow` unchanged
for any left-labelled weight `W`. -/
theorem observedVelocityWindow_mergeLeftRight_left {idx : Type*} [Fintype idx]
    (site : MixedPhysicalSite Key idx n M)
    (φ_L φ_R : Key → M → ℝ) (tune_L tune_R : Key → ℝ)
    (W : Weight) (hleft : HasOnlyLeftLabels W)
    (i : idx) (N : ℕ) (ell : Pos) (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ) (z : X) :
    (site.withMaterialPhases (mergeLeftRightPhases φ_L φ_R) (mergeLeftRightWaves tune_L tune_R)).observedVelocityWindow
      W i N ell rate τ prior z ↔
    (site.withMaterialPhases φ_L tune_L).observedVelocityWindow W i N ell rate τ prior z := by
  unfold MixedPhysicalSite.observedVelocityWindow
  have htab := carrierTable_mergeLeftRight_left hleft φ_L φ_R tune_L tune_R (site.chart i)
  change (∃ O fees, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart i).target ∧
      FullVelocityJetTable (WeightCarrierTable.integer W.weight W.label
        (fun k z ↦ mergeLeftRightPhases φ_L φ_R k ((site.chart i).symm z))
        (mergeLeftRightWaves tune_L tune_R)) (site.chart i) N ell O {z} fees ∧
      rate.Pays site.amplitude site.δ τ prior (∑ a, fees a)) ↔
    (∃ O fees, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart i).target ∧
      FullVelocityJetTable (WeightCarrierTable.integer W.weight W.label
        (fun k z ↦ φ_L k ((site.chart i).symm z)) tune_L) (site.chart i) N ell O {z} fees ∧
      rate.Pays site.amplitude site.δ τ prior (∑ a, fees a))
  rw [htab]

/-- Replacing the right-register phases/wavelengths leaves `mixedFourthZeroForm` unchanged
for any three left-labelled weights `A, B, C`. -/
theorem mixedFourthZeroForm_mergeLeftRight {idx : Type*} [Fintype idx]
    (site : MixedPhysicalSite Key idx n M)
    (φ_L φ_R : Key → M → ℝ) (tune_L tune_R : Key → ℝ)
    (A B C : Weight) (hA : HasOnlyLeftLabels A) (hB : HasOnlyLeftLabels B) (hC : HasOnlyLeftLabels C)
    (o : idx) (z : X) :
    let L_both := site.withMaterialPhases (mergeLeftRightPhases φ_L φ_R) (mergeLeftRightWaves tune_L tune_R)
    let L_left := site.withMaterialPhases φ_L tune_L
    mixedFourthZeroForm L_both A B C o z = mixedFourthZeroForm L_left A B C o z := by
  intro L_both L_left
  apply ContinuousLinearMap.ext; intro u
  apply ContinuousLinearMap.ext; intro v
  have hread (L : MixedPhysicalSite Key idx n M) :
      mixedFourthZeroForm L A B C o z u v = (L.forcing A B C 2 o u v z).1 0 :=
    (quarticIntegerBinary_apply (A.carriers (L.phase o) (L.wavelength o))
      (B.carriers (L.phase o) (L.wavelength o)) (C.carriers (L.phase o) (L.wavelength o))
      (L.chart o) z u v 0 2).1
  rw [hread L_both, hread L_left]
  have hgram (P Q : Weight) (hP : HasOnlyLeftLabels P) (hQ : HasOnlyLeftLabels Q) :
      (physicalGramCoefficients (P.carriers (L_both.phase o) (L_both.wavelength o))
        (Q.carriers (L_both.phase o) (L_both.wavelength o)) (site.chart o) z u v).1 0 =
      (physicalGramCoefficients (P.carriers (L_left.phase o) (L_left.wavelength o))
        (Q.carriers (L_left.phase o) (L_left.wavelength o)) (site.chart o) z u v).1 0 := by
    have hPtab := carrierTable_mergeLeftRight_left hP φ_L φ_R tune_L tune_R (site.chart o)
    have hQtab := carrierTable_mergeLeftRight_left hQ φ_L φ_R tune_L tune_R (site.chart o)
    change formalTrigMean (physicalGramCoefficients (P.carriers (L_both.phase o) (L_both.wavelength o))
        (Q.carriers (L_both.phase o) (L_both.wavelength o)) (site.chart o) z u v) =
      formalTrigMean (physicalGramCoefficients (P.carriers (L_left.phase o) (L_left.wavelength o))
        (Q.carriers (L_left.phase o) (L_left.wavelength o)) (site.chart o) z u v)
    rw [physicalGramCoefficients_mean, physicalGramCoefficients_mean]
    have hPvel : ∀ j w, realVelocityCoefficients (WeightCarrierTable.integer P.weight P.label
          (L_both.phase o) (L_both.wavelength o)) (site.chart o) z w j =
        realVelocityCoefficients (WeightCarrierTable.integer P.weight P.label
          (L_left.phase o) (L_left.wavelength o)) (site.chart o) z w j := by
      intro j w; rw [hPtab]
    have hQvel : ∀ j w, realVelocityCoefficients (WeightCarrierTable.integer Q.weight Q.label
          (L_both.phase o) (L_both.wavelength o)) (site.chart o) z w j =
        realVelocityCoefficients (WeightCarrierTable.integer Q.weight Q.label
          (L_left.phase o) (L_left.wavelength o)) (site.chart o) z w j := by
      intro j w; rw [hQtab]
    have hL : jointLeftVelocity (B := Q.weight) (WeightCarrierTable.integer P.weight P.label
          (L_both.phase o) (L_both.wavelength o)) (site.chart o) z u =
        jointLeftVelocity (B := Q.weight) (WeightCarrierTable.integer P.weight P.label
          (L_left.phase o) (L_left.wavelength o)) (site.chart o) z u := by
      funext t; cases t with | inl s => exact hPvel s u | inr _ => rfl
    have hR : jointRightVelocity (A := P.weight) (WeightCarrierTable.integer Q.weight Q.label
          (L_both.phase o) (L_both.wavelength o)) (site.chart o) z v =
        jointRightVelocity (A := P.weight) (WeightCarrierTable.integer Q.weight Q.label
          (L_left.phase o) (L_left.wavelength o)) (site.chart o) z v := by
      funext t; cases t with | inl _ => rfl | inr s => exact hQvel s v
    have hlbl : jointVelocityLabels (P.carriers (L_both.phase o) (L_both.wavelength o))
          (Q.carriers (L_both.phase o) (L_both.wavelength o)) =
        jointVelocityLabels (P.carriers (L_left.phase o) (L_left.wavelength o))
          (Q.carriers (L_left.phase o) (L_left.wavelength o)) := by
      funext t; cases t with
      | inl s => cases s <;> rfl
      | inr s => cases s <;> rfl
    rw [hlbl, hL, hR]
  change (-(physicalGramCoefficients (A.carriers (L_both.phase o) (L_both.wavelength o))
        (C.carriers (L_both.phase o) (L_both.wavelength o)) (site.chart o) z u v +
      physicalGramCoefficients (C.carriers (L_both.phase o) (L_both.wavelength o))
        (A.carriers (L_both.phase o) (L_both.wavelength o)) (site.chart o) z u v +
      physicalGramCoefficients (B.carriers (L_both.phase o) (L_both.wavelength o))
        (B.carriers (L_both.phase o) (L_both.wavelength o)) (site.chart o) z u v)).1 0 =
    (-(physicalGramCoefficients (A.carriers (L_left.phase o) (L_left.wavelength o))
        (C.carriers (L_left.phase o) (L_left.wavelength o)) (site.chart o) z u v +
      physicalGramCoefficients (C.carriers (L_left.phase o) (L_left.wavelength o))
        (A.carriers (L_left.phase o) (L_left.wavelength o)) (site.chart o) z u v +
      physicalGramCoefficients (B.carriers (L_left.phase o) (L_left.wavelength o))
        (B.carriers (L_left.phase o) (L_left.wavelength o)) (site.chart o) z u v)).1 0
  simp only [Prod.fst_neg, Prod.fst_add, Finsupp.neg_apply, Finsupp.add_apply,
    hgram A C hA hC, hgram C A hC hA, hgram B B hB hB]

/-- Scale-promotion of `observedVelocityWindow` for `totalRight` under `mergeLeftRightPhases`:
if `PhysicalBand.total family s` satisfies `observedVelocityWindow` on `site.withMaterialPhases φ_R tune_R`
with `(rate, prior = 0)`, then `totalRight family (fun i ↦ A_tight * s i)` satisfies
`observedVelocityWindow` on `site.withMaterialPhases (mergeLeftRightPhases φ_L φ_R) (mergeLeftRightWaves tune_L tune_R)`
with tight slot-1 rate `⟨rate.coefficient, rate.loss + L_A⟩` and `prior = 1`! -/
theorem totalRight_observedVelocityWindow_scale_promote
    {idx : Type*} [Fintype idx] {I : Type*} [Fintype I]
    (site : MixedPhysicalSite Key idx n M)
    (φ_L φ_R : Key → M → ℝ) (tune_L tune_R : Key → ℝ)
    (family : I → PhysicalBand n M) (s : I → ℝ) (hs : ∀ i, 0 ≤ s i)
    (L_A : ℝ≥0) (τ : ℝ) (i : idx) (N : ℕ) (ell : Pos) (rate : ForcingSeedRate) (z : X) :
    let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
    let L_R := site.withMaterialPhases φ_R tune_R
    let L_both := site.withMaterialPhases (mergeLeftRightPhases φ_L φ_R) (mergeLeftRightWaves tune_L tune_R)
    let P₀ := PhysicalBand.total family s
    let P := totalRight family (fun t ↦ A_tight * s t)
    L_R.observedVelocityWindow P₀ i N ell rate τ 0 z →
    L_both.observedVelocityWindow P i N ell ⟨rate.coefficient, rate.loss + L_A⟩ τ 1 z := by
  intro A_tight L_R L_both P₀ P hobs
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hApos : 0 < A_tight := mul_pos (Real.rpow_pos_of_pos hδpos _) (Real.rpow_pos_of_pos site.positive _)
  have hc0 : 0 ≤ Real.sqrt A_tight := Real.sqrt_nonneg _
  obtain ⟨O, fees, hO, hzO, hOsub, htab, hpays⟩ := hobs
  have hphaseEq : ∀ j : Fin (Fintype.card (PhysicalBand.Label family)),
      (WeightCarrierTable.integer P.weight P.label (L_both.phase i) (L_both.wavelength i)).phase j =
        (WeightCarrierTable.integer P₀.weight P₀.label (L_R.phase i) (L_R.wavelength i)).phase j := by
    intro j
    funext y
    change materialIntegerPhase (rightPrimaryLabel j) (L_both.phase i) (L_both.wavelength i) y =
      materialIntegerPhase (sampledPrimaryLabel j) (L_R.phase i) (L_R.wavelength i) y
    simp only [materialIntegerPhase, rightPrimaryLabel, sampledPrimaryLabel,
      Finsupp.prod_single_index (zpow_zero _)]
    rfl
  have himSmooth (j : Fin (Fintype.card (PhysicalBand.Label family))) :
      ContMDiff IM IY ∞ (P₀.weight.imagField j) := by
    have hraw : P₀.weight.imagField j =
        ((PhysicalBand.raw family).reweight (PhysicalBand.mass family s)).imagPosition j :=
      congrArg (fun Q ↦ Q.imagPosition j) (PhysicalBand.positions family s hs)
    rw [hraw]
    exact ((PhysicalBand.raw family).reweight (PhysicalBand.mass family s)).imagSmooth j
  have hopScale (k : Option (Fin (Fintype.card (PhysicalBand.Label family)))) (y : X) :
      (fullIntegerVelocityOperators
        (WeightCarrierTable.integer P.weight P.label (L_both.phase i) (L_both.wavelength i))
        (site.chart i) y k).1 =
        Real.sqrt A_tight •
          (fullIntegerVelocityOperators
            (WeightCarrierTable.integer P₀.weight P₀.label (L_R.phase i) (L_R.wavelength i))
            (site.chart i) y k).1 ∧
      (fullIntegerVelocityOperators
        (WeightCarrierTable.integer P.weight P.label (L_both.phase i) (L_both.wavelength i))
        (site.chart i) y k).2 =
        Real.sqrt A_tight •
          (fullIntegerVelocityOperators
            (WeightCarrierTable.integer P₀.weight P₀.label (L_R.phase i) (L_R.wavelength i))
            (site.chart i) y k).2 := by
    cases k with
    | none =>
      have h0 : actualVelocity (I := IM) (0 : M → Y) ((site.chart i).symm y) = 0 := by
        apply ContinuousLinearMap.ext; intro v
        change (tangentSpaceCastModel (𝓡 (criticalDim n)) (0 : Y))
          (mfderiv IM IY (fun _ : M ↦ (0 : Y)) ((site.chart i).symm y) v) = 0
        rw [mfderiv_const]; simp
      have hPm : P.weight.mean = 0 := rfl
      have hP0m : P₀.weight.mean = 0 := rfl
      simp only [fullIntegerVelocityOperators, weightRealSlot, weightImagSlot, hPm, hP0m, h0,
        ContinuousLinearMap.zero_comp, smul_zero, sub_self, and_self]
    | some j =>
      have hsc := totalRight_fields_scale family s hApos.le hs j
      have hre : actualVelocity (I := IM) (P.weight.realField j) ((site.chart i).symm y) =
          Real.sqrt A_tight • actualVelocity (I := IM) (P₀.weight.realField j) ((site.chart i).symm y) := by
        rw [hsc.1]
        exact ambientDerivative_const_rescale (P₀.weight.realField j) (P₀.weight.realSmooth j)
          (Real.sqrt A_tight) ((site.chart i).symm y)
      have him : actualVelocity (I := IM) (P.weight.imagField j) ((site.chart i).symm y) =
          Real.sqrt A_tight • actualVelocity (I := IM) (P₀.weight.imagField j) ((site.chart i).symm y) := by
        rw [hsc.2.1]
        exact ambientDerivative_const_rescale (P₀.weight.imagField j) (himSmooth j)
          (Real.sqrt A_tight) ((site.chart i).symm y)
      have hph : weightPhaseSlot (WeightCarrierTable.integer P.weight P.label (L_both.phase i) (L_both.wavelength i)).phase (some j) y =
          weightPhaseSlot (WeightCarrierTable.integer P₀.weight P₀.label (L_R.phase i) (L_R.wavelength i)).phase (some j) y :=
        congrFun (hphaseEq j) y
      dsimp only [fullIntegerVelocityOperators, weightRealSlot, weightImagSlot]
      rw [hph, hre, him]
      constructor
      · ext v
        simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_sub]
        rw [smul_comm _ (Real.sqrt A_tight), smul_comm _ (Real.sqrt A_tight)]
      · ext v
        simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_sub]
        rw [smul_comm _ (Real.sqrt A_tight), smul_comm _ (Real.sqrt A_tight)]
  refine ⟨O, fun k ↦ Real.sqrt A_tight * fees k, hO, hzO, hOsub, ?_, ?_⟩
  · intro k
    have h1 := ForcingJet.scale hO (Set.singleton_subset_iff.mpr hzO) (Real.sqrt A_tight) (htab k).1
    have h2 := ForcingJet.scale hO (Set.singleton_subset_iff.mpr hzO) (Real.sqrt A_tight) (htab k).2
    rw [abs_of_nonneg hc0] at h1 h2
    refine ⟨ForcingJet.congr hO (Set.singleton_subset_iff.mpr hzO) h1 (fun y _ ↦ (hopScale k y).1),
            ForcingJet.congr hO (Set.singleton_subset_iff.mpr hzO) h2 (fun y _ ↦ (hopScale k y).2)⟩
  · rw [← Finset.mul_sum]
    have hsqrt : Real.sqrt A_tight = site.δ ^ (-3 / 2 : ℝ) * site.amplitude ^ (-(L_A : ℝ) * τ) :=
      splitFourthTightScale_sqrt site.positive hδpos (L_A : ℝ)
    have hval : ForcingSeedRate.value ⟨rate.coefficient, rate.loss + L_A⟩ L_both.amplitude L_both.δ τ 1 =
        Real.sqrt A_tight * ForcingSeedRate.value rate L_R.amplitude L_R.δ τ 0 := by
      unfold ForcingSeedRate.value
      change (rate.coefficient : ℝ) * site.amplitude ^ (-(((rate.loss + L_A : ℝ≥0) : ℝ) * τ)) *
          site.δ ^ (-3 * ((1 : ℕ) : ℝ) / 2) =
        Real.sqrt A_tight *
          ((rate.coefficient : ℝ) * site.amplitude ^ (-((rate.loss : ℝ) * τ)) *
            site.δ ^ (-3 * ((0 : ℕ) : ℝ) / 2))
      rw [hsqrt, NNReal.coe_add]
      have h0 : site.δ ^ (-3 * ((0 : ℕ) : ℝ) / 2) = 1 := by simp
      have h1 : site.δ ^ (-3 * ((1 : ℕ) : ℝ) / 2) = site.δ ^ (-3 / 2 : ℝ) := by
        congr 1; norm_num
      have hexp : site.amplitude ^ (-(((rate.loss : ℝ) + (L_A : ℝ)) * τ)) =
          site.amplitude ^ (-(L_A : ℝ) * τ) * site.amplitude ^ (-((rate.loss : ℝ) * τ)) := by
        rw [← Real.rpow_add site.positive]
        congr 1; ring
      rw [h0, mul_one, h1, hexp]
      ring
    refine ⟨mul_nonneg hc0 hpays.1, ?_⟩
    rw [hval]
    exact mul_le_mul_of_nonneg_left hpays.2 hc0

/-- Helper: zero-frequency inner product of `A` and `B₁.appendModes B₂` equals `A.observedGram B₁`
when `A` has left-only labels and `B₂` has right-containing labels with `B₂.weight.mean = 0`. -/
private theorem observedGram_append_disjoint_right
    (A B₁ B₂ : Weight) (hAm : A.weight.mean = 0) (hB2m : B₂.weight.mean = 0)
    (hAleft : HasOnlyLeftLabels A) (hB2right : HasRightComponent B₂)
    (φ : Key → X → ℝ) (tune : Key → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X) :
    A.observedGram (B₁.appendModes B₂) φ tune e z u v =
      A.observedGram B₁ φ tune e z u v := by
  classical
  have hslot : ∀ (P Q : Weight),
      P.observedGram Q φ tune e z u v =
        ∑ i : Option (Fin P.weight.count), ∑ j : Option (Fin Q.weight.count),
          ((if (P.carriers φ tune).slotLabel i = (Q.carriers φ tune).slotLabel j then
              (inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer P.weight P.label φ tune) e z u i).1
                       (realVelocityCoefficients (WeightCarrierTable.integer Q.weight Q.label φ tune) e z v j).1 +
               inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer P.weight P.label φ tune) e z u i).2
                       (realVelocityCoefficients (WeightCarrierTable.integer Q.weight Q.label φ tune) e z v j).2) / 2
            else 0) +
           (if (P.carriers φ tune).slotLabel i + (Q.carriers φ tune).slotLabel j = 0 then
              (inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer P.weight P.label φ tune) e z u i).1
                       (realVelocityCoefficients (WeightCarrierTable.integer Q.weight Q.label φ tune) e z v j).1 -
               inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer P.weight P.label φ tune) e z u i).2
                       (realVelocityCoefficients (WeightCarrierTable.integer Q.weight Q.label φ tune) e z v j).2) / 2
            else 0)) := by
    intro P Q
    unfold MixedPhysicalWeight.observedGram
    rw [physicalGramCoefficients_mean]
    simp only [Fintype.sum_sum_type, jointVelocityLabels, jointLeftVelocity, jointRightVelocity,
      Sum.elim_inl, Sum.elim_inr, Prod.fst_zero, Prod.snd_zero, inner_zero_left, inner_zero_right,
      add_zero, zero_add, sub_zero, zero_div, ite_self, Finset.sum_const_zero]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    congr 1 <;> (split_ifs <;> rfl)
  rw [hslot A (B₁.appendModes B₂), hslot A B₁]
  let J := Fin B₁.weight.count ⊕ Fin B₂.weight.count
  let pick : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_option, Fintype.sum_option]
  refine congrArg₂ (· + ·) rfl ?_
  rw [pick.sum_comp (fun p : J ↦
    let j := pick.symm p
    ((if (A.carriers φ tune).slotLabel i = ((B₁.appendModes B₂).carriers φ tune).slotLabel (some j) then
        (inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ tune) e z u i).1
                 (realVelocityCoefficients (WeightCarrierTable.integer (B₁.appendModes B₂).weight (B₁.appendModes B₂).label φ tune) e z v (some j)).1 +
         inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ tune) e z u i).2
                 (realVelocityCoefficients (WeightCarrierTable.integer (B₁.appendModes B₂).weight (B₁.appendModes B₂).label φ tune) e z v (some j)).2) / 2
      else 0) +
     (if (A.carriers φ tune).slotLabel i + ((B₁.appendModes B₂).carriers φ tune).slotLabel (some j) = 0 then
        (inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ tune) e z u i).1
                 (realVelocityCoefficients (WeightCarrierTable.integer (B₁.appendModes B₂).weight (B₁.appendModes B₂).label φ tune) e z v (some j)).1 -
         inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ tune) e z u i).2
                 (realVelocityCoefficients (WeightCarrierTable.integer (B₁.appendModes B₂).weight (B₁.appendModes B₂).label φ tune) e z v (some j)).2) / 2
      else 0)))]
  rw [Fintype.sum_sum_type]
  have hright_zero :
      ∀ b₂ : Fin B₂.weight.count,
        let j := pick.symm (.inr b₂)
        ((if (A.carriers φ tune).slotLabel i = ((B₁.appendModes B₂).carriers φ tune).slotLabel (some j) then
            (inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ tune) e z u i).1
                     (realVelocityCoefficients (WeightCarrierTable.integer (B₁.appendModes B₂).weight (B₁.appendModes B₂).label φ tune) e z v (some j)).1 +
             inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ tune) e z u i).2
                     (realVelocityCoefficients (WeightCarrierTable.integer (B₁.appendModes B₂).weight (B₁.appendModes B₂).label φ tune) e z v (some j)).2) / 2
          else 0) +
         (if (A.carriers φ tune).slotLabel i + ((B₁.appendModes B₂).carriers φ tune).slotLabel (some j) = 0 then
            (inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ tune) e z u i).1
                     (realVelocityCoefficients (WeightCarrierTable.integer (B₁.appendModes B₂).weight (B₁.appendModes B₂).label φ tune) e z v (some j)).1 -
             inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ tune) e z u i).2
                     (realVelocityCoefficients (WeightCarrierTable.integer (B₁.appendModes B₂).weight (B₁.appendModes B₂).label φ tune) e z v (some j)).2) / 2
          else 0)) = 0 := by
    intro b₂ j
    obtain ⟨k, hk⟩ := hB2right b₂
    have hlabB : ((B₁.appendModes B₂).carriers φ tune).slotLabel (some j) = B₂.label b₂ := by
      change Sum.elim B₁.label B₂.label (pick (pick.symm (.inr b₂))) = B₂.label b₂
      rw [pick.apply_symm_apply]; rfl
    have hlabA : (A.carriers φ tune).slotLabel i (.inr k) = 0 := by
      cases i with
      | none => rfl
      | some a => exact hAleft a k
    have hne : (A.carriers φ tune).slotLabel i ≠ ((B₁.appendModes B₂).carriers φ tune).slotLabel (some j) := by
      intro heq
      have := DFunLike.congr_fun heq (.inr k)
      rw [hlabA, hlabB] at this
      exact hk this.symm
    have hne_add : (A.carriers φ tune).slotLabel i + ((B₁.appendModes B₂).carriers φ tune).slotLabel (some j) ≠ 0 := by
      intro heq
      have := DFunLike.congr_fun heq (.inr k)
      simp only [Finsupp.add_apply, Finsupp.zero_apply, hlabA, hlabB, zero_add] at this
      exact hk this
    rw [if_neg hne, if_neg hne_add, add_zero]
  rw [Finset.sum_eq_zero (fun b₂ _ ↦ hright_zero b₂), add_zero]
  apply Finset.sum_congr rfl
  intro b₁ _
  let j := pick.symm (.inl b₁)
  have hlab : ((B₁.appendModes B₂).carriers φ tune).slotLabel (some j) = (B₁.carriers φ tune).slotLabel (some b₁) := by
    change Sum.elim B₁.label B₂.label (pick (pick.symm (.inl b₁))) = B₁.label b₁
    rw [pick.apply_symm_apply]; rfl
  have hvel :
      realVelocityCoefficients (WeightCarrierTable.integer (B₁.appendModes B₂).weight
        (B₁.appendModes B₂).label φ tune) e z v (some j) =
      realVelocityCoefficients (WeightCarrierTable.integer B₁.weight B₁.label φ tune) e z v (some b₁) := by
    have hre : (B₁.appendModes B₂).weight.realField j = B₁.weight.realField b₁ := by
      change Sum.elim B₁.weight.realField B₂.weight.realField (pick (pick.symm (.inl b₁))) = _
      rw [pick.apply_symm_apply]; rfl
    have him : (B₁.appendModes B₂).weight.imagField j = B₁.weight.imagField b₁ := by
      change Sum.elim B₁.weight.imagField B₂.weight.imagField (pick (pick.symm (.inl b₁))) = _
      rw [pick.apply_symm_apply]; rfl
    have hph : (WeightCarrierTable.integer (B₁.appendModes B₂).weight (B₁.appendModes B₂).label φ tune).phase j =
        (WeightCarrierTable.integer B₁.weight B₁.label φ tune).phase b₁ := by
      change materialIntegerPhase ((B₁.appendModes B₂).label j) φ tune = materialIntegerPhase (B₁.label b₁) φ tune
      rw [show (B₁.appendModes B₂).label j = B₁.label b₁ from hlab]
    unfold realVelocityCoefficients weightFourierVelocity
    simp only [weightPhaseSlot, weightRealSlot, weightImagSlot, hph, hre, him]
  rw [hlab, hvel]

/-- Helper: self-Gram of `Y₀.appendModes P` splits as `Y₀.observedGram Y₀ + P.observedGram P`
whenever `Y₀` has left-only labels and `P` has right-containing labels with `P.weight.mean = 0`. -/
private theorem observedGram_append_self_split
    (Y₀ P : Weight) (hPm : P.weight.mean = 0)
    (hYleft : HasOnlyLeftLabels Y₀) (hPright : HasRightComponent P)
    (φ : Key → X → ℝ) (tune : Key → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X) :
    (Y₀.appendModes P).observedGram (Y₀.appendModes P) φ tune e z u v =
      Y₀.observedGram Y₀ φ tune e z u v + P.observedGram P φ tune e z u v := by
  classical
  have hslot : ∀ (A B : Weight),
      A.observedGram B φ tune e z u v =
        ∑ i : Option (Fin A.weight.count), ∑ j : Option (Fin B.weight.count),
          ((if (A.carriers φ tune).slotLabel i = (B.carriers φ tune).slotLabel j then
              (inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ tune) e z u i).1
                       (realVelocityCoefficients (WeightCarrierTable.integer B.weight B.label φ tune) e z v j).1 +
               inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ tune) e z u i).2
                       (realVelocityCoefficients (WeightCarrierTable.integer B.weight B.label φ tune) e z v j).2) / 2
            else 0) +
           (if (A.carriers φ tune).slotLabel i + (B.carriers φ tune).slotLabel j = 0 then
              (inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ tune) e z u i).1
                       (realVelocityCoefficients (WeightCarrierTable.integer B.weight B.label φ tune) e z v j).1 -
               inner ℝ (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ tune) e z u i).2
                       (realVelocityCoefficients (WeightCarrierTable.integer B.weight B.label φ tune) e z v j).2) / 2
            else 0)) := by
    intro A B
    unfold MixedPhysicalWeight.observedGram
    rw [physicalGramCoefficients_mean]
    simp only [Fintype.sum_sum_type, jointVelocityLabels, jointLeftVelocity, jointRightVelocity,
      Sum.elim_inl, Sum.elim_inr, Prod.fst_zero, Prod.snd_zero, inner_zero_left, inner_zero_right,
      add_zero, zero_add, sub_zero, zero_div, ite_self, Finset.sum_const_zero]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    congr 1 <;> (split_ifs <;> rfl)
  let W := Y₀.appendModes P
  let J := Fin Y₀.weight.count ⊕ Fin P.weight.count
  let pick : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let cW := W.carriers φ tune
  let cY := Y₀.carriers φ tune
  let cP := P.carriers φ tune
  let tW := WeightCarrierTable.integer W.weight W.label φ tune
  let tY := WeightCarrierTable.integer Y₀.weight Y₀.label φ tune
  let tP := WeightCarrierTable.integer P.weight P.label φ tune
  have hlabL (a : Fin Y₀.weight.count) : cW.slotLabel (some (pick.symm (.inl a))) = Y₀.label a := by
    change Sum.elim Y₀.label P.label (pick (pick.symm (.inl a))) = Y₀.label a
    rw [pick.apply_symm_apply]; rfl
  have hlabR (b : Fin P.weight.count) : cW.slotLabel (some (pick.symm (.inr b))) = P.label b := by
    change Sum.elim Y₀.label P.label (pick (pick.symm (.inr b))) = P.label b
    rw [pick.apply_symm_apply]; rfl
  have hvelL (a : Fin Y₀.weight.count) (w : X) :
      realVelocityCoefficients tW e z w (some (pick.symm (.inl a))) =
        realVelocityCoefficients tY e z w (some a) := by
    have hre : W.weight.realField (pick.symm (.inl a)) = Y₀.weight.realField a := by
      change Sum.elim Y₀.weight.realField P.weight.realField (pick (pick.symm (.inl a))) = _
      rw [pick.apply_symm_apply]; rfl
    have him : W.weight.imagField (pick.symm (.inl a)) = Y₀.weight.imagField a := by
      change Sum.elim Y₀.weight.imagField P.weight.imagField (pick (pick.symm (.inl a))) = _
      rw [pick.apply_symm_apply]; rfl
    have hph : tW.phase (pick.symm (.inl a)) = tY.phase a := by
      change materialIntegerPhase (W.label (pick.symm (.inl a))) φ tune = materialIntegerPhase (Y₀.label a) φ tune
      rw [show W.label (pick.symm (.inl a)) = Y₀.label a from hlabL a]
    unfold realVelocityCoefficients weightFourierVelocity
    simp only [weightPhaseSlot, weightRealSlot, weightImagSlot, hph, hre, him]
  have hvelR (b : Fin P.weight.count) (w : X) :
      realVelocityCoefficients tW e z w (some (pick.symm (.inr b))) =
        realVelocityCoefficients tP e z w (some b) := by
    have hre : W.weight.realField (pick.symm (.inr b)) = P.weight.realField b := by
      change Sum.elim Y₀.weight.realField P.weight.realField (pick (pick.symm (.inr b))) = _
      rw [pick.apply_symm_apply]; rfl
    have him : W.weight.imagField (pick.symm (.inr b)) = P.weight.imagField b := by
      change Sum.elim Y₀.weight.imagField P.weight.imagField (pick (pick.symm (.inr b))) = _
      rw [pick.apply_symm_apply]; rfl
    have hph : tW.phase (pick.symm (.inr b)) = tP.phase b := by
      change materialIntegerPhase (W.label (pick.symm (.inr b))) φ tune = materialIntegerPhase (P.label b) φ tune
      rw [show W.label (pick.symm (.inr b)) = P.label b from hlabR b]
    unfold realVelocityCoefficients weightFourierVelocity
    simp only [weightPhaseSlot, weightRealSlot, weightImagSlot, hph, hre, him]
  have hPnone (w : X) : realVelocityCoefficients tP e z w none = 0 := by
    have h0 : actualVelocity (I := IM) (0 : M → Y) (e.symm z) = 0 := by
      apply ContinuousLinearMap.ext; intro q
      change (tangentSpaceCastModel (𝓡 (criticalDim n)) (0 : Y))
        (mfderiv IM IY (fun _ : M ↦ (0 : Y)) (e.symm z) q) = 0
      rw [mfderiv_const]; simp
    have hvel0 : weightChartVelocity e (0 : M → Y) z w = 0 := by
      unfold weightChartVelocity; rw [h0]; rfl
    unfold realVelocityCoefficients weightFourierVelocity
    simp only [weightPhaseSlot, weightRealSlot, weightImagSlot, hPm, hvel0,
      demodulatedVelocity, Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_add,
      Complex.zero_re, Complex.zero_im, neg_zero]
    ext <;> rfl
  let term (la lb : Key →₀ ℤ) (x y : Y × Y) : ℝ :=
    (if la = lb then (inner ℝ x.1 y.1 + inner ℝ x.2 y.2) / 2 else 0) +
    (if la + lb = 0 then (inner ℝ x.1 y.1 - inner ℝ x.2 y.2) / 2 else 0)
  have hterm_disj {la lb : Key →₀ ℤ} {x y : Y × Y}
      (hl : ∀ k, la (.inr k) = 0) (hr : ∃ k, lb (.inr k) ≠ 0) :
      term la lb x y = 0 := by
    obtain ⟨k, hk⟩ := hr
    have h1 : la ≠ lb := fun h ↦ hk ((hl k).symm.trans (DFunLike.congr_fun h (.inr k)))
    have h2 : la + lb ≠ 0 := fun h ↦ by
      have := DFunLike.congr_fun h (.inr k)
      simp only [Finsupp.add_apply, Finsupp.zero_apply, hl k, zero_add] at this
      exact hk this
    simp [term, h1, h2]
  have hterm_disj' {la lb : Key →₀ ℤ} {x y : Y × Y}
      (hr : ∃ k, la (.inr k) ≠ 0) (hl : ∀ k, lb (.inr k) = 0) :
      term la lb x y = 0 := by
    obtain ⟨k, hk⟩ := hr
    have h1 : la ≠ lb := fun h ↦ hk ((DFunLike.congr_fun h (.inr k)).trans (hl k))
    have h2 : la + lb ≠ 0 := fun h ↦ by
      have := DFunLike.congr_fun h (.inr k)
      simp only [Finsupp.add_apply, Finsupp.zero_apply, hl k, add_zero] at this
      exact hk this
    simp [term, h1, h2]
  rw [hslot W W, hslot Y₀ Y₀, hslot P P]
  have expandW : ∀ f : Option (Fin W.weight.count) → ℝ,
      (∑ i : Option (Fin W.weight.count), f i) =
        f none + (∑ a : Fin Y₀.weight.count, f (some (pick.symm (.inl a)))) +
          (∑ b : Fin P.weight.count, f (some (pick.symm (.inr b)))) := by
    intro f
    rw [Fintype.sum_option, pick.sum_comp (fun p : J ↦ f (some (pick.symm p))),
      Fintype.sum_sum_type, add_assoc]
  rw [expandW]
  simp_rw [expandW]
  have h0R : ∑ b : Fin P.weight.count,
      term (cW.slotLabel none) (cW.slotLabel (some (pick.symm (.inr b))))
        (realVelocityCoefficients tW e z u none)
        (realVelocityCoefficients tW e z v (some (pick.symm (.inr b)))) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by
      rw [hlabR b]
      exact hterm_disj (fun _ ↦ rfl) (hPright b)
  have hLR : ∑ a : Fin Y₀.weight.count, ∑ b : Fin P.weight.count,
      term (cW.slotLabel (some (pick.symm (.inl a)))) (cW.slotLabel (some (pick.symm (.inr b))))
        (realVelocityCoefficients tW e z u (some (pick.symm (.inl a))))
        (realVelocityCoefficients tW e z v (some (pick.symm (.inr b)))) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
      rw [hlabL a, hlabR b]
      exact hterm_disj (hYleft a) (hPright b)
  have hR0 : ∑ b : Fin P.weight.count,
      term (cW.slotLabel (some (pick.symm (.inr b)))) (cW.slotLabel none)
        (realVelocityCoefficients tW e z u (some (pick.symm (.inr b))))
        (realVelocityCoefficients tW e z v none) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by
      rw [hlabR b]
      exact hterm_disj' (hPright b) (fun _ ↦ rfl)
  have hRL : ∑ b : Fin P.weight.count, ∑ a : Fin Y₀.weight.count,
      term (cW.slotLabel (some (pick.symm (.inr b)))) (cW.slotLabel (some (pick.symm (.inl a))))
        (realVelocityCoefficients tW e z u (some (pick.symm (.inr b))))
        (realVelocityCoefficients tW e z v (some (pick.symm (.inl a)))) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun a _ ↦ by
      rw [hlabR b, hlabL a]
      exact hterm_disj' (hPright b) (hYleft a)
  change (term (cW.slotLabel none) (cW.slotLabel none) _ _ +
      (∑ a, term (cW.slotLabel none) (cW.slotLabel (some (pick.symm (.inl a)))) _ _) +
      (∑ b, term (cW.slotLabel none) (cW.slotLabel (some (pick.symm (.inr b)))) _ _)) +
    (∑ a, (term (cW.slotLabel (some (pick.symm (.inl a)))) (cW.slotLabel none) _ _ +
      (∑ a', term (cW.slotLabel (some (pick.symm (.inl a)))) (cW.slotLabel (some (pick.symm (.inl a')))) _ _) +
      (∑ b, term (cW.slotLabel (some (pick.symm (.inl a)))) (cW.slotLabel (some (pick.symm (.inr b)))) _ _))) +
    (∑ b, (term (cW.slotLabel (some (pick.symm (.inr b)))) (cW.slotLabel none) _ _ +
      (∑ a, term (cW.slotLabel (some (pick.symm (.inr b)))) (cW.slotLabel (some (pick.symm (.inl a)))) _ _) +
      (∑ b', term (cW.slotLabel (some (pick.symm (.inr b)))) (cW.slotLabel (some (pick.symm (.inr b')))) _ _))) =
    (∑ i : Option (Fin Y₀.weight.count), ∑ j : Option (Fin Y₀.weight.count),
      term (cY.slotLabel i) (cY.slotLabel j) (realVelocityCoefficients tY e z u i) (realVelocityCoefficients tY e z v j)) +
    (∑ i : Option (Fin P.weight.count), ∑ j : Option (Fin P.weight.count),
      term (cP.slotLabel i) (cP.slotLabel j) (realVelocityCoefficients tP e z u i) (realVelocityCoefficients tP e z v j))
  simp only [Finset.sum_add_distrib, h0R, hLR, hR0, hRL, add_zero, zero_add]
  have hYexpand :
      (∑ i : Option (Fin Y₀.weight.count), ∑ j : Option (Fin Y₀.weight.count),
        term (cY.slotLabel i) (cY.slotLabel j) (realVelocityCoefficients tY e z u i) (realVelocityCoefficients tY e z v j)) =
      (term (cY.slotLabel none) (cY.slotLabel none) (realVelocityCoefficients tY e z u none) (realVelocityCoefficients tY e z v none) +
        ∑ a, term (cY.slotLabel none) (cY.slotLabel (some a)) (realVelocityCoefficients tY e z u none) (realVelocityCoefficients tY e z v (some a))) +
      ((∑ a, term (cY.slotLabel (some a)) (cY.slotLabel none) (realVelocityCoefficients tY e z u (some a)) (realVelocityCoefficients tY e z v none)) +
        ∑ a, ∑ a', term (cY.slotLabel (some a)) (cY.slotLabel (some a')) (realVelocityCoefficients tY e z u (some a)) (realVelocityCoefficients tY e z v (some a'))) := by
    rw [Fintype.sum_option]
    simp_rw [Fintype.sum_option, Finset.sum_add_distrib]
  have hPexpand :
      (∑ i : Option (Fin P.weight.count), ∑ j : Option (Fin P.weight.count),
        term (cP.slotLabel i) (cP.slotLabel j) (realVelocityCoefficients tP e z u i) (realVelocityCoefficients tP e z v j)) =
      ∑ b, ∑ b', term (cP.slotLabel (some b)) (cP.slotLabel (some b'))
        (realVelocityCoefficients tP e z u (some b)) (realVelocityCoefficients tP e z v (some b')) := by
    rw [Fintype.sum_option]
    simp_rw [Fintype.sum_option]
    have h00 : term (cP.slotLabel none) (cP.slotLabel none)
        (realVelocityCoefficients tP e z u none) (realVelocityCoefficients tP e z v none) = 0 := by
      simp [term, hPnone]
    have h0b : ∑ b, term (cP.slotLabel none) (cP.slotLabel (some b))
        (realVelocityCoefficients tP e z u none) (realVelocityCoefficients tP e z v (some b)) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by simp [term, hPnone]
    have hb0 : ∑ b, term (cP.slotLabel (some b)) (cP.slotLabel none)
        (realVelocityCoefficients tP e z u (some b)) (realVelocityCoefficients tP e z v none) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by simp [term, hPnone]
    rw [h00, h0b, zero_add, zero_add, Finset.sum_add_distrib, hb0, zero_add]
  rw [hYexpand, hPexpand]
  have h1 : term (cW.slotLabel none) (cW.slotLabel none) (realVelocityCoefficients tW e z u none)
      (realVelocityCoefficients tW e z v none) =
      term (cY.slotLabel none) (cY.slotLabel none) (realVelocityCoefficients tY e z u none)
        (realVelocityCoefficients tY e z v none) := rfl
  have h2 : (∑ a, term (cW.slotLabel none) (cW.slotLabel (some (pick.symm (.inl a))))
      (realVelocityCoefficients tW e z u none) (realVelocityCoefficients tW e z v (some (pick.symm (.inl a))))) =
      ∑ a, term (cY.slotLabel none) (cY.slotLabel (some a))
        (realVelocityCoefficients tY e z u none) (realVelocityCoefficients tY e z v (some a)) :=
    Finset.sum_congr rfl fun a _ ↦ by rw [hlabL a, hvelL a v]; rfl
  have h3 : (∑ a, term (cW.slotLabel (some (pick.symm (.inl a)))) (cW.slotLabel none)
      (realVelocityCoefficients tW e z u (some (pick.symm (.inl a)))) (realVelocityCoefficients tW e z v none)) =
      ∑ a, term (cY.slotLabel (some a)) (cY.slotLabel none)
        (realVelocityCoefficients tY e z u (some a)) (realVelocityCoefficients tY e z v none) :=
    Finset.sum_congr rfl fun a _ ↦ by rw [hlabL a, hvelL a u]; rfl
  have h4 : (∑ a, ∑ a', term (cW.slotLabel (some (pick.symm (.inl a)))) (cW.slotLabel (some (pick.symm (.inl a'))))
      (realVelocityCoefficients tW e z u (some (pick.symm (.inl a))))
      (realVelocityCoefficients tW e z v (some (pick.symm (.inl a'))))) =
      ∑ a, ∑ a', term (cY.slotLabel (some a)) (cY.slotLabel (some a'))
        (realVelocityCoefficients tY e z u (some a)) (realVelocityCoefficients tY e z v (some a')) :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ by
      rw [hlabL a, hlabL a', hvelL a u, hvelL a' v]; rfl
  have h5 : (∑ b, ∑ b', term (cW.slotLabel (some (pick.symm (.inr b)))) (cW.slotLabel (some (pick.symm (.inr b'))))
      (realVelocityCoefficients tW e z u (some (pick.symm (.inr b))))
      (realVelocityCoefficients tW e z v (some (pick.symm (.inr b'))))) =
      ∑ b, ∑ b', term (cP.slotLabel (some b)) (cP.slotLabel (some b'))
        (realVelocityCoefficients tP e z u (some b)) (realVelocityCoefficients tP e z v (some b')) :=
    Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ by
      rw [hlabR b, hlabR b', hvelR b u, hvelR b' v]; rfl
  rw [h1, h2, h3, h4, h5]

/-- **Exact Stage-2 fourth zero-form shift**: appending a right-register primary `P` to `Y₀`
and a right-containing cross-response `R` to `Z₀` shifts `mixedFourthZeroForm L X₀ Y₀ Z₀` by
`-P.observedGram P` identically, with zero cross terms from `(X₀, R)` or `(Y₀, P)`. -/
theorem mixedFourthZeroForm_right_append {idx : Type*} [Fintype idx]
    (L : MixedPhysicalSite Key idx n M)
    (X₀ Y₀ Z₀ P R : Weight)
    (hXm : X₀.weight.mean = 0) (hPm : P.weight.mean = 0) (hRm : R.weight.mean = 0)
    (hXleft : HasOnlyLeftLabels X₀) (hYleft : HasOnlyLeftLabels Y₀)
    (hPright : HasRightComponent P) (hRright : HasRightComponent R)
    (o : idx) (z u v : X) :
    mixedFourthZeroForm L X₀ (Y₀.appendModes P) (Z₀.appendModes R) o z u v =
      mixedFourthZeroForm L X₀ Y₀ Z₀ o z u v -
        P.observedGram P (L.phase o) (L.wavelength o) (L.chart o) z u v := by
  let g (A B : Weight) (p q : X) := A.observedGram B (L.phase o) (L.wavelength o) (L.chart o) z p q
  have hread (A B C : Weight) :
      mixedFourthZeroForm L A B C o z u v = -(g A C u v + g C A u v + g B B u v) := by
    have h1 := mixed_fourth_zero_read L A B C o z u v
    exact h1.trans (by
      change -(formalTrigMean _ + formalTrigMean _ + formalTrigMean _) = _
      rfl)
  rw [hread X₀ (Y₀.appendModes P) (Z₀.appendModes R), hread X₀ Y₀ Z₀]
  have hXR : g X₀ (Z₀.appendModes R) u v = g X₀ Z₀ u v :=
    observedGram_append_disjoint_right X₀ Z₀ R hXm hRm hXleft hRright
      (L.phase o) (L.wavelength o) (L.chart o) z u v
  have hRX : g (Z₀.appendModes R) X₀ u v = g Z₀ X₀ u v := by
    have ht1 : g (Z₀.appendModes R) X₀ u v = g X₀ (Z₀.appendModes R) v u :=
      physicalGram_zero_transpose _ _ _ _ _ _
    have ht2 : g Z₀ X₀ u v = g X₀ Z₀ v u :=
      physicalGram_zero_transpose _ _ _ _ _ _
    rw [ht1, ht2]
    exact observedGram_append_disjoint_right X₀ Z₀ R hXm hRm hXleft hRright
      (L.phase o) (L.wavelength o) (L.chart o) z v u
  have hYP : g (Y₀.appendModes P) (Y₀.appendModes P) u v = g Y₀ Y₀ u v + g P P u v :=
    observedGram_append_self_split Y₀ P hPm hYleft hPright
      (L.phase o) (L.wavelength o) (L.chart o) z u v
  rw [hXR, hRX, hYP]
  ring

/-- Global chart-bilinear identity corresponding to `mixedFourthZeroForm_right_append`. -/
theorem mixedFourthZeroTensor_right_append {idx : Type*} [Fintype idx]
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (X₀ Y₀ Z₀ P R : Weight)
    (hXm : X₀.weight.mean = 0) (hPm : P.weight.mean = 0) (hRm : R.weight.mean = 0)
    (hXleft : HasOnlyLeftLabels X₀) (hYleft : HasOnlyLeftLabels Y₀)
    (hPright : HasRightComponent P) (hRright : HasRightComponent R)
    (o : idx) (z u v : X) (hz : z ∈ (site.chart o).target) :
    let L := site.withMaterialPhases phase wave
    chartBilinCoefficient (L.chart o) (mixedFourthZeroTensor L X₀ (Y₀.appendModes P) (Z₀.appendModes R)).val u v z =
      chartBilinCoefficient (L.chart o) (mixedFourthZeroTensor L X₀ Y₀ Z₀).val u v z -
        P.observedGram P (L.phase o) (L.wavelength o) (L.chart o) z u v := by
  intro L
  change (chartTensorField (L.chart o) (mixedFourthZeroTensor L X₀ (Y₀.appendModes P) (Z₀.appendModes R)).val z) u v =
    (chartTensorField (L.chart o) (mixedFourthZeroTensor L X₀ Y₀ Z₀).val z) u v -
      P.observedGram P (L.phase o) (L.wavelength o) (L.chart o) z u v
  rw [mixed_fourth_zero_tensor_chart site phase wave X₀ (Y₀.appendModes P) (Z₀.appendModes R) o z hz,
      mixed_fourth_zero_tensor_chart site phase wave X₀ Y₀ Z₀ o z hz]
  exact mixedFourthZeroForm_right_append L X₀ Y₀ Z₀ P R
    hXm hPm hRm hXleft hYleft hPright hRright o z u v

end RightRegisterAndCrossGram

/-! ## Section 2: Arbitrary-Target Refinement Tower & Stage-2 `MaterialGridMeanData` -/

section ArbitraryTargetRefinement

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  {idx : Type*} [Fintype idx] [DecidableEq idx]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Site" => MixedPhysicalSite Key idx n M
local notation "Tensor" => SymmetricTensorSection (I := IM) (M := M)
local notation "Pos" => {s : ℝ // 0 < s}

/-- Generalization of `PhysicalBand.realize_bands` from `site.demand` to ANY initial symmetric
tensor `T₀ : Tensor` satisfying `Priced site T₀ (order 0) (width 0) C`. -/
theorem realize_bands_from {depth : ℕ} (positive : 0 < depth) (site : Site)
    (T₀ : Tensor) (r : ℝ) (pos : 0 < r) (C : ℝ)
    (order : Fin (depth + 1) → ℕ) (width : Fin (depth + 1) → Pos)
    (keep : Fin depth → Tensor → PhysicalBand n M → Prop)
    (initial : Priced site T₀ (order 0) (width 0) C)
    (step : ∀ i : Fin depth, ∀ T : Tensor,
      Priced site T (order i.castSucc) (width i.castSucc) (if i.val = 0 then C else 1) →
      ∃ P : PhysicalBand n M, keep i T P ∧
        Priced site (P.defect site T) (order i.succ) (width i.succ) r) :
    ∃ T : Fin (depth + 1) → Tensor, ∃ family : Fin depth → PhysicalBand n M,
      T 0 = T₀ ∧
      (∀ i, Priced site (T i) (order i) (width i) (if i.val = 0 then C else 1)) ∧
      (∀ i : Fin depth, keep i (T i.castSucc) (family i)) ∧
      (∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
      Priced site (T (Fin.last depth)) (order (Fin.last depth)) (width (Fin.last depth)) 1 := by
  let State := fun i : Fin (depth + 1) ↦
    {T : Tensor // Priced site T (order i) (width i) (if i.val = 0 then C else 1)}
  have run (i : Fin depth) (state : State i.castSucc) := step i state.val state.property
  choose band charge using run
  let next := fun (i : Fin depth) (state : State i.castSucc) ↦
    (⟨renormalize ((band i state).defect site state.val) r, by
      simp only [Fin.val_succ, Nat.succ_ne_zero, ite_false]
      exact reduce_price _ _ _ _ _ pos (charge i state).2⟩ : State i.succ)
  let seq := Fin.induction (motive := State) ⟨T₀, by simpa using initial⟩ next
  let T := fun i ↦ (seq i).val
  let family := fun i : Fin depth ↦ band i (seq i.castSucc)
  refine ⟨T, family, rfl, (fun i ↦ (seq i).property), fun i ↦ (charge i (seq i.castSucc)).1, ?_, ?_⟩
  · intro i
    change (seq i.succ).val = (next i (seq i.castSucc)).val
    simp only [seq, Fin.induction_succ]
  · simpa only [Fin.val_last, positive.ne', ite_false] using (seq (Fin.last depth)).property

/-- Scale every `QuarticMeanField` in a finite family by a constant `A : ℝ`. -/
def scaleMeans {cnt : ℕ} (A : ℝ) (means : Fin cnt → QuarticMeanField n M) :
    Fin cnt → QuarticMeanField n M :=
  fun l ↦ ⟨A • (means l).field, contMDiff_const_rescale _ (means l).smooth _⟩

theorem finiteNormalMean_scaleMeans {cnt : ℕ} (A : ℝ) (means : Fin cnt → QuarticMeanField n M) :
    (finiteNormalMean Finset.univ (scaleMeans A means)).field =
      A • (finiteNormalMean Finset.univ means).field := by
  funext x
  change (∑ l ∈ Finset.univ, (scaleMeans A means l).field) x =
    A • (∑ l ∈ Finset.univ, (means l).field) x
  simp only [Finset.sum_apply, scaleMeans, Pi.smul_apply, Finset.smul_sum]

/-- Exact scaled telescoping identity for ANY initial tensor `T₀`, scaled by `A > 0`
into `P := totalRight family (fun i ↦ A * r^i)` and `M_fine := scaleMeans A (means family s)`. -/
theorem arbitrary_target_band_telescope {depth : ℕ}
    (site : Site) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (T₀ : Tensor) (T : Fin (depth + 1) → Tensor) (family : Fin depth → PhysicalBand n M)
    (r A : ℝ) (hr : 0 < r) (hA : 0 < A)
    (hT0 : T 0 = T₀)
    (hstep : ∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) r)
    (a : idx) (z u v : X) :
    let L := site.withMaterialPhases phase wave
    let s := fun i : Fin depth ↦ r ^ i.val
    let P := totalRight family (fun i ↦ A * s i)
    let M_fine := finiteNormalMean Finset.univ (scaleMeans A (PhysicalBand.means family s))
    (A * quarticPacketComponent (L.chart a) u v T₀.val z -
      P.observedGram P (L.phase a) (L.wavelength a) (L.chart a) z u v) -
      quarticPacketComponent (L.chart a) u v (linearStrain (I := IM) L.slope L.G M_fine.field) z =
      (A * r ^ depth) * quarticPacketComponent (L.chart a) u v (T (Fin.last depth)).val z := by
  intro L s P M_fine
  let entry := fun i : Fin (depth + 1) ↦ quarticPacketComponent (site.chart a) u v (T i).val z
  have htel := residual_telescope r entry
    (fun i ↦ (family i).energy (site.chart a) z u v +
      (family i).strain site.G site.slope (site.chart a) z u v)
    (fun i ↦ by
      dsimp only [entry]
      rw [hstep i]
      exact PhysicalBand.update (family i) site (T i.castSucc) r hr a z u v)
  have hPdiag : P.observedGram P (L.phase a) (L.wavelength a) (L.chart a) z u v =
      A * ∑ i : Fin depth, r ^ i.val * (family i).energy (site.chart a) z u v := by
    rw [totalRight_diagonal family (fun i ↦ A * s i) (fun i ↦ mul_nonneg hA.le (pow_nonneg hr.le _))]
    simp only [s, mul_assoc, ← Finset.mul_sum]
    rfl
  have hMstrain :
      quarticPacketComponent (L.chart a) u v (linearStrain (I := IM) L.slope L.G M_fine.field) z =
      A * ∑ i : Fin depth, r ^ i.val * (family i).strain site.G site.slope (site.chart a) z u v := by
    have hsm := finiteNormalMean_scaleMeans A (PhysicalBand.means family s)
    dsimp only [M_fine]
    rw [hsm]
    have hscale := primary_strain_smul L.G (finiteNormalMean Finset.univ (PhysicalBand.means family s)).field
      (finiteNormalMean Finset.univ (PhysicalBand.means family s)).smooth L.slope A (L.chart a) u v z
    rw [hscale]
    exact congrArg (A * ·) (PhysicalBand.normal_sum family s site.G site.slope (site.chart a) z u v)
  have h0 : entry 0 = quarticPacketComponent (L.chart a) u v T₀.val z := by
    dsimp only [entry]; rw [hT0]; rfl
  rw [hPdiag, hMstrain, ← h0]
  simp only [mul_add, Finset.sum_add_distrib] at htel
  have htel' := congrArg (A * ·) htel
  change A * quarticPacketComponent (site.chart a) u v (T 0).val z -
      A * ∑ i : Fin depth, r ^ i.val * (family i).energy (site.chart a) z u v -
      A * ∑ i : Fin depth, r ^ i.val * (family i).strain site.G site.slope (site.chart a) z u v =
    (A * r ^ depth) * quarticPacketComponent (site.chart a) u v (T (Fin.last depth)).val z
  dsimp only [entry] at htel'
  linarith only [htel']

/-- Convert any `CommonGridFourthNormalMeans` directly into `MaterialGridMeanData ... 2`
for ARBITRARY `rates : Fin 3 → MixedInverseRates` (exact analog of `CommonGridFourthNormalMeans.materialMean`). -/
def materialGridMeanData_of_fourthMeans [T2Space M] [CompactSpace M]
    {q : ℕ} {J F : Type*} {S : Type} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (stage m : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (U V Z : Weight)
    (H : CommonGridFourthNormalMeans cost site phase wave stage m U V Z) :
    MaterialGridMeanData (q := q) stress dual basis site phase wave stage m rates cost U V Z 2 := by
  classical
  let L := site.withMaterialPhases phase wave
  have fourth : (Real.sqrt site.amplitude) ^ 4 = site.amplitude ^ 2 := by
    calc
      (Real.sqrt site.amplitude) ^ 4 = ((Real.sqrt site.amplitude) ^ 2) ^ 2 := by ring
      _ = site.amplitude ^ 2 := by rw [Real.sq_sqrt site.positive.le]
  have smoothG : ContMDiff IM IY ∞ L.G :=
    (show ContDiff ℝ ∞ (fun w : Y ↦ (L.scale : ℝ)⁻¹ • w) from
      contDiff_id.const_smul ((L.scale : ℝ)⁻¹)).contMDiff.comp L.smooth
  refine {
    count := H.count, summands := H.means,
    value := fun _ _ ↦ (cost.meanMovement 2 : ℝ) * site.amplitude ^ (-(1 / 40 : ℝ)) * L.δ ^ (-9 / 2 : ℝ),
    error := fun _ _ _ ↦ (cost.meanError 2 : ℝ) * site.amplitude ^ (1 / 8 : ℝ),
    movement := H.movement, remaining := ?_, paidPosition := ?_, paidError := ?_, jets := ?_ }
  · intro a z hz k hk v w
    obtain ⟨O, read, opened, hit, seen⟩ := H.reading a z hz
    obtain ⟨jet⟩ := H.strainError a z hz k hk v w
    let continuum := chartBilinCoefficient (L.chart a) (mixedFourthZeroTensor L U V Z).val v w
    let err := ((cost.meanError 2 : ℝ) * site.amplitude ^ (1 / 8 : ℝ)) * (‖v‖ * ‖w‖)
    refine ⟨O, read, continuum, 0, err, opened, hit, fun l _ ↦ seen l, (zero_add _).le, ?_, ?_⟩
    · let rem := fun y ↦ (mixedChartLift L U V Z 2).formalMean a (L.chart a) v w y - continuum y
      have eq : EqOn rem (0 : X → ℝ) (L.chart a).target := fun y hy ↦
        sub_eq_zero.mpr (mixed_fourth_zero_tensor_mean site phase wave U V Z a y v w hy).symm
      have ht : z ∈ (L.chart a).target :=
        nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff a) _ _ hz
      refine ⟨⟨(L.chart a).target, (L.chart a).open_target, ht, ?_, ?_⟩⟩
      · exact (show ContDiffOn ℝ k (0 : X → ℝ) (L.chart a).target from contDiffOn_const).congr eq z ht
      · rw [eq.iteratedFDerivWithin (𝕜 := ℝ) k ht, iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero, mul_zero]
    · let W := jet.window ∩ O
      have openW : IsOpen W := jet.isOpen.inter opened
      have memW : z ∈ W := ⟨jet.mem, hit⟩
      have maximal : L.chart a ∈ maximalAtlas IM ∞ M :=
        nativeChart_mem_maximalAtlas (L.atlas.smoothChart a) (L.center a) L.scale
      have same : EqOn (fun y ↦ continuum y - ∑ l, read l v w y)
          (fun y ↦ continuum y - quarticPacketComponent (L.chart a) v w
            (linearStrain (I := IM) L.slope L.G (finiteNormalMean Finset.univ H.means).field) y) W := by
        intro y hy
        have terms (l : Fin H.count) (_ : l ∈ (Finset.univ : Finset (Fin H.count))) :=
          (seen l).eq_strain smoothG maximal L.slope_ne opened y hy.2 v w
        have total := (finite_normal_mean_strain Finset.univ H.means L.G L.slope).2
          ((L.chart a).symm y) (inverseChartTangent (L.chart a) y v) (inverseChartTangent (L.chart a) y w)
        exact congrArg (fun x : ℝ ↦ continuum y - x) (total.trans (Finset.sum_congr rfl terms)).symm
      refine ⟨⟨W, openW, memW, ?_, ?_⟩⟩
      · exact (jet.reg.mono (show W ⊆ jet.window from Set.inter_subset_left)).congr_of_mem
          (fun _ hy ↦ same hy) memW
      · rw [same.iteratedFDerivWithin (𝕜 := ℝ) k memW]
        exact jet.restrict_bound openW memW
  · intro a z hz
    change (Real.sqrt site.amplitude) ^ 4 * _ ≤ (cost.meanMovement 2 : ℝ) *
      (site.amplitude ^ (((3 : ℝ) + 1) / 2 - 1 / 40) * L.δ ^ (-3 * (3 : ℝ) / 2))
    apply le_of_eq
    rw [fourth, show ((3 : ℝ) + 1) / 2 - 1 / 40 = 2 + (-(1 / 40 : ℝ)) by norm_num,
      show -3 * (3 : ℝ) / 2 = -9 / 2 by norm_num, Real.rpow_add site.positive, Real.rpow_two]
    ring
  · intro a z hz k hk
    change (Real.sqrt site.amplitude) ^ 4 * _ ≤ (cost.meanError 2 : ℝ) * site.amplitude ^ (2 + 1 / 8 : ℝ)
    apply le_of_eq
    rw [fourth, Real.rpow_add site.positive, Real.rpow_two]
    ring
  · intro l impossible
    have atEnd : l.val = 2 := congrArg Fin.val impossible
    have lt := l.isLt
    omega

variable [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]

/-- **Arbitrary-target refinement tower (`refinement_band_of_priced_tensor`)**:
runs `depth` refinement steps starting from ANY symmetric tensor `T₀ : Tensor` satisfying
`Priced site T₀ (historyGrade depth N_out need 0) v C₀`, at a pre-state amplitude cap `limit`,
returning:
- `T : Fin (depth + 1) → Tensor` with `T 0 = T₀` and `T (Fin.last depth)` unit-`Priced` at `(N_out, d (Fin.last depth))`;
- `family : Fin depth → PhysicalBand n M` preserving `keep i (T i.castSucc) (family i)`;
- `SpatialNormalMeanSources ... (PhysicalBand.means family s) 0` (at `N_mean := quarticFeedbackBase m_par d₃ 0`). -/
theorem refinement_band_of_priced_tensor
    {stage m_par q depth N_out : ℕ} {J F : Type*} {S : Type}
    [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (hdepth : 0 < depth)
    (need : ℕ → ℕ) (quote : Fin depth → ℝ)
    (radius C : ℝ) (cn : 0 ≤ C)
    (hloss0 : (cost.mean 0).loss = 0) :
    let N_mean := quarticFeedbackBase m_par (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
    let par := pricedGridParameters (κ := Key) (q := q) stress dual basis atlas win stage m_par rates cost
    let grade := historyGrade depth N_out need
    ∃ limit : Pos,
      ∀ (centers : idx → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
        (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
        (F₀ : M → Y) (sm : ContMDiff IM IY ∞ F₀)
        (μ L α ρ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
        (p : PhysicalIterationState (n := n) (M := M))
        (phase : idx → Key → X → ℝ) (tune : idx → Key → ℝ),
      ∀ Q : ℕ, PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L α ρ stage Q p →
      ∀ order : ℕ, order ≤ Q →
      PhysicalIterationStandard atlas centers scale hs blocks g F₀ ((scale : ℝ) * μ) stage p →
      (blocks stage).ε = blockExponent stage / 2048 → p.amplitude ≤ (limit : ℝ) →
      let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ mp unit stage
        par.β par.beta_pos.le par.fine_width p phase tune
      let h := site.amplitude
      let r := h ^ (blockExponent stage / 4096)
      let s := fun i : Fin depth ↦ r ^ i.val
      let v : Pos := ⟨Real.sqrt (h ^ blockExponent stage),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let d := fun i : Fin (depth + 1) ↦ (⟨bandWidth par depth h i.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
      grade 0 ≤ order →
      ∀ (T₀ : Tensor) (C₀ : ℝ), Priced site T₀ (grade 0) v C₀ →
      ∀ (keep : Fin depth → Tensor → PhysicalBand n M → Prop),
      (∀ i : Fin depth, N_out + 3 ≤ grade i.castSucc → need (grade i.succ) ≤ grade i.castSucc →
        8 * (grade i.succ + 1) + 1 + 1 ≤ order → grade i.castSucc ≤ order →
        ∀ T : Tensor, Priced site T (grade i.castSucc) (d i.castSucc)
          (if i.val = 0 then C₀ else 1) →
        ∃ P : PhysicalBand n M, keep i T P ∧
          Nonempty (LocalNormals S site P (N_mean + 2) v (((cost.mean 0).coefficient : ℝ) / 2)) ∧
          SolvedGrid.{0, _, _, 0} S par (grade i.succ) order radius C L α (quote i) site T (d i.succ) P) →
      ∃ T : Fin (depth + 1) → Tensor, ∃ family : Fin depth → PhysicalBand n M,
        T 0 = T₀ ∧
        (∀ i : Fin depth, keep i (T i.castSucc) (family i)) ∧
        (∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
        Priced site (T (Fin.last depth)) N_out (d (Fin.last depth)) 1 ∧
        site.δ ≤ (d (Fin.last depth) : ℝ) ∧
        ∀ (phase' : Key → M → ℝ) (tune' : Key → ℝ),
          Nonempty (SpatialNormalMeanSources (q := q) stress dual basis site phase' tune'
            stage m_par rates cost (0 : Fin 2).castSucc
            (Fintype.card (NormalIndex family)) (PhysicalBand.means family s) 0) := by
  intro N_mean par grade
  have hAngle : par.η < blockExponent stage / 400000 :=
    (history_priced_reserve (κ := Key) (q := q) stress dual basis atlas win stage m_par rates cost).1
  obtain ⟨hlast, hhigh⟩ := history_grade depth N_out need
  obtain ⟨gate, grid⟩ := installed_grid_at (S := S) (M := M) (idx := idx) par hAngle radius C cn
  obtain ⟨limit, early⟩ := refinement_gate stage quote (fun _ ↦ gate)
  refine ⟨limit, ?_⟩
  intro centers scale hs blocks g F₀ sm μ L α ρ mp unit floor p phase tune
    Q source order le std exp small site h r s v d start T₀ C₀ base keep generate
  obtain ⟨unitH, smallR, slots⟩ := early h p.positive small
  have rp : 0 < r := Real.rpow_pos_of_pos site.positive _
  have head : d 0 = v := Subtype.ext (band_endpoints (h := h) par hdepth).1
  let occupied := fun (i : Fin depth) (T : Tensor) (P : PhysicalBand n M) ↦
    keep i T P ∧ Nonempty (LocalNormals S site P (N_mean + 2) v (((cost.mean 0).coefficient : ℝ) / 2))
  obtain ⟨T, family, hT0, _, hgood, heq, hterm⟩ :=
    realize_bands_from hdepth site T₀ r rp C₀ grade d occupied (head.symm ▸ base) (by
      intro i Q_cur inRange
      have hcarry : grade i.castSucc ≤ order := (hhigh i).2.2.2.trans start
      have hbud : 8 * (grade i.succ + 1) + 1 + 1 ≤ order := (hhigh i).2.2.1.trans hcarry
      obtain ⟨P, hok, hnorm, hsolved⟩ := generate i (hhigh i).1 (hhigh i).2.1 hbud hcarry Q_cur inRange
      refine ⟨P, ⟨hok, hnorm⟩, ?_⟩
      have hwidth : (d i.succ : ℝ) ≤ Real.sqrt (h ^ blockExponent stage) :=
        (band_range par hdepth p.positive unitH i.succ.val (Nat.le_of_lt_succ i.succ.isLt)).2.2.1
      have happlied := grid atlas win centers scale hs blocks g F₀ sm μ L α ρ mp unit floor p phase
        tune Q source order le std exp (slots i).1 (grade i.succ) hbud (quote i) Q_cur (d i.succ) P
        hwidth hsolved
      intro j
      exact (happlied j).increase (slots i).2)
  have hfine : site.δ ≤ (d (Fin.last depth) : ℝ) := by
    unfold MixedPhysicalSite.δ
    exact (band_range par hdepth site.positive site.small depth le_rfl).2.1
  have hterm' : Priced site (T (Fin.last depth)) N_out (d (Fin.last depth)) 1 := by
    rwa [hlast] at hterm
  refine ⟨T, family, hT0, fun i ↦ (hgood i).1, heq, hterm', hfine, ?_⟩
  intro phase' tune'
  let paid := fun i ↦ Classical.choice (hgood i).2
  exact local_price_total (q := q) (stage := stage) (m := m_par)
    stress dual basis site phase' tune' rates cost family s
    (fun _ ↦ ((cost.mean 0).coefficient : ℝ) / 2)
    (geometric_charge depth rp.le smallR (cost.mean 0).coefficient.property) hloss0 paid

/-- Build a Stage-2 `CommonGridFourthNormalMeans` and `MaterialGridMeanData ... 2` directly
from a scaled arbitrary-target refinement tower solving `renormalize (mixedFourthZeroTensor live X Y Z) A_tight`
with `P := totalRight family (fun i ↦ A_tight * s i)` and `M_fine := scaleMeans A_tight (means family s)`! -/
theorem stage2_fourth_mean_of_refinement_tower
    {stage m_par m_exit q : ℕ} {J F : Type*} {S : Type}
    [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (horder : m_exit ≤ quarticFeedbackBase m_par (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc)
    (hloss0 : (cost.mean 0).loss = 0)
    (hparExp : site.exponent = blockExponent stage +
      2 * (pricedGridParameters (κ := Key) (q := q) stress dual basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ stage m_par rates cost).β)
    (L_A : ℝ≥0)
    (hLA : (L_A : ℝ) * ((pricedGridParameters (κ := Key) (q := q) stress dual basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ stage m_par rates cost).β +
        (pricedGridParameters (κ := Key) (q := q) stress dual basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ stage m_par rates cost).η) < blockExponent stage / 300)
    (hmovCap :
      (((quarticFeedbackBase m_par (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + 3 : ℕ) : ℝ) *
        ((cost.mean 0).coefficient : ℝ)) *
        site.amplitude ^ (-2 * ((L_A : ℝ) *
          ((pricedGridParameters (κ := Key) (q := q) stress dual basis site.atlas
            ⟨site.window, site.closed, site.inside⟩ stage m_par rates cost).β +
          (pricedGridParameters (κ := Key) (q := q) stress dual basis site.atlas
            ⟨site.window, site.closed, site.inside⟩ stage m_par rates cost).η))) ≤
        (cost.meanMovement 2 : ℝ) * site.amplitude ^ (-(1 / 40 : ℝ)))
    (herr1 : 1 ≤ (cost.meanError 2 : ℝ))
    (X₀ Y₀ Z₀ R : Weight)
    (hXm : X₀.weight.mean = 0) (hRm : R.weight.mean = 0)
    (hXleft : HasOnlyLeftLabels X₀) (hYleft : HasOnlyLeftLabels Y₀) (hRright : HasRightComponent R)
    (T : Fin (stage2RefinementDepth stage + 1) → Tensor)
    (family : Fin (stage2RefinementDepth stage) → PhysicalBand n M) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let par := pricedGridParameters (κ := Key) (q := q) stress dual basis site.atlas win stage m_par rates cost
    let τ := par.β + par.η
    let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
    let r := site.amplitude ^ (blockExponent stage / 4096)
    let s := fun i : Fin (stage2RefinementDepth stage) ↦ r ^ i.val
    let L := site.withMaterialPhases phase wave
    let P := totalRight family (fun i ↦ A_tight * s i)
    let d_last : Pos := ⟨bandWidth par (stage2RefinementDepth stage) site.amplitude
      (stage2RefinementDepth stage), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    T 0 = renormalize (mixedFourthZeroTensor L X₀ Y₀ Z₀) A_tight →
    (∀ i : Fin (stage2RefinementDepth stage),
      T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) →
    Priced site (T (Fin.last (stage2RefinementDepth stage))) m_exit d_last 1 →
    site.δ ≤ (d_last : ℝ) →
    SpatialNormalMeanSources (q := q) stress dual basis site phase wave stage m_par rates cost
      (0 : Fin 2).castSucc (Fintype.card (NormalIndex family)) (PhysicalBand.means family s) 0 →
    Nonempty (CommonGridFourthNormalMeans cost site phase wave stage m_exit X₀ (Y₀.appendModes P) (Z₀.appendModes R)) ∧
    Nonempty (MaterialGridMeanData (q := q) stress dual basis site phase wave stage m_exit rates cost
      X₀ (Y₀.appendModes P) (Z₀.appendModes R) 2) := by
  intro win par τ A_tight r s L P d_last hT0 hstep hterm hfine hsrc
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hApos : 0 < A_tight := mul_pos (Real.rpow_pos_of_pos hδpos _) (Real.rpow_pos_of_pos site.positive _)
  have hrpos : 0 < r := Real.rpow_pos_of_pos site.positive _
  let means₀ := PhysicalBand.means family s
  let means_fine := scaleMeans A_tight means₀
  let N_par := quarticFeedbackBase m_par (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
  have hbroad := (SpatialNormalMeanSources.broad_movement_bound (q := q) stress dual basis
    site phase wave stage m_par rates cost means₀ hsrc hparExp hloss0).1
  have hG_smooth : ContMDiff IM IY ∞ L.G :=
    (show ContDiff ℝ ∞ (fun w : Y ↦ (L.scale : ℝ)⁻¹ • w) from
      contDiff_id.const_smul ((L.scale : ℝ)⁻¹)).contMDiff.comp L.smooth
  have hmax : ∀ b : idx, L.chart b ∈ maximalAtlas IM ∞ M := fun b ↦
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale
  have hmov : ∀ a z, z ∈ L.obs a →
      meanObservationPrice ((finiteNormalMean Finset.univ means_fine).field ∘ ((L.chart a).symm : X → M))
        z (quarticFeedbackBase m_exit (nativeGridFeedbackDepth n stage) 2) L.δ ≤
        (cost.meanMovement 2 : ℝ) * site.amplitude ^ (-(1 / 40 : ℝ)) * L.δ ^ (-9 / 2 : ℝ) := by
    intro a z hz
    have hbaseEq : quarticFeedbackBase m_exit (nativeGridFeedbackDepth n stage) 2 = m_exit := by
      simp [quarticFeedbackBase]
    rw [hbaseEq]
    have hzt : z ∈ (L.chart a).target :=
      nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff a) (L.center a) L.scale hz
    have hf_smooth : ContDiffOn ℝ ∞ ((finiteNormalMean Finset.univ means₀).field ∘ ((L.chart a).symm : X → M))
        (L.chart a).target :=
      ((finiteNormalMean Finset.univ means₀).smooth.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (hmax a))).contDiffOn
    have hcomp : ((finiteNormalMean Finset.univ means_fine).field ∘ ((L.chart a).symm : X → M)) =
        fun x ↦ A_tight • ((finiteNormalMean Finset.univ means₀).field ((L.chart a).symm x)) := by
      funext x
      change (finiteNormalMean Finset.univ (scaleMeans A_tight means₀)).field ((L.chart a).symm x) = _
      rw [finiteNormalMean_scaleMeans]
      rfl
    rw [hcomp, meanObservationPrice_const_smul _ (L.chart a).open_target hzt m_exit L.δ A_tight hApos.le hf_smooth]
    have hmono := meanObservationPrice_mono
      ((finiteNormalMean Finset.univ means₀).field ∘ ((L.chart a).symm : X → M))
      z horder hδpos.le
    have hM0 := hmono.trans (hbroad a z hz)
    have hC0 : A_tight * (((((N_par + 3 : ℕ) : ℝ≥0) * (cost.mean 0).coefficient : ℝ≥0) : ℝ) * L.δ ^ (-3 / 2 : ℝ)) =
        ((((N_par + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)) *
          site.amplitude ^ (-2 * ((L_A : ℝ) * τ))) * L.δ ^ (-9 / 2 : ℝ) := by
      dsimp only [A_tight, L, MixedPhysicalSite.withMaterialPhases]
      simp only [NNReal.coe_mul, NNReal.coe_natCast]
      have hδexp : site.δ ^ (-3 : ℝ) * site.δ ^ (-3 / 2 : ℝ) = site.δ ^ (-9 / 2 : ℝ) := by
        rw [← Real.rpow_add hδpos]; congr 1; ring
      have h2LA : -2 * (L_A : ℝ) * τ = -2 * ((L_A : ℝ) * τ) := by ring
      rw [h2LA]
      calc
        site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * ((L_A : ℝ) * τ)) *
            (((N_par : ℝ) + 3) * (cost.mean 0).coefficient * site.δ ^ (-3 / 2 : ℝ))
            = (((N_par : ℝ) + 3) * (cost.mean 0).coefficient *
                site.amplitude ^ (-2 * ((L_A : ℝ) * τ))) * (site.δ ^ (-3 : ℝ) * site.δ ^ (-3 / 2 : ℝ)) := by ring
        _ = _ := by rw [hδexp]
    calc
      A_tight * meanObservationPrice ((finiteNormalMean Finset.univ means₀).field ∘ ((L.chart a).symm : X → M)) z m_exit L.δ
          ≤ A_tight * (((((N_par + 3 : ℕ) : ℝ≥0) * (cost.mean 0).coefficient : ℝ≥0) : ℝ) * L.δ ^ (-3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hM0 hApos.le
      _ = ((((N_par + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)) *
            site.amplitude ^ (-2 * ((L_A : ℝ) * τ))) * L.δ ^ (-9 / 2 : ℝ) := hC0
      _ ≤ (cost.meanMovement 2 : ℝ) * site.amplitude ^ (-(1 / 40 : ℝ)) * L.δ ^ (-9 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hmovCap (Real.rpow_nonneg hδpos.le _)
  have hread : ∀ a z, z ∈ L.obs a →
      ∃ (O : Set X) (read : Fin (Fintype.card (NormalIndex family)) → X → X → X → ℝ),
        IsOpen O ∧ z ∈ O ∧ ∀ l, NormalMeanReading L.G (L.chart a) L.slope (means_fine l) O (read l) := by
    intro a z hz
    have hzt : z ∈ (L.chart a).target :=
      nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff a) (L.center a) L.scale hz
    let charts_scaled := fun l ↦ scaleChart (hsrc.chart l) A_tight
    have hsupp : ∀ l, tsupport (means_fine l).field ⊆ (L.chart (hsrc.owner l)).symm '' (charts_scaled l).support := by
      intro l
      exact (tsupport_smul_subset_right (fun _ : M ↦ A_tight) _).trans (hsrc.support l)
    have hgerm : ∀ l y, y ∈ (charts_scaled l).domain →
        (means_fine l).field ∘ ((L.chart (hsrc.owner l)).symm : X → M) =ᶠ[𝓝 y] (charts_scaled l).position := by
      intro l y hy
      filter_upwards [hsrc.germ l y hy] with x hx
      change A_tight • (means₀ l).field ((L.chart (hsrc.owner l)).symm x) = (scaleChart (hsrc.chart l) A_tight).position x
      rw [scale_position]
      exact congrArg (A_tight • ·) hx
    have hann : ∀ l y, y ∈ (charts_scaled l).domain →
        ∀ q' ∈ ((charts_scaled l).row y).ker, (charts_scaled l).forcing y q' = 0 := by
      intro l y hy q' hq'
      change A_tight * (hsrc.chart l).forcing y q' = 0
      rw [hsrc.kernel l y hy q' hq', mul_zero]
    obtain ⟨O, read, hO, hzO, _, hreads⟩ := exists_observer_normal_readings_of_placed
      (hG_smooth.of_le (by simp)) (fun l ↦ L.chart (hsrc.owner l)) (fun l ↦ hmax (hsrc.owner l))
      hsrc.rank charts_scaled means_fine hsupp hgerm hann (L.chart a) (hmax a) z hzt
    exact ⟨O, read, hO, hzO, hreads⟩
  have hstrain : ∀ a z, z ∈ L.obs a → ∀ k ≤ quarticFeedbackBase m_exit (nativeGridFeedbackDepth n stage) 2,
      ∀ u v : X, Nonempty (QuarticComponentJet (fun y ↦
        chartBilinCoefficient (L.chart a) (mixedFourthZeroTensor L X₀ (Y₀.appendModes P) (Z₀.appendModes R)).val u v y -
          quarticPacketComponent (L.chart a) u v (linearStrain (I := IM) L.slope L.G
            (finiteNormalMean Finset.univ means_fine).field) y) z k L.δ
        (((cost.meanError 2 : ℝ) * site.amplitude ^ (1 / 8 : ℝ)) * (‖u‖ * ‖v‖))) := by
    intro a z hz k hk u v
    have hbaseEq : quarticFeedbackBase m_exit (nativeGridFeedbackDepth n stage) 2 = m_exit := by
      simp [quarticFeedbackBase]
    rw [hbaseEq] at hk
    have hzt : z ∈ (L.chart a).target :=
      nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff a) (L.center a) L.scale hz
    let Q_fn := fun y : X ↦
      chartBilinCoefficient (L.chart a) (mixedFourthZeroTensor L X₀ (Y₀.appendModes P) (Z₀.appendModes R)).val u v y -
        quarticPacketComponent (L.chart a) u v (linearStrain (I := IM) L.slope L.G
          (finiteNormalMean Finset.univ means_fine).field) y
    let R_fn := quarticPacketComponent (L.chart a) u v (T (Fin.last (stage2RefinementDepth stage))).val
    have heqOn : EqOn Q_fn ((A_tight * r ^ stage2RefinementDepth stage) • R_fn) (L.chart a).target := by
      intro y hy
      dsimp only [Q_fn, R_fn, Pi.smul_apply, smul_eq_mul]
      rw [mixedFourthZeroTensor_right_append site phase wave X₀ Y₀ Z₀ P R
        hXm (totalRight_mean_zero _ _) hRm hXleft hYleft (totalRight_hasRightComponent _ _) hRright a y u v hy]
      have htel := arbitrary_target_band_telescope site phase wave
        (renormalize (mixedFourthZeroTensor L X₀ Y₀ Z₀) A_tight) T family r A_tight hrpos hApos
        hT0 hstep a y u v
      have hmul : A_tight * quarticPacketComponent (L.chart a) u v
          (renormalize (mixedFourthZeroTensor L X₀ Y₀ Z₀) A_tight).val y =
          chartBilinCoefficient (L.chart a) (mixedFourthZeroTensor L X₀ Y₀ Z₀).val u v y := by
        change A_tight * (A_tight⁻¹ * chartBilinCoefficient (L.chart a) (mixedFourthZeroTensor L X₀ Y₀ Z₀).val u v y) = _
        rw [mul_inv_cancel_left₀ hApos.ne']
      rwa [hmul] at htel
    obtain ⟨hreg, hbd⟩ := PhysicalBand.final_price site (T (Fin.last (stage2RefinementDepth stage)))
      m_exit d_last hterm a z hz k hk u v
    obtain ⟨jet⟩ := residual_component (L.chart a).open_target hzt Q_fn R_fn k L.δ (d_last : ℝ)
      (A_tight * r ^ stage2RefinementDepth stage) (‖u‖ * ‖v‖) hδpos.le hfine
      (mul_nonneg hApos.le (pow_nonneg hrpos.le _)) heqOn hreg hbd
    have herr_paid : A_tight * r ^ stage2RefinementDepth stage ≤ (cost.meanError 2 : ℝ) * site.amplitude ^ (1 / 8 : ℝ) := by
      have h1 : A_tight * r ^ stage2RefinementDepth stage ≤ site.amplitude ^ (1 / 8 : ℝ) := by
        have hbase := stage2_tight_error_paid site.positive site.small par.fine_width hLA
        dsimp only [A_tight, r, τ, MixedPhysicalSite.δ]
        rw [hparExp]
        exact hbase
      exact h1.trans (le_mul_of_one_le_left (Real.rpow_nonneg site.positive.le _) herr1)
    exact ⟨⟨jet.window, jet.isOpen, jet.mem, jet.reg, jet.bound.trans
      (mul_le_mul_of_nonneg_right herr_paid (mul_nonneg (norm_nonneg u) (norm_nonneg v)))⟩⟩
  let H : CommonGridFourthNormalMeans cost site phase wave stage m_exit X₀ (Y₀.appendModes P) (Z₀.appendModes R) :=
    ⟨Fintype.card (NormalIndex family), means_fine, hmov, hread, hstrain⟩
  exact ⟨⟨H⟩, ⟨materialGridMeanData_of_fourthMeans (q := q) stress dual basis site phase wave
    stage m_exit rates cost X₀ (Y₀.appendModes P) (Z₀.appendModes R) H⟩⟩

end ArbitraryTargetRefinement

/-! ## Section 3: Pre-State Derivative-Order Lift Wired Directly to `Neon2SplitFourthTensorBridge` -/

section SplitStageToStage2Tower

variable {n q : ℕ} {idx M Cut₀ Cut₁ : Type*} {S : Type}
  [Fintype idx] [DecidableEq idx] [Fintype Cut₀] [DecidableEq Cut₀]
  [Fintype Cut₁] [DecidableEq Cut₁]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Site" => MixedPhysicalSite Key idx n M
local notation "Tensor" => SymmetricTensorSection (I := IM) (M := M)
local notation "Pos" => {s : ℝ // 0 < s}

/-- **End-to-end Round-1 → Round-2 Stage-2 Producer**:
Runs `A₀` and `A₁` (`RegisteredSplitStage`) at the strictly pre-state lifted order
`m_high := stage2HighOrder stage m_exit need`, consumes
`Neon2SplitFourthTensorBridge.split_fourth_zero_tensor_tight_priced` at ONE SINGLE
`par := pricedGridParameters ... stage m_high rawRates cost` and ONE SINGLE `site`,
and feeds the tight normalized fourth-order tensor directly into the Stage-2 refinement tower
to produce `(family, P, M_fine)` where:
- `P := totalRight family (fun i ↦ A_tight * s i)` lives on `Sum.inr` (`mean = 0`, `HasOnlyRightLabels`),
- `M_fine := scaleMeans A_tight (PhysicalBand.means family s)` yields BOTH
  `CommonGridFourthNormalMeans` AND `MaterialGridMeanData ... stage m_exit ... U (A₀.output.appendModes P) (A₁.output.appendModes R) 2`
  with ZERO mismatch in `par`, `site`, or derivative order! -/
theorem stage2_fine_primary_and_mean_of_split_stages
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (stage m_exit : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (need : ℕ → ℕ) (quote : Fin (stage2RefinementDepth stage) → ℝ)
    (radius C : ℝ) (cn : 0 ≤ C)
    (hloss0 : (cost.mean 0).loss = 0)
    (hmov2Pos : 0 < (cost.meanMovement 2 : ℝ))
    (herr2 : 1 ≤ (cost.meanError 2 : ℝ))
    (fixed₀ growth₀ fixed₁ growth₁ : ℝ≥0) :
    let depth' := stage2RefinementDepth stage
    let m_high := stage2HighOrder stage m_exit need
    let depthₛ := nativeGridFeedbackDepth n stage
    let N_high := quarticFeedbackBase m_high depthₛ (0 : Fin 2).castSucc
    let par := pricedGridParameters (κ := Key) (q := q) stress dual basis atlas win stage m_high rawRates cost
    let grade := historyGrade depth' m_exit need
    let rate := splitHarmonicFourthGramRate (q := q) stress dual basis atlas win stage m_high rawRates
      cost fixed₀ growth₀ fixed₁ growth₁
    let L_A := splitFourthTightLoss rate
    ∃ limit : Pos,
      ∀ (centers : idx → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
        (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
        (F₀ : M → Y) (sm : ContMDiff IM IY ∞ F₀)
        (μ L α ρ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
        (p : PhysicalIterationState (n := n) (M := M))
        (phaseInit : idx → Key → X → ℝ) (tuneInit : idx → Key → ℝ),
      ∀ Q : ℕ, PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L α ρ stage Q p →
      ∀ order : ℕ, order ≤ Q →
      PhysicalIterationStandard atlas centers scale hs blocks g F₀ ((scale : ℝ) * μ) stage p →
      (blocks stage).ε = blockExponent stage / 2048 → p.amplitude ≤ (limit : ℝ) →
      let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ mp unit stage
        par.β par.beta_pos.le par.fine_width p phaseInit tuneInit
      let h := site.amplitude
      let τ := par.β + par.η
      let meshFine : Pos := ⟨Real.sqrt (h ^ (blockExponent stage + 2 * par.β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let A_tight := site.δ ^ (-3 : ℝ) * h ^ (-2 * (L_A : ℝ) * τ)
      let r := h ^ (blockExponent stage / 4096)
      let s := fun i : Fin depth' ↦ r ^ i.val
      let v : Pos := ⟨Real.sqrt (h ^ blockExponent stage),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let d := fun i : Fin (depth' + 1) ↦ (⟨bandWidth par depth' h i.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
      m_high ≤ order →
      ∀ (phase : Key → M → ℝ) (wave : Key → ℝ),
      let live := site.withMaterialPhases phase wave
      ∀ (initial : cost.primary.loss =
          cost.primaryCount.loss + ((quarticFeedbackOrder m_high depthₛ : ℕ) : ℝ≥0))
        (reserve : ((8 * (quarticFeedbackBase m_high depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (cost.mean 1).loss)
        (hgrowth₀ : growth₀ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
        (hgrowth₁ : growth₁ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
        (U : Weight) (cover : MixedPrimaryCover live U)
        (charged : cover.countRate ≤ cost.primaryCount.coefficient)
        (loss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) * τ)
        (hUm : U.weight.mean = 0) (hUleft : HasOnlyLeftLabels U)
        (velU : ∀ a z, z ∈ site.obs a →
          live.observedVelocityWindow U a (quarticFeedbackSourceOrder m_high depthₛ 2) meshFine
            ((prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M) stress dual basis m_high depthₛ
              (fun i ↦ (rawRates i).buffered)
              (cost.physicalAtlasPrices atlas win.window win.closed win.inside stage m_high)
              (nativeGridCountRate idx n)).2 0) τ 0 z)
        (A₀ : RegisteredSplitStage (q := q) stress dual basis site phase wave stage m_high rawRates cost
          U U U 0 Cut₀)
        (fine₀ : HistoryFineReceipts (q := q) stress dual basis site phase wave stage m_high rawRates cost A₀)
        (rooms₀ : roomPaletteBound site phase wave A₀.spectrum cover)
        (overlap₀ : ∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card idx * 2 ^ n)
        (origin₀ : idx → X) (mesh₀ : Pos) (idx₀ : Cut₀ → Fin n → ℤ)
        (unique₀ : Injective (fun c ↦ (A₀.spectrum.origin c, idx₀ c)))
        (sourceBody₀ : ∀ c, A₀.spectrum.body c =
          site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c))
        (harm₀ : HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) stress dual basis site phase wave
          stage m_high rawRates cost A₀ origin₀ mesh₀ idx₀ fixed₀ growth₀)
        (A₁ : RegisteredSplitStage (q := q) stress dual basis site phase wave stage m_high rawRates
          (splitHarmonicMiddleBook (q := q) stress dual basis atlas win stage m_high rawRates cost fixed₀ growth₀)
          U A₀.output U 1 Cut₁)
        (fine₁ : HistoryFineReceipts (q := q) stress dual basis site phase wave stage m_high rawRates
          (splitHarmonicMiddleBook (q := q) stress dual basis atlas win stage m_high rawRates cost fixed₀ growth₀) A₁)
        (rooms₁ : roomPaletteBound site phase wave A₁.spectrum cover)
        (overlap₁ : ∀ x, (A₁.spectrum.partition.fintsupport x).card ≤ Fintype.card idx * 2 ^ n)
        (origin₁ : idx → X) (mesh₁ : Pos) (idx₁ : Cut₁ → Fin n → ℤ)
        (unique₁ : Injective (fun c ↦ (A₁.spectrum.origin c, idx₁ c)))
        (sourceBody₁ : ∀ c, A₁.spectrum.body c =
          site.chart (A₁.spectrum.origin c) '' tsupport (A₁.spectrum.partition c))
        (harm₁ : HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) stress dual basis site phase wave
          stage m_high rawRates
          (splitHarmonicMiddleBook (q := q) stress dual basis atlas win stage m_high rawRates cost fixed₀ growth₀)
          A₁ origin₁ mesh₁ idx₁ fixed₁ growth₁)
        (hA0left : HasOnlyLeftLabels A₀.output)
        (keep : Fin depth' → Tensor → PhysicalBand n M → Prop),
      (∀ i : Fin depth', m_exit + 3 ≤ grade i.castSucc → need (grade i.succ) ≤ grade i.castSucc →
        8 * (grade i.succ + 1) + 1 + 1 ≤ order → grade i.castSucc ≤ order →
        ∀ T : Tensor, Priced site T (grade i.castSucc) (d i.castSucc) 1 →
        ∃ P : PhysicalBand n M, keep i T P ∧
          Nonempty (LocalNormals S site P (N_high + 2) v (((cost.mean 0).coefficient : ℝ) / 2)) ∧
          SolvedGrid.{0, _, _, 0} S par (grade i.succ) order radius C L α (quote i) site T (d i.succ) P) →
      ∃ T : Fin (depth' + 1) → Tensor, ∃ family : Fin depth' → PhysicalBand n M,
        T 0 = renormalize (mixedFourthZeroTensor live U A₀.output A₁.output) A_tight ∧
        (∀ i : Fin depth', keep i (T i.castSucc) (family i)) ∧
        (∀ i : Fin depth', T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
        let P := totalRight family (fun i ↦ A_tight * s i)
        P.weight.mean = 0 ∧ HasOnlyRightLabels P ∧ HasRightComponent P ∧
        ∀ (R : Weight), R.weight.mean = 0 → HasRightComponent R →
          Nonempty (CommonGridFourthNormalMeans cost site phase wave stage m_exit
            U (A₀.output.appendModes P) (A₁.output.appendModes R)) ∧
          Nonempty (MaterialGridMeanData (q := q) stress dual basis site phase wave stage m_exit
            rawRates cost U (A₀.output.appendModes P) (A₁.output.appendModes R) 2) := by
  intro depth' m_high depthₛ N_high par grade rate L_A
  obtain ⟨limTower, hTower⟩ := refinement_band_of_priced_tensor (S := S) (M := M) (idx := idx)
    (stage := stage) (m_par := m_high) (q := q) (depth := depth') (N_out := m_exit)
    stress dual basis atlas win rawRates cost (stage2RefinementDepth_pos stage)
    need quote radius C cn hloss0
  let limTight := splitHarmonicFourthTightCap (q := q) stress dual basis atlas win stage m_high
    rawRates cost fixed₀ growth₀ fixed₁ growth₁ 1 one_pos
  let C_mov : ℝ := ((N_high + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)
  let limMov := stage2MovementCap C_mov (cost.meanMovement 2 : ℝ) hmov2Pos
  refine ⟨⟨min (min (limTower : ℝ) (limTight : ℝ)) (limMov : ℝ),
    lt_min (lt_min limTower.property limTight.property) limMov.property⟩, ?_⟩
  intro centers scale hs blocks g F₀ sm μ L α ρ mp unit floor p phaseInit tuneInit
    Q source order le std exp small site h τ meshFine A_tight r s v d start
    phase wave live initial reserve hgrowth₀ hgrowth₁ U cover charged loss hUm hUleft velU
    A₀ fine₀ rooms₀ overlap₀ origin₀ mesh₀ idx₀ unique₀ sourceBody₀ harm₀
    A₁ fine₁ rooms₁ overlap₁ origin₁ mesh₁ idx₁ unique₁ sourceBody₁ harm₁
    hA0left keep generate
  have hleTower : p.amplitude ≤ (limTower : ℝ) := small.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hleTight : p.amplitude ≤ (limTight : ℝ) := small.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hleMov : p.amplitude ≤ (limMov : ℝ) := small.trans (min_le_right _ _)
  have hpriced_high :
      Priced site (renormalize (mixedFourthZeroTensor live U A₀.output A₁.output) A_tight)
        (quarticFeedbackSourceOrder m_high depthₛ 2) v 1 :=
    (split_fourth_zero_tensor_tight_priced (q := q) stress dual basis site phase wave stage m_high
      rawRates cost hloss0 initial reserve fixed₀ growth₀ fixed₁ growth₁ hgrowth₀ hgrowth₁ hleTight
      U cover charged loss rfl velU
      A₀ fine₀ rooms₀ overlap₀ origin₀ mesh₀ idx₀ unique₀ sourceBody₀ harm₀
      A₁ fine₁ rooms₁ overlap₁ origin₁ mesh₁ idx₁ unique₁ sourceBody₁ harm₁).1
  have hpriced_init :
      Priced site (renormalize (mixedFourthZeroTensor live U A₀.output A₁.output) A_tight)
        (grade 0) v 1 :=
    initial_layer_price hpriced_high (stage2HighOrder_le_sourceOrder n stage m_exit need)
  obtain ⟨T, family, hT0, hkeep, hstep, hterm, hfine, hsrc⟩ :=
    hTower centers scale hs blocks g F₀ sm μ L α ρ mp unit floor p phaseInit tuneInit
      Q source order le std exp hleTower start
      (renormalize (mixedFourthZeroTensor live U A₀.output A₁.output) A_tight) 1 hpriced_init keep
      (fun i h1 h2 h3 h4 Q_cur hQ ↦ by
        have hQ1 : Priced site Q_cur (grade i.castSucc) (d i.castSucc) 1 := by
          split_ifs at hQ <;> exact hQ
        exact generate i h1 h2 h3 h4 Q_cur hQ1)
  have hLA : (L_A : ℝ) * τ < blockExponent stage / 300 :=
    pricedGridParameters_fourth_tight_loss_bound (q := q) stress dual basis atlas win
      stage m_high rawRates cost
      (splitHarmonicExtra (q := q) stress dual basis atlas win stage m_high rawRates cost 0 fixed₀ growth₀)
      (splitHarmonicExtra (q := q) stress dual basis atlas win stage m_high rawRates
        (splitHarmonicMiddleBook (q := q) stress dual basis atlas win stage m_high rawRates cost fixed₀ growth₀)
        1 fixed₁ growth₁)
  have h2LA_small : 2 * ((L_A : ℝ) * τ) ≤ 1 / 80 := by
    have he := blockExponent_le stage
    linarith only [hLA, he]
  have hmovPaid : C_mov * h ^ (-2 * ((L_A : ℝ) * τ)) ≤ (cost.meanMovement 2 : ℝ) * h ^ (-(1 / 40 : ℝ)) :=
    stage2MovementCap_spec hmov2Pos site.positive hleMov h2LA_small
  have hm_le : m_exit ≤ N_high :=
    (stage2_m_exit_le_highOrder stage m_exit need).trans (quarticFeedbackBase_ge m_high depthₛ 0)
  obtain ⟨src⟩ := hsrc phase wave
  refine ⟨T, family, hT0, hkeep, hstep, totalRight_mean_zero _ _, totalRight_hasOnlyRightLabels _ _,
    totalRight_hasRightComponent _ _, ?_⟩
  intro R hRm hRright
  exact stage2_fourth_mean_of_refinement_tower (stage := stage) (m_par := m_high) (m_exit := m_exit)
    (q := q) stress dual basis site phase wave rawRates cost hm_le hloss0 rfl L_A hLA hmovPaid
    herr2 U A₀.output A₁.output R hUm hRm hUleft hA0left hRright T family hT0 hstep hterm hfine src

end SplitStageToStage2Tower

/-! ## Section 4: `FundedUpdatedRoomRows` → `site.reference` Normal Charts & Room-Step Producer -/

section FundedRoomsAndPrimaryLayer

variable {n : ℕ} {idx M : Type*} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Site" => MixedPhysicalSite Key idx n M
local notation "Tensor" => SymmetricTensorSection (I := IM) (M := M)
local notation "Pos" => {s : ℝ // 0 < s}

/-- Lightweight copy of `Endpoint.FundedUpdatedRoomRows` (identical fields, avoiding importing
`AbsoluteEndpointThreshold` so module verification stays fast). -/
def FundedRoomRowFamily (ag : BufferedScalarAtlas idx n M)
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (jg : S ≃ₗ[ℝ] SymmetricSquare X) (q : ℕ)
    (F : M → Y) (e : Pos) (μ guard B : ℝ) : Prop :=
  ∃ (rooms : Finset M) (chart : ↥rooms → idx)
    (part : SmoothPartitionOfUnity (↥rooms) IM M (univ : Set M)), (∀ x : M, ∑ l, part l x = 1) ∧
    (∀ l, tsupport (part l) ⊆ (ag.chart (chart l)).source) ∧
    ∀ (mOrd : ℕ) (c : idx → X) (l : ↥rooms),
      let i := chart l
      let ep := ag.nativeCharts c e i
      let f₀ := nativeReferenceMap ag c e F i
      ∃ (old : Endpoint.NormalMeanChart S q F ep ((e : ℝ) * μ))
        (ef : X → CriticalEmbedding.E q →L[ℝ] Y)
        (gainF : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q),
        old.support = ep '' tsupport (part l) ∧ old.stress = jg ∧
        old.frame = (fun z ↦ (ef z).comp (gainF z)) ∧
        old.row = physicalMaterialShapeRow jg μ f₀ ef gainF ∧
        ∀ (state : PhysicalIterationState (n := n) (M := M)), ‖state.low ag c e‖ ≤ guard →
        ∀ β : ℝ, 0 < β → β ≤ 1 → 2 * β ≤ ag.radius → ∀ D₀ : Tensor,
        let pair := smoothedCorrectionPair mOrd ((e : ℝ) * β) ag.part ag.chart ag.cutoff state.position D₀
        let Fbar := installedPosition F pair.1 ((e : ℝ) * μ)
        let fbar := nativeReferenceMap ag c e Fbar i
        let moved := carrierTransportedFrame f₀ fbar ef
        ∃ upd : Endpoint.NormalMeanChart S q Fbar ep ((e : ℝ) * μ),
          upd.domain = old.domain ∧ upd.support = old.support ∧ upd.metric = old.metric ∧
          upd.stress = old.stress ∧ upd.frame = (fun z ↦ (moved z).comp (gainF z)) ∧
          upd.row = physicalMaterialShapeRow jg μ fbar moved gainF ∧ ∀ x ∈ upd.domain, ‖upd.row x‖ ≤ B

/-- **Exact smoothing identification (`Fbar = site.reference`)**:
via `ManifoldScalarSmoothing.chartSmoothing_nativeOuterCutoff`, the smoothed map `Fbar`
used inside `FundedUpdatedRoomRows` at `β = p.width * p.amplitude ^ block.ε` is literally
identical to `(physicalMixedSite ...).reference`! -/
theorem physicalMixedSite_reference_eq_ag_smoothed
    (ag : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry ag)
    (c : idx → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (block : TransferBlock) (g : Reference.Draft.Metric n M) (Fstar : M → Y)
    (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1)
    (r : ℕ) (fine : ℝ) (hFine : 0 ≤ fine) (smallFine : 2 * fine ≤ blockExponent r / 4096)
    (p : PhysicalIterationState (n := n) (M := M))
    (phase : idx → Key → X → ℝ) (wavelength : idx → Key → ℝ) :
    let σ := (s : ℝ) * μ
    let β := p.width * p.amplitude ^ block.ε
    let D₀ := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
    let pair := smoothedCorrectionPair block.grade ((s : ℝ) * β) ag.part ag.chart ag.cutoff p.position D₀
    (physicalMixedSite ag win c s hs block g Fstar smooth μ positive unit r fine hFine smallFine
      p phase wavelength).reference = installedPosition Fstar pair.1 σ := by
  intro σ β D₀ pair
  have hβ : 0 < β := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have hsm := chartSmoothing_nativeOuterCutoff (M := M) (V := Y) volume
    (smoothingKernel n block.grade) ag.part ag.chart ag.cutoff p.position c s hβ
  change installedPosition Fstar
      (chartSmoothing volume (scaledMomentKernel β (smoothingKernel n block.grade))
        ag.part (fun i ↦ nativeChart (ag.chart i) (c i) s)
        (fun i ↦ nativeOuterCutoff (ag.cutoff i) (c i) s) p.position) σ =
    installedPosition Fstar
      (chartSmoothing volume (scaledMomentKernel ((s : ℝ) * β) (smoothingKernel n block.grade))
        ag.part ag.chart ag.cutoff p.position) σ
  rw [hsm]

/-- **Extract live `NormalMeanChart`s on `site.reference` from `FundedUpdatedRoomRows`**:
at ANY failed state `(r, p)` satisfying the low-jet guard `‖p.low ag c s‖ ≤ guard` and
`p.amplitude ≤ physicalUniformThreshold ag blocks analytic guard hg r`, produces the global
partition of unity `(rooms, chart, part)` AND for every room `l : ↥rooms` an actual
`upd : NormalMeanChart S q site.reference (site.chart (chart l)) site.σ` on the exact same
`site`, with `upd.support = site.chart (chart l) '' tsupport (part l)`, `upd.stress = jg`,
and `∀ x ∈ upd.domain, ‖upd.row x‖ ≤ B`. -/
theorem updatedRoomCharts_at_physicalMixedSite
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (ag : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry ag)
    (jg : S ≃ₗ[ℝ] SymmetricSquare X) (q : ℕ)
    (blocks : ℕ → TransferBlock) (analytic : ℕ → ℝ) (g : Reference.Draft.Metric n M)
    (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar)
    (c : idx → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (μ guard B : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hg : 0 < guard)
    (hfunded : FundedRoomRowFamily ag jg q Fstar s μ guard B)
    (r : ℕ) (fine : ℝ) (hFine : 0 ≤ fine) (smallFine : 2 * fine ≤ blockExponent r / 4096)
    (p : PhysicalIterationState (n := n) (M := M))
    (hlow : ‖p.low ag c s‖ ≤ guard)
    (hamp : p.amplitude ≤ physicalUniformThreshold ag blocks analytic guard hg r)
    (phase : idx → Key → X → ℝ) (wavelength : idx → Key → ℝ) :
    let site := physicalMixedSite ag win c s hs (blocks r) g Fstar smooth μ hμ hμ1 r fine hFine smallFine
      p phase wavelength
    ∃ (rooms : Finset M) (chart : ↥rooms → idx)
      (part : SmoothPartitionOfUnity (↥rooms) IM M (univ : Set M)),
      (∀ x : M, ∑ l, part l x = 1) ∧
      (∀ l, tsupport (part l) ⊆ (ag.chart (chart l)).source) ∧
      ∀ l : ↥rooms,
        ∃ upd : Endpoint.NormalMeanChart S q site.reference (site.chart (chart l)) site.σ,
          upd.support = site.chart (chart l) '' tsupport (part l) ∧
          upd.stress = jg ∧
          ∀ x ∈ upd.domain, ‖upd.row x‖ ≤ B := by
  intro site
  obtain ⟨rooms, chart, part, hsum, hsub, hrooms⟩ := hfunded
  obtain ⟨hβpos, hβ1, h2β⟩ :=
    physicalUniformThreshold_buffer ag blocks analytic guard hg r p.positive hamp p.width_pos p.width_le_one
  have href : site.reference =
      installedPosition Fstar
        (smoothedCorrectionPair (blocks r).grade ((s : ℝ) * (p.width * p.amplitude ^ (blocks r).ε))
          ag.part ag.chart ag.cutoff p.position
          (originalTransferDemand g (installedPosition Fstar p.position ((s : ℝ) * μ))
            ((s : ℝ) * μ) p.amplitude)).1 ((s : ℝ) * μ) :=
    physicalMixedSite_reference_eq_ag_smoothed ag win c s hs (blocks r) g Fstar smooth μ hμ hμ1
      r fine hFine smallFine p phase wavelength
  refine ⟨rooms, chart, part, hsum, hsub, ?_⟩
  intro l
  obtain ⟨old, ef, gainF, hsuppOld, hstressOld, _, _, hupd⟩ := hrooms (blocks r).grade c l
  let D₀ := originalTransferDemand g (installedPosition Fstar p.position ((s : ℝ) * μ))
    ((s : ℝ) * μ) p.amplitude
  obtain ⟨upd, _, hsuppUpd, _, hstressUpd, _, _, hrowBd⟩ :=
    hupd p hlow (p.width * p.amplitude ^ (blocks r).ε) hβpos hβ1 h2β D₀
  rw [href]
  exact ⟨upd, hsuppUpd.trans hsuppOld, hstressUpd.trans hstressOld, hrowBd⟩

variable [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]

/-- Minimal honest leaf premise isolating the room-level data needed by
`PhysicalMeasuredLayer.measured_layer` at one refinement band `t` for an ARBITRARY
symmetric tensor `T : Tensor` with `Priced site T before w target`. -/
structure PrepaidRoomStepLeaf {stage depth : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage) (N₀ count cap overlap : ℕ)
    (grade : Fin depth → ℕ) (bill atom error normal : Fin depth → ℝ)
    (site : Site) (t : Fin depth) (T : Tensor)
    (order : ℕ) (credit L α : ℝ)
    (keep : ∀ {Room : Type} [Fintype Room], (Room → idx) → (Room → X) →
      Room → (ℕ × ℕ × (Fin n → ℤ)) → ℝ → Set M → (M → Y) → (M → Y) → Prop) where
  Room : Type
  finiteRoom : Fintype Room
  owner : Room → idx
  center : Room → X
  u : Pos
  u_eq : (u : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128
  inside : ∀ i, ball (center i) (32 * (u : ℝ)) ⊆ (site.chart (owner i)).target
  mask : Room → M → ℝ
  partition : ∀ x, ∑ i, mask i x = 1
  many : ∀ x, (Finset.univ.filter (fun i ↦ x ∈ tsupport
    (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap
  roomData : ∀ i : Room,
    let h := site.amplitude
    let v : Pos := ⟨Real.sqrt (h ^ blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨bandWidth par depth h t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let step : Pos := ⟨(d : ℝ) * h ^ par.β,
      mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
    ∃ A : PhysicalSampleRoom.{_, 0} n M, ∃ P : NormalPlan.{_, _, 0} S site T (N₀ + 2) v d,
      P.owner = owner i ∧ P.mask = mask i ∧
      P.region = (site.chart (owner i)).symm '' closedBall (center i) (8 * (u : ℝ)) ∧
      (earlyNormalChartPrice atlas win (N₀ + 2) : ℝ) * P.price ≤ |normal t| * h ^ (-par.η) ∧
      (Injective A.code ∧ ∀ pt : A.Point, (A.code pt).1 < count ∧ (A.code pt).2.1 < cap) ∧
      (∀ pt : A.Point,
        let z := physicalLatticeSite (step : ℝ) (A.code pt).2.2
        A.mass pt ∈ Ioc (0 : ℝ) (((step : ℝ) / d) ^ n * atom t) ∧
        IsClosed (A.body pt) ∧ A.body pt ⊆ P.region ∧
        tsupport (A.positions.realPosition pt) ⊆ A.body pt ∧
        tsupport (A.positions.imagPosition pt) ⊆ A.body pt ∧
        ∀ x ∈ A.body pt, ‖site.chart P.owner x - z‖ ≤ (d : ℝ) * (2 / h ^ par.β)) ∧
      ForcingJet (grade t) d P.chart.domain P.chart.support
        (P.nominal - A.reading (site.chart P.owner))
        (error t * h ^ (3 * blockExponent stage / 8192)) ∧
      ∀ pt : A.Point, ∃ f g : M → Y,
        ContMDiff IM IY ∞ f ∧ ContMDiff IM IY ∞ g ∧
        tsupport f ⊆ A.body pt ∧ tsupport g ⊆ A.body pt ∧
        keep owner center i (A.code pt) (A.mass pt) (A.body pt) f g ∧
        ∀ (W U : QuarticWeight n M) (j : Fin W.count) (l : Fin U.count),
          W.realField j = A.positions.realPosition pt → W.imagField j = A.positions.imagPosition pt →
          U.realField l = f → U.imagField l = g →
          SolvedColumn.{_, _, _, 0} (W := W) (T := U) S par (grade t) order 2 credit L α (bill t)
            site d P.owner j l (A.body pt)

/-- **Shared single-step `SolvedGrid` + `LocalNormals` producer** (for BOTH Stage 0 `site.demand`
and Stage 2 `renormalize (mixedFourthZeroTensor ...) A_tight`): consumes `PrepaidRoomStepLeaf`
directly via `PhysicalMeasuredLayer.measured_layer`! -/
theorem measured_band_step_of_room_leaf
    {stage depth : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage) (N₀ count cap overlap : ℕ)
    (grade : Fin depth → ℕ) (bill atom error normal fee ratio : Fin depth → ℝ)
    (old : Fin depth → Pos) (limit : Pos)
    (entry : EntryForRoomsWith.{0, 0, 0} atlas win par N₀ grade
      (fun _ ↦ normalRegionCount n (Fintype.card idx) overlap) (fun _ ↦ count) (fun _ ↦ cap)
      bill (fun _ ↦ 2) atom error normal fee ratio old limit)
    (site : Site) (sameAtlas : site.atlas = atlas) (sameWindow : site.window = win.window)
    (exponent : site.exponent = blockExponent stage + 2 * par.β)
    (small : site.amplitude ≤ (limit : ℝ))
    (t : Fin depth) (nn : 0 ≤ atom t)
    (T : Tensor) (before order : ℕ) (target credit C L α : ℝ) (funded : credit ≤ C)
    (keep : ∀ {Room : Type} [Fintype Room], (Room → idx) → (Room → X) →
      Room → (ℕ × ℕ × (Fin n → ℤ)) → ℝ → Set M → (M → Y) → (M → Y) → Prop)
    (priced : Priced site T before ⟨bandWidth par depth site.amplitude t.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ target)
    (leaf : PrepaidRoomStepLeaf atlas win par N₀ count cap overlap grade bill atom error normal
      site t T order credit L α keep) :
    let h := site.amplitude
    let v : Pos := ⟨Real.sqrt (h ^ blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨bandWidth par depth h t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let step : Pos := ⟨(d : ℝ) * h ^ par.β,
      mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
    let quote := earlyLayerQuote atlas win (grade t) (bill t)
      (normalRegionCount n (Fintype.card idx) overlap) count cap 2 (atom t) (error t)
    ∃ layer : PhysicalBand n M,
      (letI := leaf.finiteRoom
       ∃ address : Fin layer.count → leaf.Room × (ℕ × ℕ × (Fin n → ℤ)), Injective address ∧
        ∀ pt, let a := address pt
        layer.wavelength pt = (d : ℝ) ^ 2 ∧ a.2.1 < count ∧ a.2.2.1 < cap ∧
        ∃ (wt : ℝ) (body : Set M) (f g : M → Y),
          wt ∈ Ioc (0 : ℝ) (((step : ℝ) / d) ^ n * atom t) ∧
          layer.primary.realPosition pt = Real.sqrt wt • f ∧
          layer.primary.imagPosition pt = Real.sqrt wt • g ∧
          IsClosed body ∧ body ⊆ site.window (leaf.owner a.1) ∧
          tsupport f ⊆ body ∧ tsupport g ⊆ body ∧
          (∀ x ∈ body, ‖site.chart (leaf.owner a.1) x - physicalLatticeSite (step : ℝ) a.2.2.2‖ ≤
            (d : ℝ) * (2 / h ^ par.β)) ∧
          keep leaf.owner leaf.center a.1 a.2 wt body f g) ∧
      Nonempty (LocalNormals S site layer (N₀ + 2) v (fee t)) ∧
      SolvedGrid.{0, _, _, 0} S par (grade t) order 2 C L α quote site T d layer := by
  letI := leaf.finiteRoom
  exact measured_layer atlas win par N₀ count cap overlap grade bill atom error normal fee ratio
    old limit entry site sameAtlas sameWindow exponent small t nn
    leaf.owner leaf.center leaf.u leaf.inside leaf.mask leaf.partition leaf.many
    T before order target credit C L α funded (keep leaf.owner leaf.center) priced leaf.roomData

/-- **Stage-0 Primary `X` (on `Sum.inl`) + Stage-0 `MaterialGridMeanData` from `PrepaidRoomStepLeaf`**:
consumes `PrepaidRoomStepLeaf` uniformly across all bands `t : Fin depth`, producing
`X := PhysicalBand.total family scales` on `Sum.inl` (`X.weight.mean = 0`, `HasOnlyLeftLabels X`)
and Stage-0 `MaterialGridMeanData` on `compactPhysicalBook (historyFirstBook N raw)`. -/
theorem stage0_primary_layer_of_room_leaf
    {stage m q : ℕ} {J F : Type*} {S : Type}
    [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts) (fraction : Pos)
    (need : ℕ → ℕ) (count cap overlap : ℕ)
    (bill atom error normal ratio : Fin (refinement_depth stage).choose → ℝ)
    (atomNN : ∀ t, 0 ≤ atom t) (ratioPos : ∀ t, 0 < ratio t)
    (old : Fin (refinement_depth stage).choose → Pos)
    (credit C : ℝ) (funded : credit ≤ C) (cn : 0 ≤ C) :
    let depth := (refinement_depth stage).choose
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
    let cost := historyFirstBook N raw
    let par := pricedGridParameters (κ := Key) (q := q) stress dual basis atlas win stage m rates cost
    let grade := historyGrade depth N need
    ∃ limit : Pos,
      (limit : ℝ) ≤ pricedGridAmplitudeCap (κ := Key) (q := q) stress dual basis atlas win
        stage m rates cost fraction ∧
      (limit : ℝ) ≤ pricedGridAmplitudeCap (κ := Key) (q := q) stress dual basis atlas win
        stage m rates (compactPhysicalBook cost) fraction ∧
      ∀ (centers : idx → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
        (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
        (F₀ : M → Y) (sm : ContMDiff IM IY ∞ F₀)
        (μ L α ρ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
        (p : PhysicalIterationState (n := n) (M := M))
        (phase : idx → Key → X → ℝ) (tune : idx → Key → ℝ),
      ∀ Q : ℕ, PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L α ρ stage Q p →
      ∀ order : ℕ, order ≤ Q →
      PhysicalIterationStandard atlas centers scale hs blocks g F₀ ((scale : ℝ) * μ) stage p →
      (blocks stage).ε = blockExponent stage / 2048 → p.amplitude ≤ (limit : ℝ) →
      let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ mp unit stage
        par.β par.beta_pos.le par.fine_width p phase tune
      let h := site.amplitude
      let initial := max 0 (exitGainPrice (n := n) (blocks stage) Q ρ)
      let r := h ^ (blockExponent stage / 4096)
      let scales := fun i : Fin depth ↦ r ^ i.val
      let d := fun i : Fin (depth + 1) ↦ (⟨bandWidth par depth h i.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
      grade 0 ≤ order →
      ∀ (keep : Fin depth → ∀ {Room : Type} [Fintype Room], (Room → idx) → (Room → X) →
          Room → (ℕ × ℕ × (Fin n → ℤ)) → ℝ → Set M → (M → Y) → (M → Y) → Prop),
      (∀ t : Fin depth, N + 3 ≤ grade t.castSucc → need (grade t.succ) ≤ grade t.castSucc →
        8 * (grade t.succ + 1) + 1 + 1 ≤ order → grade t.castSucc ≤ order →
        ∀ T : Tensor, Priced site T (grade t.castSucc) (d t.castSucc)
          (if t.val = 0 then initial else 1) →
        Nonempty (PrepaidRoomStepLeaf (S := S) atlas win par N count cap overlap
          (fun i ↦ grade i.succ) bill atom error normal site t T order credit L α (keep t))) →
      ∃ T : Fin (depth + 1) → Tensor, ∃ family : Fin depth → PhysicalBand n M,
        T 0 = site.demand ∧
        (∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
        let U := PhysicalBand.total family scales
        U.weight.mean = 0 ∧ HasOnlyLeftLabels U ∧
        ∀ (phase' : Key → M → ℝ) (tune' : Key → ℝ) (V Z : Weight),
          Nonempty (MaterialGridMeanData (q := q) stress dual basis site phase' tune'
            stage m rates (compactPhysicalBook cost) U V Z (0 : Fin 2).castSucc) := by
  intro depth N cost par grade
  let quote := fun i : Fin depth ↦
    earlyLayerQuote atlas win (grade i.succ) (bill i)
      (normalRegionCount n (Fintype.card idx) overlap) count cap 2 (atom i) (error i)
  have hDepthPos : 0 < depth := (refinement_depth stage).choose_spec.1
  have hAngle : par.η < blockExponent stage / 400000 :=
    (history_priced_reserve (κ := Key) (q := q) stress dual basis atlas win stage m rates cost).1
  have hFeePos : ∀ _ : Fin depth, 0 < ((cost.mean 0).coefficient : ℝ) / 2 := fun _ ↦ by
    have h1 := (history_first_book N raw).2.2.2.1
    linarith only [h1]
  obtain ⟨limMean, hCap1, hCap2, hMean⟩ :=
    installed_grid_mean_at (stage := stage) (m := m) (q := q)
      stress dual basis atlas win rates raw fraction need quote 2 C cn
  obtain ⟨limLayer, hEntry⟩ :=
    prepaid_realize_columns_with.{0, 0, 0} atlas win par N hDepthPos hAngle
      (fun i : Fin depth ↦ grade i.succ)
      (fun _ ↦ normalRegionCount n (Fintype.card idx) overlap)
      (fun _ ↦ count) (fun _ ↦ cap) bill (fun _ ↦ 2) atom error normal
      (fun _ ↦ ((cost.mean 0).coefficient : ℝ) / 2) ratio hFeePos ratioPos old
  refine ⟨⟨min (limMean : ℝ) (limLayer : ℝ), lt_min limMean.property limLayer.property⟩,
    (min_le_left _ _).trans hCap1, (min_le_left _ _).trans hCap2, ?_⟩
  intro centers scale hs blocks g F₀ sm μ L α ρ mp unit floor p phase tune
    Q source order le std exp small site h initial r scales d start keep leaves
  have hleMean : p.amplitude ≤ (limMean : ℝ) := small.trans (min_le_left _ _)
  have hleLayer : p.amplitude ≤ (limLayer : ℝ) := small.trans (min_le_right _ _)
  obtain ⟨T, family, hT0, _, hTstep, hMat⟩ :=
    hMean centers scale hs blocks g F₀ sm μ L α ρ mp unit floor p phase tune
      Q source order le std exp hleMean start (fun _ _ _ ↦ True) (fun t h1 h2 h3 h4 Q_cur hQ ↦ by
        obtain ⟨leaf⟩ := leaves t h1 h2 h3 h4 Q_cur hQ
        obtain ⟨layer, _, hNorm, hGrid⟩ := measured_band_step_of_room_leaf atlas win par N count cap overlap
          (fun i ↦ grade i.succ) bill atom error normal
          (fun _ ↦ ((cost.mean 0).coefficient : ℝ) / 2) ratio old limLayer hEntry
          site rfl rfl rfl hleLayer t (atomNN t) Q_cur (grade t.castSucc) order
          (if t.val = 0 then initial else 1) credit C L α funded (keep t) hQ leaf
        exact ⟨layer, trivial, hNorm, hGrid⟩)
  have hUleft : HasOnlyLeftLabels (PhysicalBand.total family scales) := fun j k ↦ by
    change Finsupp.single (Sum.inl j.val) (1 : ℤ) (Sum.inr k) = 0
    exact Finsupp.single_eq_of_ne (by simp)
  exact ⟨T, family, hT0, hTstep, rfl, hUleft, hMat⟩

/-- **Stage-2 Fine Primary `P` (on `Sum.inr`) + Stage-2 `MaterialGridMeanData` from `PrepaidRoomStepLeaf`**:
consumes the EXACT SAME `PrepaidRoomStepLeaf` interface on `T₀ = renormalize (mixedFourthZeroTensor live U A₀.output A₁.output) A_tight`,
wiring `stage2_fine_primary_and_mean_of_split_stages` + `measured_band_step_of_room_leaf` directly! -/
theorem stage2_fine_primary_and_mean_of_room_leaf
    {stage m_exit q : ℕ} {Cut₀ Cut₁ : Type*} {S : Type}
    [Fintype Cut₀] [DecidableEq Cut₀] [Fintype Cut₁] [DecidableEq Cut₁]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (need : ℕ → ℕ) (count cap overlap : ℕ)
    (bill atom error normal ratio : Fin (stage2RefinementDepth stage) → ℝ)
    (atomNN : ∀ t, 0 ≤ atom t) (ratioPos : ∀ t, 0 < ratio t)
    (old : Fin (stage2RefinementDepth stage) → Pos)
    (credit C : ℝ) (funded : credit ≤ C) (cn : 0 ≤ C)
    (hloss0 : (cost.mean 0).loss = 0)
    (hmean0Pos : 0 < ((cost.mean 0).coefficient : ℝ))
    (hmov2Pos : 0 < (cost.meanMovement 2 : ℝ))
    (herr2 : 1 ≤ (cost.meanError 2 : ℝ))
    (fixed₀ growth₀ fixed₁ growth₁ : ℝ≥0) :
    let depth' := stage2RefinementDepth stage
    let m_high := stage2HighOrder stage m_exit need
    let depthₛ := nativeGridFeedbackDepth n stage
    let N_high := quarticFeedbackBase m_high depthₛ (0 : Fin 2).castSucc
    let par := pricedGridParameters (κ := Key) (q := q) stress dual basis atlas win stage m_high rawRates cost
    let grade := historyGrade depth' m_exit need
    let rate := splitHarmonicFourthGramRate (q := q) stress dual basis atlas win stage m_high rawRates
      cost fixed₀ growth₀ fixed₁ growth₁
    let L_A := splitFourthTightLoss rate
    ∃ limit : Pos,
      ∀ (centers : idx → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
        (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
        (F₀ : M → Y) (sm : ContMDiff IM IY ∞ F₀)
        (μ L α ρ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
        (p : PhysicalIterationState (n := n) (M := M))
        (phaseInit : idx → Key → X → ℝ) (tuneInit : idx → Key → ℝ),
      ∀ Q : ℕ, PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L α ρ stage Q p →
      ∀ order : ℕ, order ≤ Q →
      PhysicalIterationStandard atlas centers scale hs blocks g F₀ ((scale : ℝ) * μ) stage p →
      (blocks stage).ε = blockExponent stage / 2048 → p.amplitude ≤ (limit : ℝ) →
      let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ mp unit stage
        par.β par.beta_pos.le par.fine_width p phaseInit tuneInit
      let h := site.amplitude
      let τ := par.β + par.η
      let meshFine : Pos := ⟨Real.sqrt (h ^ (blockExponent stage + 2 * par.β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let A_tight := site.δ ^ (-3 : ℝ) * h ^ (-2 * (L_A : ℝ) * τ)
      let r := h ^ (blockExponent stage / 4096)
      let s := fun i : Fin depth' ↦ r ^ i.val
      let d := fun i : Fin (depth' + 1) ↦ (⟨bandWidth par depth' h i.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
      m_high ≤ order →
      ∀ (phase : Key → M → ℝ) (wave : Key → ℝ),
      let live := site.withMaterialPhases phase wave
      ∀ (initial : cost.primary.loss =
          cost.primaryCount.loss + ((quarticFeedbackOrder m_high depthₛ : ℕ) : ℝ≥0))
        (reserve : ((8 * (quarticFeedbackBase m_high depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (cost.mean 1).loss)
        (hgrowth₀ : growth₀ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
        (hgrowth₁ : growth₁ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
        (U : Weight) (cover : MixedPrimaryCover live U)
        (charged : cover.countRate ≤ cost.primaryCount.coefficient)
        (loss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) * τ)
        (hUm : U.weight.mean = 0) (hUleft : HasOnlyLeftLabels U)
        (velU : ∀ a z, z ∈ site.obs a →
          live.observedVelocityWindow U a (quarticFeedbackSourceOrder m_high depthₛ 2) meshFine
            ((prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M) stress dual basis m_high depthₛ
              (fun i ↦ (rawRates i).buffered)
              (cost.physicalAtlasPrices atlas win.window win.closed win.inside stage m_high)
              (nativeGridCountRate idx n)).2 0) τ 0 z)
        (A₀ : RegisteredSplitStage (q := q) stress dual basis site phase wave stage m_high rawRates cost
          U U U 0 Cut₀)
        (fine₀ : HistoryFineReceipts (q := q) stress dual basis site phase wave stage m_high rawRates cost A₀)
        (rooms₀ : roomPaletteBound site phase wave A₀.spectrum cover)
        (overlap₀ : ∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card idx * 2 ^ n)
        (origin₀ : idx → X) (mesh₀ : Pos) (idx₀ : Cut₀ → Fin n → ℤ)
        (unique₀ : Injective (fun c ↦ (A₀.spectrum.origin c, idx₀ c)))
        (sourceBody₀ : ∀ c, A₀.spectrum.body c =
          site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c))
        (harm₀ : HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) stress dual basis site phase wave
          stage m_high rawRates cost A₀ origin₀ mesh₀ idx₀ fixed₀ growth₀)
        (A₁ : RegisteredSplitStage (q := q) stress dual basis site phase wave stage m_high rawRates
          (splitHarmonicMiddleBook (q := q) stress dual basis atlas win stage m_high rawRates cost fixed₀ growth₀)
          U A₀.output U 1 Cut₁)
        (fine₁ : HistoryFineReceipts (q := q) stress dual basis site phase wave stage m_high rawRates
          (splitHarmonicMiddleBook (q := q) stress dual basis atlas win stage m_high rawRates cost fixed₀ growth₀) A₁)
        (rooms₁ : roomPaletteBound site phase wave A₁.spectrum cover)
        (overlap₁ : ∀ x, (A₁.spectrum.partition.fintsupport x).card ≤ Fintype.card idx * 2 ^ n)
        (origin₁ : idx → X) (mesh₁ : Pos) (idx₁ : Cut₁ → Fin n → ℤ)
        (unique₁ : Injective (fun c ↦ (A₁.spectrum.origin c, idx₁ c)))
        (sourceBody₁ : ∀ c, A₁.spectrum.body c =
          site.chart (A₁.spectrum.origin c) '' tsupport (A₁.spectrum.partition c))
        (harm₁ : HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) stress dual basis site phase wave
          stage m_high rawRates
          (splitHarmonicMiddleBook (q := q) stress dual basis atlas win stage m_high rawRates cost fixed₀ growth₀)
          A₁ origin₁ mesh₁ idx₁ fixed₁ growth₁)
        (hA0left : HasOnlyLeftLabels A₀.output)
        (keep : Fin depth' → ∀ {Room : Type} [Fintype Room], (Room → idx) → (Room → X) →
          Room → (ℕ × ℕ × (Fin n → ℤ)) → ℝ → Set M → (M → Y) → (M → Y) → Prop),
      (∀ t : Fin depth', m_exit + 3 ≤ grade t.castSucc → need (grade t.succ) ≤ grade t.castSucc →
        8 * (grade t.succ + 1) + 1 + 1 ≤ order → grade t.castSucc ≤ order →
        ∀ T : Tensor, Priced site T (grade t.castSucc) (d t.castSucc) 1 →
        Nonempty (PrepaidRoomStepLeaf (S := S) atlas win par N_high count cap overlap
          (fun i ↦ grade i.succ) bill atom error normal site t T order credit L α (keep t))) →
      ∃ T : Fin (depth' + 1) → Tensor, ∃ family : Fin depth' → PhysicalBand n M,
        T 0 = renormalize (mixedFourthZeroTensor live U A₀.output A₁.output) A_tight ∧
        (∀ i : Fin depth', T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
        let P := totalRight family (fun i ↦ A_tight * s i)
        P.weight.mean = 0 ∧ HasOnlyRightLabels P ∧ HasRightComponent P ∧
        ∀ (R : Weight), R.weight.mean = 0 → HasRightComponent R →
          Nonempty (CommonGridFourthNormalMeans cost site phase wave stage m_exit
            U (A₀.output.appendModes P) (A₁.output.appendModes R)) ∧
          Nonempty (MaterialGridMeanData (q := q) stress dual basis site phase wave stage m_exit
            rawRates cost U (A₀.output.appendModes P) (A₁.output.appendModes R) 2) := by
  intro depth' m_high depthₛ N_high par grade rate L_A
  let quote := fun i : Fin depth' ↦
    earlyLayerQuote atlas win (grade i.succ) (bill i)
      (normalRegionCount n (Fintype.card idx) overlap) count cap 2 (atom i) (error i)
  have hAngle : par.η < blockExponent stage / 400000 :=
    (history_priced_reserve (κ := Key) (q := q) stress dual basis atlas win stage m_high rawRates cost).1
  obtain ⟨limSplit, hSplit⟩ := stage2_fine_primary_and_mean_of_split_stages (S := S) (M := M) (idx := idx)
    (q := q) (Cut₀ := Cut₀) (Cut₁ := Cut₁) stress dual basis atlas win stage m_exit rawRates cost need quote
    2 C cn hloss0 hmov2Pos herr2 fixed₀ growth₀ fixed₁ growth₁
  obtain ⟨limLayer, hEntry⟩ :=
    prepaid_realize_columns_with.{0, 0, 0} atlas win par N_high (stage2RefinementDepth_pos stage) hAngle
      (fun i : Fin depth' ↦ grade i.succ)
      (fun _ ↦ normalRegionCount n (Fintype.card idx) overlap)
      (fun _ ↦ count) (fun _ ↦ cap) bill (fun _ ↦ 2) atom error normal
      (fun _ ↦ ((cost.mean 0).coefficient : ℝ) / 2) ratio (fun _ ↦ half_pos hmean0Pos) ratioPos old
  refine ⟨⟨min (limSplit : ℝ) (limLayer : ℝ), lt_min limSplit.property limLayer.property⟩, ?_⟩
  intro centers scale hs blocks g F₀ sm μ L α ρ mp unit floor p phaseInit tuneInit
    Q source order le std exp small site h τ meshFine A_tight r s d start
    phase wave live initial reserve hgrowth₀ hgrowth₁ U cover charged loss hUm hUleft velU
    A₀ fine₀ rooms₀ overlap₀ origin₀ mesh₀ idx₀ unique₀ sourceBody₀ harm₀
    A₁ fine₁ rooms₁ overlap₁ origin₁ mesh₁ idx₁ unique₁ sourceBody₁ harm₁
    hA0left keep leaves
  have hleSplit : p.amplitude ≤ (limSplit : ℝ) := small.trans (min_le_left _ _)
  have hleLayer : p.amplitude ≤ (limLayer : ℝ) := small.trans (min_le_right _ _)
  obtain ⟨T, family, hT0, _, hTstep, hPmean, hPrightOnly, hPrightComp, hMean⟩ :=
    hSplit centers scale hs blocks g F₀ sm μ L α ρ mp unit floor p phaseInit tuneInit
      Q source order le std exp hleSplit start phase wave initial reserve hgrowth₀ hgrowth₁
      U cover charged loss hUm hUleft velU
      A₀ fine₀ rooms₀ overlap₀ origin₀ mesh₀ idx₀ unique₀ sourceBody₀ harm₀
      A₁ fine₁ rooms₁ overlap₁ origin₁ mesh₁ idx₁ unique₁ sourceBody₁ harm₁
      hA0left (fun _ _ _ ↦ True) (fun t h1 h2 h3 h4 Q_cur hQ ↦ by
        obtain ⟨leaf⟩ := leaves t h1 h2 h3 h4 Q_cur hQ
        obtain ⟨layer, _, hNorm, hGrid⟩ := measured_band_step_of_room_leaf atlas win par N_high count cap overlap
          (fun i ↦ grade i.succ) bill atom error normal
          (fun _ ↦ ((cost.mean 0).coefficient : ℝ) / 2) ratio old limLayer hEntry
          site rfl rfl rfl hleLayer t (atomNN t) Q_cur (grade t.castSucc) order
          1 credit C L α funded (keep t) hQ leaf
        exact ⟨layer, trivial, hNorm, hGrid⟩)
  exact ⟨T, family, hT0, hTstep, hPmean, hPrightOnly, hPrightComp, hMean⟩

end FundedRoomsAndPrimaryLayer

/-! ## Section 5: Primary `X` (`Sum.inl`) & Stage-2 `P` (`Sum.inr`) Draw Packages -/

section PrimaryAndRightDrawPackages

variable {n stage levels : ℕ} {M idx Test : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx] [Fintype Test] [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Site" => MixedPhysicalSite Key idx n M
local notation "Pos" => {s : ℝ // 0 < s}

private theorem zero_native_packet (e : OpenPartialHomeomorph M X) (z : X) (m : ℕ) (δ : ℝ) :
    NativePacketBound e z m δ (0 : M → Y) 0 := by
  refine ⟨by simp, ?_⟩
  intro j _
  change δ ^ j * ‖iteratedFDerivWithin ℝ (j + 1) (0 : X → Y) e.target z‖ ≤ 0
  rw [iteratedFDerivWithin_zero]
  simp

private theorem zero_linear_strain (F : M → Y) (σ : ℝ) :
    linearStrain (I := IM) σ F (0 : M → Y) = 0 := by
  funext x; ext u v
  have z : actualVelocity (I := IM) (0 : M → Y) x = 0 := by
    unfold actualVelocity
    simp [Pi.zero_def, mfderiv_const]
  change σ⁻¹ * (inner ℝ _ (actualVelocity (I := IM) (0 : M → Y) x v) +
    inner ℝ (actualVelocity (I := IM) (0 : M → Y) x u) _) = 0
  simp [z]

private theorem zero_component_jet (z : X) (k : ℕ) (δ : ℝ) :
    Nonempty (QuarticComponentJet (fun _ : X ↦ (0 : ℝ)) z k δ 0) := by
  refine ⟨⟨univ, isOpen_univ, mem_univ _, contDiffWithinAt_const, ?_⟩⟩
  rw [show (fun _ : X ↦ (0 : ℝ)) = 0 from rfl, iteratedFDerivWithin_zero]
  simp

/-- Construct `PrimaryFeedbackComponents site m K fee` directly on any zero-mean
`MixedPhysicalWeight` `U` (preserving `selected = U` definitionally) from per-mode
`NativePacketBound` and homogeneous linear-strain `QuarticComponentJet` bounds. -/
def primaryComponents_of_homogeneous_bounds
    (site : Site) (U : Weight) (m : ℕ) (K fee : ℝ)
    (value : idx → X → Fin U.weight.count → ℝ)
    (error : idx → X → ℕ → Fin U.weight.count → ℝ)
    (meanZero : U.weight.mean = 0)
    (waveNe : ∀ a, U.weight.wavelength a ≠ 0)
    (realNative : ∀ b z, z ∈ site.obs b → ∀ a,
      NativePacketBound (site.chart b) z (m + 2) site.δ (U.weight.realField a) (value b z a))
    (homogeneous : ∀ b z, z ∈ site.obs b → ∀ a k, k ≤ m → ∀ u v : X,
      Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (site.chart b) u v
        (linearStrain (I := IM) site.σ site.reference (U.weight.realField a)) y)
        z k site.δ (error b z k a * (‖u‖ * ‖v‖))))
    (movement : ∀ b z, z ∈ site.obs b →
      |Real.sqrt site.amplitude| ^ (1 : ℕ) * (∑ a, value b z a) ≤
        K * (site.amplitude ^ (((0 : ℝ) + 1) / 2 - 1 / 40) * site.δ ^ (-3 * (0 : ℝ) / 2)))
    (comparison : ∀ b z, z ∈ site.obs b → ∀ k ≤ m,
      |Real.sqrt site.amplitude| ^ (1 : ℕ) * (∑ a, error b z k a) ≤
        fee * site.amplitude ^ (2 + 1 / 8 : ℝ)) :
    PrimaryFeedbackComponents site m K fee := by
  let mean : QuarticMeanField n M := ⟨U.weight.mean, U.weight.meanSmooth⟩
  let modes : Fin U.weight.count → QuarticModeField n M := fun a ↦
    ⟨U.weight.realField a, U.weight.imagField a, U.weight.realSmooth a⟩
  let D₀ : QuarticComponentData n idx U.weight.count :=
    { wavelength := U.weight.wavelength
      carrier := fun b a ↦ materialIntegerPhase (U.label a) (site.phase b) (site.wavelength b)
      principal := fun _ _ _ _ _ ↦ 0
      meanValue := fun _ _ ↦ 0
      packetValue := value
      meanError := fun _ _ _ ↦ 0
      packetError := error }
  refine ⟨U.weight.count, D₀, mean, modes, U.label, ?_, ?_, ?_, ?_⟩
  · intro b z _
    refine ⟨by change NativePacketBound _ _ _ _ U.weight.mean 0; rw [meanZero]; exact zero_native_packet _ _ _ _, ?_⟩
    intro k _ u v
    have eq : (fun y ↦ quarticPacketComponent (site.chart b) u v (0 : TensorSection (I := IM) (M := M)) y -
        quarticPacketComponent (site.chart b) u v (linearStrain (I := IM) site.σ site.reference mean.field) y -
        ∑ a, (D₀.carrier b a y * D₀.principal b a u v y).re) = fun _ : X ↦ (0 : ℝ) := by
      funext y
      have hmean : mean.field = (0 : M → Y) := meanZero
      simp [hmean, D₀, zero_linear_strain site.reference site.σ, quarticPacketComponent]
    rw [eq]
    simpa only [D₀, zero_mul] using zero_component_jet z k site.δ
  · intro a b z hz
    refine ⟨realNative b z hz a, ?_⟩
    intro k hk u v
    exact primaryModeGerm_of_homogeneous_strain (modes a) site.reference site.smooth
      (site.chart b) u v z k site.σ site.δ (U.weight.wavelength a) _
      (mul_ne_zero site.scale.property.ne' site.slope_ne) (waveNe a) (D₀.carrier b a)
      (fun y ↦ norm_ne_zero_iff.mp (by rw [show ‖D₀.carrier b a y‖ = 1 from materialIntegerPhase_unit _ _ _ _]; norm_num))
      (homogeneous b z hz a k hk u v).some
  · intro b z hz
    simpa only [D₀, zero_add] using movement b z hz
  · intro b z hz k hk
    simpa only [D₀, zero_add] using comparison b z hz k hk

/-- **Stage-0 primary draw → `MixedPrimaryCover` + fine-width `observedVelocityWindow` on `Sum.inl`**:
wires `PhysicalPrimaryDraw.primary_draw_cover` directly into `HistoryObservedPrimary.history_observed_primary`
at a single pre-state amplitude cap `limit`. -/
theorem stage0_primary_draw_cover_and_velocity
    (par : PhysicalFeedbackParameters n stage) (dv : Test → ℕ) (power : Test → Pos)
    (pos : 0 < levels) (maxSheet maxSlot overlap : ℕ)
    (m : ℕ) (freq : ℝ) (base atom : Fin levels → ℝ) (an : ∀ t, 0 ≤ atom t) :
    let depth := nativeGridFeedbackDepth n stage
    let J := quarticFeedbackOrder m depth
    let τ := par.β + par.η
    let e := blockExponent stage
    let roomCap := normalRegionCount n (Fintype.card idx) overlap
    let count := samplingGridCountRate n ((levels * roomCap) * maxSheet * maxSlot) 2 dv power
    ∃ limit : Pos,
      ∀ (site : Site), site.amplitude ≤ (limit : ℝ) →
      ∀ (collar : MaterialPhaseCollar site.atlas site.window),
      let h := site.amplitude
      let u : Pos := ⟨33 * h ^ (e / 2 - e / 640) / 128,
        div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos site.positive _)) (by norm_num)⟩
      let s := fun t : Fin levels ↦ (h ^ (e / 4096)) ^ t.val
      let d := fun t : Fin levels ↦ (⟨bandWidth par levels h t.succ.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
      let step := fun t ↦ (⟨(d t : ℝ) * h ^ par.β,
        mul_pos (d t).property (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
      ∀ {cnt : ℕ} {Room : Type} [Fintype Room] (index : Fin cnt ≃ Room)
        (owner : Room → idx) (center : Room → X),
      (∀ i, closedBall (center i) (4 * (u : ℝ)) ⊆ (site.chart (owner i)).target) →
      (∀ x, (Finset.univ.filter (fun i ↦ x ∈ tsupport
        (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap) →
      ∀ (K : Room → Set X) (compact : ∀ i, IsCompact (K i)) (sheets slots : Room → ℕ),
      (∀ i, sheets i ≤ maxSheet) → (∀ i, slots i ≤ maxSlot) →
      ∀ (family : Fin levels → PhysicalBand n M),
      let label := fun t ↦ HistoryLayerLabels K compact sheets slots (step t)
      let U := PhysicalBand.total family s
      (∀ t, ∃ (locate : Fin (family t).count ↪ label t)
          (body : Fin (family t).count → Set M), ∀ pt,
        let y := locate pt
        let z := physicalLatticeSite (step t : ℝ) y.2.2.1.val
        let ob := site.chart (owner y.1)
        let O := ball (center y.1) (8 * (u : ℝ))
        (IsClosed (body pt) ∧ body pt ⊆ site.window (owner y.1) ∧
          tsupport ((family t).primary.realPosition pt) ⊆ body pt ∧
          tsupport ((family t).primary.imagPosition pt) ⊆ body pt ∧
          z ∈ closedBall (center y.1) (4 * (u : ℝ)) ∧
          ∀ x ∈ body pt, ‖ob x - z‖ ≤ (d t : ℝ) * (2 / h ^ par.β)) ∧
        (family t).wavelength pt = (d t : ℝ) ^ 2 ∧
        ∃ (wt : ℝ) (f g : M → Y),
          wt ∈ Ioc (0 : ℝ) (((step t : ℝ) / d t) ^ n * atom t) ∧
          (family t).primary.realPosition pt = Real.sqrt wt • f ∧
          (family t).primary.imagPosition pt = Real.sqrt wt • g ∧
          tsupport f ⊆ body pt ∧ tsupport g ⊆ body pt ∧
          O ⊆ ob.target ∧ 0 ≤ base t ∧
          ∃ ξ : StrongDual ℝ X, ‖ξ‖ ≤ freq ∧
            SlowPair J (registeredPrimaryWidth (d t)) z ξ O
              (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (base t * h ^ (-par.η))) →
      ∀ (mass intensity shape frequency : ℝ≥0),
      1 ≤ mass → 1 ≤ intensity → 1 ≤ shape →
      let v : Pos := ⟨Real.sqrt (h ^ (e + 2 * par.β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let chart := returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depth
      let price := sampledPrimarySeedRate count (mass * intensity) shape frequency chart J
      ∃ (φ : Key → M → ℝ) (tune : Key → ℝ),
        let live := site.withMaterialPhases φ tune
        U.weight.mean = 0 ∧ HasOnlyLeftLabels U ∧
        ∃ cover : MixedPrimaryCover live U,
          (∀ j, cover.primary j = Sum.inl j.val) ∧
          cover.countRate = count.coefficient ∧ (cover.loss : ℝ) = (count.loss : ℝ) * τ ∧
          ∀ (i : Fin 3) b z, z ∈ site.obs b →
            live.observedVelocityWindow U b (quarticFeedbackSourceOrder m depth i) v price τ 0 z := by
  intro depth J τ e roomCap count
  obtain ⟨limDraw, hDraw⟩ := primary_draw_cover (M := M) (L := idx) par dv power pos maxSheet maxSlot overlap
  obtain ⟨limObs, hObs⟩ := history_observed_primary (M := M) (L := idx) par pos m freq base atom an
  refine ⟨⟨min (limDraw : ℝ) (limObs : ℝ), lt_min limDraw.property limObs.property⟩, ?_⟩
  intro site small collar h u s d step cnt Room _ index owner center inside many K compact
    sheets slots hs ha family label U retained mass intensity shape frequency large thick strong v chart price
  have sn : ∀ t : Fin levels, 0 ≤ s t := fun t ↦ pow_nonneg (Real.rpow_nonneg site.positive.le _) _
  let keepPred := fun (t : Fin levels) (y : label t) (_ : ℝ) (f g : M → Y) ↦
    let ob := site.chart (owner y.1)
    let z := physicalLatticeSite (step t : ℝ) y.2.2.1.val
    let O := ball (center y.1) (8 * (u : ℝ))
    O ⊆ ob.target ∧ 0 ≤ base t ∧
    ∃ ξ : StrongDual ℝ X, ‖ξ‖ ≤ freq ∧
      SlowPair J (registeredPrimaryWidth (d t)) z ξ O
        (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (base t * h ^ (-par.η))
  obtain ⟨slot, hsched, cover, hsrc, hprim, hrate, hloss, hplaced⟩ :=
    hDraw site (small.trans (min_le_left _ _)) index owner center u rfl inside many
      K compact sheets slots hs ha family s atom sn keepPred (fun t ↦ by
        obtain ⟨loc, body, hloc⟩ := retained t
        refine ⟨loc, body, fun pt ↦ ?_⟩
        obtain ⟨hgeo, hwave, wt, f, g, hwt, hre, him, htf, htg, hO, hbn, hξ⟩ := hloc pt
        exact ⟨hgeo, hwave, wt, f, g, hwt, hre, him, htf, htg, hO, hbn, hξ⟩)
  let ix := historyRetainedIndex family slot
  let room := fun j ↦ index (ix j).2.1
  let pt := fun j ↦ physicalLatticeSite (step (ix j).1 : ℝ) (ix j).2.2.2.1.val
  have hξ_exists (j : Fin (Fintype.card (PhysicalBand.Label family))) :
      ∃ ξ : StrongDual ℝ X, ‖ξ‖ ≤ freq ∧
        ∃ (wt : ℝ) (f g : M → Y),
          wt ∈ Ioc (0 : ℝ) (((step (ix j).1 : ℝ) / d (ix j).1) ^ n * atom (ix j).1) ∧
          U.weight.realField j = Real.sqrt (s (ix j).1) • Real.sqrt wt • f ∧
          U.weight.imagField j = Real.sqrt (s (ix j).1) • Real.sqrt wt • g ∧
          SlowPair J (registeredPrimaryWidth (d (ix j).1)) (pt j) ξ (ball (center (room j)) (8 * (u : ℝ)))
            (f ∘ ((site.chart (cover.source j)).symm : X → M))
            (g ∘ ((site.chart (cover.source j)).symm : X → M)) (base (ix j).1 * h ^ (-par.η)) := by
    obtain ⟨_, _, _, _, wt, f, g, hwt, hre, him, _, _, _, _, ξ, hξ, hsp⟩ := hplaced j
    refine ⟨ξ, hξ, wt, f, g, hwt, hre, him, ?_⟩
    rw [hsrc]
    exact hsp
  choose ξ hξ_spec using hξ_exists
  let offset := fun j ↦ -(ξ j (pt j))
  let φ := historyPad (fun j ↦
    (collar.affine site.center site.scale (cover.source j) (ξ j) (offset j)).phase) 0
  let tune := historyPad (PhysicalBand.wave family) 1
  have hvel := hObs site (small.trans (min_le_right _ _)) collar family hsched cover
    (fun j ↦ center (room j)) pt ξ count mass intensity shape frequency
    large thick strong (le_of_eq hrate) (le_of_eq hloss) (fun j ↦ by
      obtain ⟨hit, nearby, _, _, wt, f, g, hwt, hre, him, _, _, hO, hbn, _⟩ := hplaced j
      obtain ⟨hξ, wt', f', g', hwt', hre', him', hsp'⟩ := hξ_spec j
      have hsrcj : cover.source j = owner (room j) := congrFun hsrc j
      have hix1 : (ix j).1 = (PhysicalBand.read family j).1 := rfl
      refine ⟨hit, ?_, ?_, hbn, hξ, wt', f', g', hwt'.2, hre', him', hsp'⟩
      · intro x hx
        have hn := nearby x hx
        rwa [hsrcj]
      · rwa [hsrcj])
  have hUleft : HasOnlyLeftLabels U := fun j k ↦ by
    change Finsupp.single (Sum.inl j.val) (1 : ℤ) (Sum.inr k) = 0
    exact Finsupp.single_eq_of_ne (by simp)
  exact ⟨φ, tune, rfl, hUleft, historyInstalledCover φ tune cover, hprim, hrate, hloss, hvel⟩

/-- **Stage-2 right-register `P` draw → `MixedPrimaryCover live_both P` + tight slot-1
`observedVelocityWindow` on `Sum.inr` (preserving all left-register `Sum.inl` phases untouched)**:
combines `stage0_primary_draw_cover_and_velocity`, `totalRight_cover`,
`totalRight_observedVelocityWindow_scale_promote`, and `mixedFourthZeroForm_mergeLeftRight`. -/
theorem stage2_right_primary_draw_cover_and_velocity
    (par : PhysicalFeedbackParameters n stage) (dv : Test → ℕ) (power : Test → Pos)
    (pos : 0 < levels) (maxSheet maxSlot overlap : ℕ)
    (m : ℕ) (freq : ℝ) (base atom : Fin levels → ℝ) (an : ∀ t, 0 ≤ atom t) :
    let depth := nativeGridFeedbackDepth n stage
    let J := quarticFeedbackOrder m depth
    let τ := par.β + par.η
    let e := blockExponent stage
    let roomCap := normalRegionCount n (Fintype.card idx) overlap
    let count := samplingGridCountRate n ((levels * roomCap) * maxSheet * maxSlot) 2 dv power
    ∃ limit : Pos,
      ∀ (site : Site), site.amplitude ≤ (limit : ℝ) →
      ∀ (collar : MaterialPhaseCollar site.atlas site.window)
        (φ_L : Key → M → ℝ) (tune_L : Key → ℝ) (L_A : ℝ≥0),
      let h := site.amplitude
      let A_tight := site.δ ^ (-3 : ℝ) * h ^ (-2 * (L_A : ℝ) * τ)
      let u : Pos := ⟨33 * h ^ (e / 2 - e / 640) / 128,
        div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos site.positive _)) (by norm_num)⟩
      let s := fun t : Fin levels ↦ (h ^ (e / 4096)) ^ t.val
      let d := fun t : Fin levels ↦ (⟨bandWidth par levels h t.succ.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
      let step := fun t ↦ (⟨(d t : ℝ) * h ^ par.β,
        mul_pos (d t).property (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
      ∀ {cnt : ℕ} {Room : Type} [Fintype Room] (index : Fin cnt ≃ Room)
        (owner : Room → idx) (center : Room → X),
      (∀ i, closedBall (center i) (4 * (u : ℝ)) ⊆ (site.chart (owner i)).target) →
      (∀ x, (Finset.univ.filter (fun i ↦ x ∈ tsupport
        (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap) →
      ∀ (K : Room → Set X) (compact : ∀ i, IsCompact (K i)) (sheets slots : Room → ℕ),
      (∀ i, sheets i ≤ maxSheet) → (∀ i, slots i ≤ maxSlot) →
      ∀ (family : Fin levels → PhysicalBand n M),
      let label := fun t ↦ HistoryLayerLabels K compact sheets slots (step t)
      let P := totalRight family (fun t ↦ A_tight * s t)
      (∀ t, ∃ (locate : Fin (family t).count ↪ label t)
          (body : Fin (family t).count → Set M), ∀ pt,
        let y := locate pt
        let z := physicalLatticeSite (step t : ℝ) y.2.2.1.val
        let ob := site.chart (owner y.1)
        let O := ball (center y.1) (8 * (u : ℝ))
        (IsClosed (body pt) ∧ body pt ⊆ site.window (owner y.1) ∧
          tsupport ((family t).primary.realPosition pt) ⊆ body pt ∧
          tsupport ((family t).primary.imagPosition pt) ⊆ body pt ∧
          z ∈ closedBall (center y.1) (4 * (u : ℝ)) ∧
          ∀ x ∈ body pt, ‖ob x - z‖ ≤ (d t : ℝ) * (2 / h ^ par.β)) ∧
        (family t).wavelength pt = (d t : ℝ) ^ 2 ∧
        ∃ (wt : ℝ) (f g : M → Y),
          wt ∈ Ioc (0 : ℝ) (((step t : ℝ) / d t) ^ n * atom t) ∧
          (family t).primary.realPosition pt = Real.sqrt wt • f ∧
          (family t).primary.imagPosition pt = Real.sqrt wt • g ∧
          tsupport f ⊆ body pt ∧ tsupport g ⊆ body pt ∧
          O ⊆ ob.target ∧ 0 ≤ base t ∧
          ∃ ξ : StrongDual ℝ X, ‖ξ‖ ≤ freq ∧
            SlowPair J (registeredPrimaryWidth (d t)) z ξ O
              (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (base t * h ^ (-par.η))) →
      ∀ (mass intensity shape frequency : ℝ≥0),
      1 ≤ mass → 1 ≤ intensity → 1 ≤ shape →
      let v : Pos := ⟨Real.sqrt (h ^ (e + 2 * par.β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let chart := returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depth
      let price := sampledPrimarySeedRate count (mass * intensity) shape frequency chart J
      ∃ (φ_R : Key → M → ℝ) (tune_R : Key → ℝ),
        let live_both := site.withMaterialPhases (mergeLeftRightPhases φ_L φ_R) (mergeLeftRightWaves tune_L tune_R)
        P.weight.mean = 0 ∧ HasOnlyRightLabels P ∧ HasRightComponent P ∧
        ∃ coverP : MixedPrimaryCover live_both P,
          (∀ j, coverP.primary j = Sum.inr j.val) ∧
          coverP.countRate = count.coefficient ∧ (coverP.loss : ℝ) = (count.loss : ℝ) * τ ∧
          (∀ b z, z ∈ site.obs b →
            ((P.occupiedLetters {(site.chart b).symm z}).card : ℝ) ≤
              (count.coefficient : ℝ) * h ^ (-((count.loss : ℝ) * τ))) ∧
          ∀ (i : Fin 3) b z, z ∈ site.obs b →
            live_both.observedVelocityWindow P b (quarticFeedbackSourceOrder m depth i) v
              ⟨price.coefficient, price.loss + L_A⟩ τ 1 z := by
  intro depth J τ e roomCap count
  obtain ⟨lim0, h0⟩ := stage0_primary_draw_cover_and_velocity (M := M) (idx := idx)
    par dv power pos maxSheet maxSlot overlap m freq base atom an
  refine ⟨lim0, ?_⟩
  intro site small collar φ_L tune_L L_A h A_tight u s d step cnt Room _ index owner center
    inside many K compact sheets slots hs ha family label P retained mass intensity shape frequency
    large thick strong v chart price
  obtain ⟨φ_R, tune_R, _, _, cover₀, _, hrate, hloss, hvel₀⟩ :=
    h0 site small collar index owner center inside many K compact sheets slots hs ha family retained
      mass intensity shape frequency large thick strong
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hApos : 0 < A_tight := mul_pos (Real.rpow_pos_of_pos hδpos _) (Real.rpow_pos_of_pos site.positive _)
  have sn : ∀ t : Fin levels, 0 ≤ s t := fun t ↦ pow_nonneg (Real.rpow_nonneg site.positive.le _) _
  let live_both := site.withMaterialPhases (mergeLeftRightPhases φ_L φ_R) (mergeLeftRightWaves tune_L tune_R)
  let cover₀_site : MixedPrimaryCover site (PhysicalBand.total family s) :=
    { source := cover₀.source, body := cover₀.body, primary := cover₀.primary,
      closed := cover₀.closed, realBody := cover₀.realBody, imagBody := cover₀.imagBody,
      label := cover₀.label, countRate := cover₀.countRate, loss := cover₀.loss, count := cover₀.count }
  let coverP_site := totalRight_cover family s hApos.le sn cover₀_site
  let coverP : MixedPrimaryCover live_both P := historyInstalledCover _ _ coverP_site
  refine ⟨φ_R, tune_R, totalRight_mean_zero _ _, totalRight_hasOnlyRightLabels _ _,
    totalRight_hasRightComponent _ _, coverP, fun _ ↦ rfl, hrate, hloss, ?_, ?_⟩
  · intro b z hz
    have hocc := totalRight_occupiedLetters_le_active family s hApos.le sn cover₀_site b z hz
    rw [show cover₀_site.countRate = count.coefficient from hrate,
        show (cover₀_site.loss : ℝ) = (count.loss : ℝ) * τ from hloss] at hocc
    exact hocc
  · intro i b z hz
    exact totalRight_observedVelocityWindow_scale_promote site φ_L φ_R tune_L tune_R family s sn
      L_A τ b (quarticFeedbackSourceOrder m depth i) v price z (hvel₀ i b z hz)

end PrimaryAndRightDrawPackages

#print axioms refinement_depth_of_goal
#print axioms stage2RefinementDepth
#print axioms stage2RefinementDepth_pos
#print axioms stage2RefinementDepth_spec
#print axioms stage2HighOrder
#print axioms stage2HighOrder_le_sourceOrder
#print axioms stage2_m_exit_le_highOrder
#print axioms meanObservationPrice_mono
#print axioms meanObservationPrice_const_smul
#print axioms stage2_tight_scale_le
#print axioms stage2_tight_error_paid
#print axioms stage2MovementCap
#print axioms stage2MovementCap_spec
#print axioms rightPrimaryLabel
#print axioms HasOnlyLeftLabels
#print axioms HasOnlyRightLabels
#print axioms HasRightComponent
#print axioms hasOnlyLeftLabels_of_primaryCover
#print axioms mergeLeftRightPhases
#print axioms mergeLeftRightWaves
#print axioms totalRight
#print axioms totalRight_mean_zero
#print axioms totalRight_hasOnlyRightLabels
#print axioms totalRight_hasRightComponent
#print axioms totalRight_fields_scale
#print axioms totalRight_diagonal
#print axioms totalRight_cover
#print axioms totalRight_occupiedLetters_le_active
#print axioms carrierTable_mergeLeftRight_left
#print axioms observedVelocityWindow_mergeLeftRight_left
#print axioms mixedFourthZeroForm_mergeLeftRight
#print axioms totalRight_observedVelocityWindow_scale_promote
#print axioms mixedFourthZeroForm_right_append
#print axioms mixedFourthZeroTensor_right_append
#print axioms realize_bands_from
#print axioms scaleMeans
#print axioms finiteNormalMean_scaleMeans
#print axioms arbitrary_target_band_telescope
#print axioms materialGridMeanData_of_fourthMeans
#print axioms refinement_band_of_priced_tensor
#print axioms stage2_fourth_mean_of_refinement_tower
#print axioms stage2_fine_primary_and_mean_of_split_stages
#print axioms FundedRoomRowFamily
#print axioms physicalMixedSite_reference_eq_ag_smoothed
#print axioms updatedRoomCharts_at_physicalMixedSite
#print axioms PrepaidRoomStepLeaf
#print axioms measured_band_step_of_room_leaf
#print axioms stage0_primary_layer_of_room_leaf
#print axioms stage2_fine_primary_and_mean_of_room_leaf
#print axioms primaryComponents_of_homogeneous_bounds
#print axioms stage0_primary_draw_cover_and_velocity
#print axioms stage2_right_primary_draw_cover_and_velocity

end CriticalEmbedding.Feedback.Neon2RoomToPrimary
