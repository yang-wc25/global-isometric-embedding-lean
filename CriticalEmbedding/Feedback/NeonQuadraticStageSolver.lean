import CriticalEmbedding.Feedback.SpatialReturnComponents
import CriticalEmbedding.Feedback.HistoryCompleteSplit

/-! # Unconditional quantifier-ordered quadratic stage solver

Pre-state threshold and price-discharge engine for the quadratic stage
`QuarticComponentSolve ... 1 (quarticSecondForcing L.demand V.weight) ... 5 5 {B}`
and its registered split stage `RegisteredSplitStage ... V V V 0`.

All amplitude caps, mode-discount schedules, unit-inverse contractions, and
block velocity/comparison price ceilings are elected before `blocks` and
before the reached state `(r, p)`.  The primary `V : MixedPhysicalWeight`
may be either the unperturbed primary `U` or a smooth mean perturbation
`V = U.displaced B C x y` (with identical primary cover and upgraded native
estimates).
-/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-! ## Section 1: Pure arithmetic, monotonicity, and block-budget lemmas

Every lemma in this section is completely stripped of manifold, atlas, site,
blocks, and iteration-state parameters.
-/

section PureArithmetic

private theorem fixed_threshold_mul_le_one {K a h x : ℝ}
    (hK : 0 ≤ K) (ha : 0 < a) (hh : 0 < h)
    (ht : h ≤ fixedSourceThreshold K a 1) (hx : x ≤ K) :
    x * h ^ a ≤ 1 := by
  have paid := (fixedSourceThreshold_spec hK ha zero_lt_one).2.2 h 1 hh ht
    zero_lt_one le_rfl 1 le_rfl K hK le_rfl
  rw [one_mul, pow_one, mul_comm] at paid
  exact (mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hh.le a)).trans paid

private theorem fixed_threshold_schedule {K h : ℝ}
    (hK : 0 ≤ K) (hh : 0 < h) (ht : h ≤ fixedSourceThreshold K (1 / 40) 1) :
    ∀ coeff gain : ℝ, coeff ≤ K → 1 / 40 ≤ gain → coeff * h ^ gain ≤ 1 := by
  intro coeff gain hc hg
  have h1 : h ≤ 1 := ht.trans (fixedSourceThreshold_spec hK (by norm_num) zero_lt_one).2.1.le
  by_cases hneg : coeff ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg (Real.rpow_nonneg hh.le gain)).trans zero_le_one
  · have hpos : 0 < coeff := lt_of_not_ge hneg
    have hpow : h ^ gain ≤ h ^ (1 / 40 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hh h1 hg
    have step : coeff * h ^ gain ≤ K * h ^ (1 / 40 : ℝ) :=
      (mul_le_mul_of_nonneg_left hpow hpos.le).trans
        (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hh.le _))
    exact step.trans (fixed_threshold_mul_le_one hK (by norm_num) hh ht le_rfl)

private theorem mixedMovementPrice_mono_det {T d₁ d₂ K : ℝ} {m L : ℕ}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hd : d₁ ≤ d₂) :
    mixedMovementPrice T d₁ K m L ≤ mixedMovementPrice T d₂ K m L := by
  unfold mixedMovementPrice
  have hP : 0 ≤ packetTransitionPrice T (m + 2) := by
    unfold packetTransitionPrice; positivity
  have hL : 0 ≤ ((L + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2K : 0 ≤ 2 * K := by linarith
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd h2K) (mul_nonneg hP hL)

private theorem mixedLastPrice_mono_det {T C d₁ d₂ K : ℝ} {m L : ℕ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hK : 0 ≤ K) (hd₁ : 0 ≤ d₁) (hd : d₁ ≤ d₂) :
    mixedLastPrice T C d₁ K m L ≤ mixedLastPrice T C d₂ K m L := by
  unfold mixedLastPrice
  have hS : 0 ≤ ∑ a ∈ Finset.range (m + 1), packetTransportPrice T a :=
    Finset.sum_nonneg fun _ _ ↦ by unfold packetTransportPrice; positivity
  have hCd : (C * d₁) ^ (L + 1) ≤ (C * d₂) ^ (L + 1) :=
    pow_le_pow_left₀ (mul_nonneg hC hd₁) (mul_le_mul_of_nonneg_left hd hC) (L + 1)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCd hK) hS

private theorem affine_chain_price_mono
    {m₁ m₂ c₁ c₂ cut₁ cut₂ seed₁ seed₂ r₁ r₂ : ℝ} {deg : ℕ}
    (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂)
    (hcut₁ : 0 ≤ cut₁) (hcut : cut₁ ≤ cut₂)
    (hseed₁ : 0 ≤ seed₁) (hseed : seed₁ ≤ seed₂)
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (hm : m₁ ≤ m₂) :
    m₁ + c₁ * (cut₁ * (1 + 2 * r₁) ^ deg * seed₁) ≤
      m₂ + c₂ * (cut₂ * (1 + 2 * r₂) ^ deg * seed₂) := by
  have hr₂ : 0 ≤ r₂ := hr₁.trans hr
  have hp₁ : 0 ≤ (1 + 2 * r₁) ^ deg := pow_nonneg (by linarith) deg
  have hp₂ : 0 ≤ (1 + 2 * r₂) ^ deg := pow_nonneg (by linarith) deg
  have hpow : (1 + 2 * r₁) ^ deg ≤ (1 + 2 * r₂) ^ deg :=
    pow_le_pow_left₀ (by linarith) (by linarith) deg
  have hB₁ : 0 ≤ cut₁ * (1 + 2 * r₁) ^ deg * seed₁ :=
    mul_nonneg (mul_nonneg hcut₁ hp₁) hseed₁
  have hB : cut₁ * (1 + 2 * r₁) ^ deg * seed₁ ≤ cut₂ * (1 + 2 * r₂) ^ deg * seed₂ :=
    mul_le_mul (mul_le_mul hcut hpow hp₁ (hcut₁.trans hcut))
      hseed hseed₁ (mul_nonneg (hcut₁.trans hcut) hp₂)
  exact add_le_add hm (mul_le_mul hc hB hB₁ (hc₁.trans hc))

private theorem contraction_mono_det_gap {u d₁ d₂ g₁ g₂ h : ℝ}
    (hu : 0 ≤ u) (hd₁ : 0 ≤ d₁) (hd : d₁ ≤ d₂) (hg : g₁ ≤ g₂)
    (hh : 0 < h) (h1 : h ≤ 1) (paid : u * (d₂ * h ^ g₁) ≤ 1) :
    u * (d₁ * h ^ g₂) ≤ 1 := by
  have hpow : h ^ g₂ ≤ h ^ g₁ := Real.rpow_le_rpow_of_exponent_ge hh h1 hg
  have hprod : d₁ * h ^ g₂ ≤ d₂ * h ^ g₁ :=
    mul_le_mul hd hpow (Real.rpow_nonneg hh.le _) (hd₁.trans hd)
  exact (mul_le_mul_of_nonneg_left hprod hu).trans paid

private theorem reserve_mono {c₁ c₂ l₁ l₂ s₁ s₂ B : ℝ} {deg : ℕ}
    (hc : c₁ ≤ c₂) (hl : l₁ ≤ l₂) (hs : s₁ ≤ s₂)
    (hB : c₂ + (deg : ℝ) * l₂ + s₂ ≤ B) :
    c₁ + (deg : ℝ) * l₁ + s₁ ≤ B :=
  (add_le_add (add_le_add hc (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg deg))) hs).trans hB

private theorem block_prices_mono_nnreal {K K' E E' : Fin 4 → ℝ≥0} {m : ℕ}
    (hK : ∀ i, K i ≤ K' i) (hE : ∀ i, E i ≤ E' i) :
    quarticBlockVelocityPrice K ≤ quarticBlockVelocityPrice K' ∧
      quarticBlockComparisonPrice m K E ≤ quarticBlockComparisonPrice m K' E' := by
  have sK : ∑ i, K i ≤ ∑ i, K' i := Finset.sum_le_sum fun i _ ↦ hK i
  have sE : ∑ i, E i ≤ ∑ i, E' i := Finset.sum_le_sum fun i _ ↦ hE i
  constructor
  · exact mul_le_mul_of_nonneg_left sK (by positivity)
  · exact add_le_add (mul_le_mul_of_nonneg_left sE (by positivity))
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left' sK 2) (by positivity))
        (by positivity))

private theorem fin4_sum_primary_and_three (a b : ℝ≥0) :
    ∑ i : Fin 4, (![a, b, b, b] : Fin 4 → ℝ≥0) i = a + 3 * b := by
  rw [Fin.sum_univ_four]
  change a + b + b + b = a + 3 * b
  ring

/-- Pre-state block velocity and comparison price bounds for any 4-slot fee
allocation dominated by `(P₀, P₁, P₁, P₁)`. -/
theorem quartic_block_prices_of_slot_cap {K E : Fin 4 → ℝ≥0} {m : ℕ} {P₀ P₁ : ℝ≥0}
    (hK : ∀ i : Fin 4, K i ≤ (![P₀, P₁, P₁, P₁] : Fin 4 → ℝ≥0) i)
    (hE : ∀ i : Fin 4, E i ≤ (![P₀, P₁, P₁, P₁] : Fin 4 → ℝ≥0) i) :
    quarticBlockVelocityPrice K ≤ 4 * (P₀ + 3 * P₁) ∧
      quarticBlockComparisonPrice m K E ≤
        4 * (P₀ + 3 * P₁) + 2 ^ m * (10 * (P₀ + 3 * P₁) ^ 2) := by
  have mono := block_prices_mono_nnreal (m := m) hK hE
  have hsum := fin4_sum_primary_and_three P₀ P₁
  constructor
  · refine mono.1.trans_eq ?_
    unfold quarticBlockVelocityPrice
    rw [hsum]
  · refine mono.2.trans_eq ?_
    unfold quarticBlockComparisonPrice
    rw [hsum]

/-- Pre-state block velocity and comparison bounds for `(1, 5, 5, 5)`, matching
`physicalQuarticPacketSolve_of_two_widths` (`4 * 16 = 64` and `64 + 2^m * 2560`). -/
theorem quartic_block_prices_of_five {K E : Fin 4 → ℝ≥0} {m : ℕ}
    (hK : ∀ i : Fin 4, K i ≤ (![1, 5, 5, 5] : Fin 4 → ℝ≥0) i)
    (hE : ∀ i : Fin 4, E i ≤ (![1, 5, 5, 5] : Fin 4 → ℝ≥0) i) :
    quarticBlockVelocityPrice K ≤ 64 ∧
      quarticBlockComparisonPrice m K E ≤ 64 + 2 ^ m * 2560 := by
  have h := quartic_block_prices_of_slot_cap (m := m) hK hE
  refine ⟨h.1.trans_eq (by norm_num), h.2.trans_eq ?_⟩
  norm_num

/-- Pre-state block velocity and comparison bounds for uniform fee `5` across
all four slots (matching `feedbackComponents_of_split_stages`). -/
theorem quartic_block_prices_of_uniform_five {K E : Fin 4 → ℝ≥0} {m : ℕ}
    (hK : ∀ i : Fin 4, K i ≤ 5) (hE : ∀ i : Fin 4, E i ≤ 5) :
    quarticBlockVelocityPrice K ≤ 80 ∧
      quarticBlockComparisonPrice m K E ≤ 80 + 2 ^ m * 4000 := by
  have h := quartic_block_prices_of_slot_cap (P₀ := 5) (P₁ := 5) (m := m)
    (fun i ↦ by fin_cases i <;> exact hK _) (fun i ↦ by fin_cases i <;> exact hE _)
  refine ⟨h.1.trans_eq (by norm_num), h.2.trans_eq ?_⟩
  norm_num

/-- Pre-state block velocity and comparison bounds for a general mean-price
ceiling `M₀` (`K₀ ≤ 1` and `K₁, K₂, K₃ ≤ M₀ + 1`). -/
theorem quartic_block_prices_of_mean_cap {K E : Fin 4 → ℝ≥0} {m : ℕ} {M₀ : ℝ≥0}
    (hK : ∀ i : Fin 4, K i ≤ (![1, M₀ + 1, M₀ + 1, M₀ + 1] : Fin 4 → ℝ≥0) i)
    (hE : ∀ i : Fin 4, E i ≤ (![1, M₀ + 1, M₀ + 1, M₀ + 1] : Fin 4 → ℝ≥0) i) :
    quarticBlockVelocityPrice K ≤ 4 * (1 + 3 * (M₀ + 1)) ∧
      quarticBlockComparisonPrice m K E ≤
        4 * (1 + 3 * (M₀ + 1)) + 2 ^ m * (10 * (1 + 3 * (M₀ + 1)) ^ 2) :=
  quartic_block_prices_of_slot_cap (m := m) hK hE

end PureArithmetic

/-! ## Section 2: Smooth mean perturbations `V = U + δM` and `V = U + x B + y C`

Perturbing the smooth mean of a `MixedPhysicalWeight` preserves its oscillatory
modes, integer labels, and `MixedPrimaryCover` identically, while upgrading its
`Native` packet bounds by the triangle inequality.
-/

section DisplacedPrimary

variable {κ «ι» M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

private theorem quarticWeight_field_smooth (W : QuarticWeight n M) :
    ContMDiff IM IY ∞ W.field := by
  classical
  change ContMDiff IM IY ∞ (W.mean + ∑ j : Fin W.count, W.realField j)
  exact W.meanSmooth.add
    (contMDiff_finsetSum' (t := Finset.univ) (f := W.realField) (fun j _ ↦ W.realSmooth j))

omit [IsManifold 𝓘(ℝ, X) ∞ M] in
private theorem nativePacketBound_add_local
    {e : OpenPartialHomeomorph M X} (he : e ∈ maximalAtlas IM ∞ M)
    {z : X} (hz : z ∈ e.target) {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {f g : M → Y} (hf : ContMDiff IM IY ∞ f) (hg : ContMDiff IM IY ∞ g)
    {P R : ℝ} (hfP : NativePacketBound e z m δ f P) (hgR : NativePacketBound e z m δ g R) :
    NativePacketBound e z m δ (f + g) (P + R) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add hfP.1 hgR.1), ?_⟩
  intro j hj
  have reg (u : M → Y) (hu : ContMDiff IM IY ∞ u) :
      ContDiffAt ℝ (j + 1 : ℕ) (u ∘ (e.symm : X → M)) z :=
    ((hu.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn.contDiffAt
      (e.open_target.mem_nhds hz)).of_le (by simp)
  change δ ^ j * ‖iteratedFDerivWithin ℝ (j + 1)
    ((f ∘ (e.symm : X → M)) + (g ∘ (e.symm : X → M))) e.target z‖ ≤ P + R
  rw [iteratedFDerivWithin_of_isOpen (j + 1) e.open_target hz,
    iteratedFDeriv_add_apply (reg f hf) (reg g hg)]
  have h1 := hfP.2 j hj
  have h2 := hgR.2 j hj
  rw [iteratedFDerivWithin_of_isOpen (j + 1) e.open_target hz] at h1 h2
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hδ j)).trans
    (by rw [mul_add]; exact add_le_add h1 h2)

omit [IsManifold 𝓘(ℝ, X) ∞ M] in
private theorem nativePacketBound_const_smul_local
    {e : OpenPartialHomeomorph M X} (he : e ∈ maximalAtlas IM ∞ M)
    {z : X} (hz : z ∈ e.target) {m : ℕ} {δ : ℝ}
    (c : ℝ) {f : M → Y} (hf : ContMDiff IM IY ∞ f)
    {P : ℝ} (hfP : NativePacketBound e z m δ f P) :
    NativePacketBound e z m δ (c • f) (|c| * P) := by
  refine ⟨?_, ?_⟩
  · change ‖c • f (e.symm z)‖ ≤ |c| * P
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hfP.1 (abs_nonneg c)
  · intro j hj
    have reg : ContDiffAt ℝ (j + 1 : ℕ) (f ∘ (e.symm : X → M)) z :=
      ((hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn.contDiffAt
        (e.open_target.mem_nhds hz)).of_le (by simp)
    change δ ^ j * ‖iteratedFDerivWithin ℝ (j + 1) (c • (f ∘ (e.symm : X → M))) e.target z‖ ≤ |c| * P
    rw [iteratedFDerivWithin_of_isOpen (j + 1) e.open_target hz,
      iteratedFDeriv_const_smul_apply (a := c) reg, norm_smul, Real.norm_eq_abs]
    have h1 := hfP.2 j hj
    rw [iteratedFDerivWithin_of_isOpen (j + 1) e.open_target hz] at h1
    calc
      δ ^ j * (|c| * ‖iteratedFDeriv ℝ (j + 1) (f ∘ (e.symm : X → M)) z‖)
          = |c| * (δ ^ j * ‖iteratedFDeriv ℝ (j + 1) (f ∘ (e.symm : X → M)) z‖) := by ring
      _ ≤ |c| * P := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)

private theorem nativePacketBound_quarticWeight_field
    (W : QuarticWeight n M)
    {e : OpenPartialHomeomorph M X} (he : e ∈ maximalAtlas IM ∞ M)
    {z : X} (hz : z ∈ e.target) {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {meanPrice : ℝ} {wordPrice : Fin W.count → ℝ}
    (hm : NativePacketBound e z m δ W.mean meanPrice)
    (hw : ∀ a, NativePacketBound e z m δ (W.realField a) (wordPrice a)) :
    NativePacketBound e z m δ W.field (meanPrice + ∑ a, wordPrice a) := by
  classical
  have parts (S : Finset (Fin W.count)) :
      ContMDiff IM IY ∞ (W.mean + ∑ a ∈ S, W.realField a) ∧
        NativePacketBound e z m δ (W.mean + ∑ a ∈ S, W.realField a)
          (meanPrice + ∑ a ∈ S, wordPrice a) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, add_zero] using And.intro W.meanSmooth hm
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      rw [show W.mean + (W.realField a + ∑ l ∈ S, W.realField l) =
            (W.mean + ∑ l ∈ S, W.realField l) + W.realField a by abel,
          show meanPrice + (wordPrice a + ∑ l ∈ S, wordPrice l) =
            (meanPrice + ∑ l ∈ S, wordPrice l) + wordPrice a by abel]
      exact ⟨ih.1.add (W.realSmooth a),
        nativePacketBound_add_local he hz hδ ih.1 (W.realSmooth a) ih.2 (hw a)⟩
  exact (parts Finset.univ).2

/-- Add a smooth mean perturbation `δM` to a mixed physical weight without
altering its oscillatory modes, wavelengths, or integer labels. -/
def MixedPhysicalWeight.shiftMean (U : MixedPhysicalWeight κ n M)
    (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM) : MixedPhysicalWeight κ n M where
  weight := { U.weight with
    mean := U.weight.mean + δM
    meanSmooth := U.weight.meanSmooth.add hδM }
  label := U.label

theorem MixedPhysicalWeight.shiftMean_field (U : MixedPhysicalWeight κ n M)
    (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM) :
    (U.shiftMean δM hδM).weight.field = U.weight.field + δM := by
  unfold QuarticWeight.field shiftMean
  dsimp only
  abel

/-- Shifting the smooth mean preserves `MixedPrimaryCover` identically
(same count rate, loss, sources, bodies, and labels). -/
def MixedPrimaryCover.shiftMean {L : MixedPhysicalSite κ «ι» n M}
    {U : MixedPhysicalWeight κ n M} (cover : MixedPrimaryCover L U)
    (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM) :
    MixedPrimaryCover L (U.shiftMean δM hδM) where
  source := cover.source
  body := cover.body
  primary := cover.primary
  closed := cover.closed
  realBody := cover.realBody
  imagBody := cover.imagBody
  label := cover.label
  countRate := cover.countRate
  loss := cover.loss
  count := cover.count

/-- Shifting the smooth mean upgrades `MixedPhysicalWeight.Native` by adding
the perturbation's `NativePacketBound` to `meanPrice`. -/
def MixedPhysicalWeight.Native.shiftMean {L : MixedPhysicalSite κ «ι» n M}
    {U : MixedPhysicalWeight κ n M} {grade : ℕ}
    (nat : U.Native L.chart L.obs grade L.δ)
    (δM : M → Y) (hδM : ContMDiff IM IY ∞ δM)
    (δPrice : «ι» → X → ℝ)
    (hδ : ∀ b z, z ∈ L.obs b → NativePacketBound (L.chart b) z grade L.δ δM (δPrice b z)) :
    (U.shiftMean δM hδM).Native L.chart L.obs grade L.δ where
  meanPrice := fun b z ↦ nat.meanPrice b z + δPrice b z
  wordPrice := nat.wordPrice
  mean := fun b z hz ↦
    nativePacketBound_add_local
      (nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale)
      (nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) (L.center b) L.scale hz)
      (Real.rpow_nonneg L.positive.le _)
      U.weight.meanSmooth hδM (nat.mean b z hz) (hδ b z hz)
  both := nat.both

/-- Smooth displacement `V = U + x • B.field + y • C.field` formed by absorbing
the smooth global fields `x • B.field + y • C.field` into the mean of `U`. -/
def MixedPhysicalWeight.displaced (U : MixedPhysicalWeight κ n M)
    (B C : QuarticWeight n M) (x y : ℝ) : MixedPhysicalWeight κ n M :=
  U.shiftMean (x • B.field + y • C.field)
    ((contMDiff_const_rescale _ (quarticWeight_field_smooth B) x).add
      (contMDiff_const_rescale _ (quarticWeight_field_smooth C) y))

theorem MixedPhysicalWeight.displaced_field (U : MixedPhysicalWeight κ n M)
    (B C : QuarticWeight n M) (x y : ℝ) :
    (U.displaced B C x y).weight.field = U.weight.field + (x • B.field + y • C.field) :=
  U.shiftMean_field _ _

theorem MixedPhysicalWeight.displaced_zero_right (U : MixedPhysicalWeight κ n M)
    (B C : QuarticWeight n M) (x : ℝ) :
    (U.displaced B C x 0).weight.field = U.weight.field + x • B.field := by
  rw [U.displaced_field, zero_smul, add_zero]

theorem quarticSecondForcing_displaced
    (T : SymmetricTensorSection (I := IM) (M := M))
    (U : MixedPhysicalWeight κ n M) (B C : QuarticWeight n M) (x y : ℝ) :
    quarticSecondForcing T (U.displaced B C x y).weight =
      T.val - inducedMetric (I := IM) (U.weight.field + (x • B.field + y • C.field)) := by
  unfold quarticSecondForcing
  rw [U.displaced_field]

/-- Any primary cover of `U` is immediately a primary cover of `U.displaced B C x y`
with identical `countRate` and `loss`. -/
def MixedPrimaryCover.displaced {L : MixedPhysicalSite κ «ι» n M}
    {U : MixedPhysicalWeight κ n M} (cover : MixedPrimaryCover L U)
    (B C : QuarticWeight n M) (x y : ℝ) :
    MixedPrimaryCover L (U.displaced B C x y) :=
  cover.shiftMean _ _

/-- Native packet bounds on `U`, `B`, `C` immediately yield native packet bounds
on the displaced weight `U.displaced B.weight C.weight x y`. -/
def MixedPhysicalWeight.Native.displaced {κ₁ κ₂ : Type*}
    {L : MixedPhysicalSite κ «ι» n M} {grade : ℕ}
    {U : MixedPhysicalWeight κ n M}
    {B : MixedPhysicalWeight κ₁ n M} {C : MixedPhysicalWeight κ₂ n M}
    (natU : U.Native L.chart L.obs grade L.δ)
    (natB : B.Native L.chart L.obs grade L.δ)
    (natC : C.Native L.chart L.obs grade L.δ)
    (x y : ℝ) :
    (U.displaced B.weight C.weight x y).Native L.chart L.obs grade L.δ :=
  natU.shiftMean _ _
    (fun b z ↦
      |x| * (natB.meanPrice b z + ∑ a, natB.wordPrice b z a) +
      |y| * (natC.meanPrice b z + ∑ a, natC.wordPrice b z a))
    (fun b z hz ↦ by
      have he := nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale
      have hzt := nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) (L.center b) L.scale hz
      have hδ : 0 ≤ L.δ := Real.rpow_nonneg L.positive.le _
      have hB : NativePacketBound (L.chart b) z grade L.δ B.weight.field
          (natB.meanPrice b z + ∑ a, natB.wordPrice b z a) :=
        nativePacketBound_quarticWeight_field B.weight he hzt hδ (natB.mean b z hz)
          (fun a ↦ (natB.both b z hz a).1)
      have hC : NativePacketBound (L.chart b) z grade L.δ C.weight.field
          (natC.meanPrice b z + ∑ a, natC.wordPrice b z a) :=
        nativePacketBound_quarticWeight_field C.weight he hzt hδ (natC.mean b z hz)
          (fun a ↦ (natC.both b z hz a).1)
      exact nativePacketBound_add_local he hzt hδ
        (contMDiff_const_rescale _ (quarticWeight_field_smooth B.weight) x)
        (contMDiff_const_rescale _ (quarticWeight_field_smooth C.weight) y)
        (nativePacketBound_const_smul_local he hzt x (quarticWeight_field_smooth B.weight) hB)
        (nativePacketBound_const_smul_local he hzt y (quarticWeight_field_smooth C.weight) hC))

end DisplacedPrimary

/-! ## Section 3: Pre-state quadratic amplitude caps & price discharge

Every threshold and cap in this section depends only on pre-state rates,
atlas windows, and an allowed mean-price factor `M₀` — never on `blocks`,
`state`, `center`, `scale`, `reference`, `demand`, `phase`, `wave`, or `V`.
-/

section PreChosenCaps

variable {κ «ι» J S F M : Type*} {n q : ℕ} [DecidableEq κ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype J] [DecidableEq J] [Fintype «ι»] [T2Space M]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)

omit [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»] [T2Space M] in
private theorem mixedPriceGeometry_eq {A : BufferedScalarAtlas «ι» n M}
    {P Q : MixedPriceGeometry A} (h : P.window = Q.window) : P = Q := by
  cases P; cases Q; cases h; rfl

private theorem mixedChainPrices_le_early_with_mean
    (atlas : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry atlas)
    (L : MixedPhysicalSite κ «ι» n M) (ha : L.atlas = atlas) (hw : L.window = windows.window)
    (R : MixedInverseRates) (rate c : MixedStageRates) (m depth deg : ℕ)
    (countRate actualCount M₀ : ℝ≥0)
    (hcut : c.cut ≤ rate.cut) (hseed : c.seed ≤ rate.seed) (hdet : c.determinant ≤ rate.determinant)
    (hmove : c.meanMovement ≤ M₀) (herr : c.meanError ≤ M₀)
    (hcnt : actualCount ≤ countRate) :
    let bill := mixedChainPrices (q := q) j dual basis L R c m depth deg actualCount
    let rateM : MixedStageRates := { rate with meanMovement := M₀, meanError := M₀ }
    let ceil := earlyMixedPrice (κ := κ) (q := q) j dual basis atlas windows R rateM m depth deg countRate
    0 ≤ bill.1 ∧ 0 ≤ bill.2 ∧ bill.1 ≤ ceil.1 ∧ bill.2 ≤ ceil.2 := by
  intro bill rateM ceil
  have hspec := mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis R m depth
  have hC : 0 ≤ (mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis R m depth).1 :=
    zero_le_one.trans hspec.1
  have hK : 0 ≤ (mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis R m depth).2 :=
    hspec.2.1
  have hT : 0 ≤ atlas.integerPacketTransitionCost windows.window windows.closed windows.inside m :=
    zero_le_one.trans (atlas.integerPacketTransitionCost_spec windows.window windows.closed windows.inside m).1
  have hEq : bill = earlyMixedPrice (κ := κ) (q := q) j dual basis atlas windows R c m depth deg actualCount :=
    mixedChainPrices_eq_early (q := q) j dual basis atlas windows L ha hw R c m depth deg actualCount
  have hnn := earlyMixedPrice_nonneg (κ := κ) (q := q) j dual basis atlas windows R c m depth deg
    actualCount.property
  have hMnn : 0 ≤ mixedMovementPrice
      (atlas.integerPacketTransitionCost windows.window windows.closed windows.inside m)
      c.determinant
      (mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis R m depth).2 m depth := by
    unfold mixedMovementPrice packetTransitionPrice; positivity
  have hEnn : 0 ≤ mixedLastPrice
      (atlas.integerPacketTransitionCost windows.window windows.closed windows.inside m)
      (mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis R m depth).1
      c.determinant
      (mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis R m depth).2 m depth := by
    unfold mixedLastPrice packetTransportPrice; positivity
  have hMle := mixedMovementPrice_mono_det (m := m) (L := depth) hT hK
    (show (c.determinant : ℝ) ≤ (rate.determinant : ℝ) from hdet)
  have hEle := mixedLastPrice_mono_det (m := m) (L := depth) hT hC hK c.determinant.property
    (show (c.determinant : ℝ) ≤ (rate.determinant : ℝ) from hdet)
  rw [hEq]
  refine ⟨hnn.1, hnn.2, ?_, ?_⟩
  · exact affine_chain_price_mono hMnn hMle c.cut.property (show (c.cut : ℝ) ≤ rate.cut from hcut)
      c.seed.property (show (c.seed : ℝ) ≤ rate.seed from hseed)
      actualCount.property (show (actualCount : ℝ) ≤ countRate from hcnt)
      (show (c.meanMovement : ℝ) ≤ M₀ from hmove)
  · exact affine_chain_price_mono hEnn hEle c.cut.property (show (c.cut : ℝ) ≤ rate.cut from hcut)
      c.seed.property (show (c.seed : ℝ) ≤ rate.seed from hseed)
      actualCount.property (show (actualCount : ℝ) ≤ countRate from hcnt)
      (show (c.meanError : ℝ) ≤ M₀ from herr)

/-- Pre-state quadratic amplitude cap elected solely from `(atlas, windows, R,
rate, m, depth, countRate, M₀)`.  Supports both unperturbed primaries and smooth
mean perturbations `V = U.displaced B C x y` up to mean-price ceiling `M₀`. -/
def preChosenQuadraticCap
    (atlas : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry atlas)
    (R : MixedInverseRates) (rate : MixedStageRates) (m depth : ℕ)
    (countRate M₀ : ℝ≥0) : ℝ :=
  let rateM : MixedStageRates := { rate with meanMovement := M₀, meanError := M₀ }
  let ceil := earlyMixedPrice (κ := κ) (q := q) j dual basis atlas windows R rateM m depth 2 countRate
  let Kbill := max ceil.1 ceil.2
  let Ksq := ceil.1 ^ 2 + ceil.2 ^ 2
  let unit := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis R m depth
  let invPrice := unit.1 * (rate.determinant : ℝ)
  min (fixedSourceThreshold Kbill (3 / 160) 1)
    (min (fixedSourceThreshold Ksq (1 / 40) 1)
         (fixedSourceThreshold invPrice rate.gap 1))

theorem preChosenQuadraticCap_spec
    (atlas : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry atlas)
    (R : MixedInverseRates) (rate : MixedStageRates) (m depth : ℕ)
    (countRate loss M₀ : ℝ≥0)
    (gapPos : 0 < rate.gap)
    (reserve : rate.cutLoss + 2 * (loss : ℝ) + rate.seedLoss ≤ 1 / 160) :
    let cap := preChosenQuadraticCap (κ := κ) (q := q) j dual basis atlas windows
      R rate m depth countRate M₀
    let rateM : MixedStageRates := { rate with meanMovement := M₀, meanError := M₀ }
    let ceil := earlyMixedPrice (κ := κ) (q := q) j dual basis atlas windows R rateM m depth 2 countRate
    let sqCap := ceil.1 ^ 2 + ceil.2 ^ 2
    0 < cap ∧ cap < 1 ∧
    (∀ (K E : Fin 4 → ℝ≥0),
      (∀ i : Fin 4, K i ≤ (![1, M₀ + 1, M₀ + 1, M₀ + 1] : Fin 4 → ℝ≥0) i) →
      (∀ i : Fin 4, E i ≤ (![1, M₀ + 1, M₀ + 1, M₀ + 1] : Fin 4 → ℝ≥0) i) →
      quarticBlockVelocityPrice K ≤ 4 * (1 + 3 * (M₀ + 1)) ∧
      quarticBlockComparisonPrice m K E ≤
        4 * (1 + 3 * (M₀ + 1)) + 2 ^ m * (10 * (1 + 3 * (M₀ + 1)) ^ 2)) ∧
    ∀ (L : MixedPhysicalSite κ «ι» n M),
      L.atlas = atlas → L.window = windows.window → L.amplitude ≤ cap →
      ∀ (c : MixedStageRates),
        c.cut ≤ rate.cut → c.seed ≤ rate.seed → c.determinant ≤ rate.determinant →
        c.cutLoss ≤ rate.cutLoss → c.seedLoss ≤ rate.seedLoss → rate.gap ≤ c.gap →
        c.meanMovement ≤ M₀ → c.meanError ≤ M₀ →
      ∀ (actualCount actualLoss : ℝ≥0),
        actualCount ≤ countRate → actualLoss ≤ loss →
        let bill := mixedChainPrices (q := q) j dual basis L R c m depth 2 actualCount
        mixedModeFitsFour (q := q) j dual basis L R c m depth 0 actualCount actualLoss ∧
        ((M₀ : ℝ) ≤ 3 →
          mixedReturnFitsFour (q := q) j dual basis L R c m depth 0 actualCount actualLoss) ∧
        (mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis R m depth).1 *
          ((c.determinant : ℝ) * L.amplitude ^ c.gap) ≤ 1 ∧
        ((c.meanMovement : ℝ) + 1 ≤ (M₀ : ℝ) + 1 ∧ (c.meanError : ℝ) + 1 ≤ (M₀ : ℝ) + 1) ∧
        (∀ coeff gain : ℝ, coeff ≤ sqCap → 1 / 40 ≤ gain → coeff * L.amplitude ^ gain ≤ 1) ∧
        bill.1 ^ 2 + bill.2 ^ 2 ≤ sqCap := by
  intro cap rateM ceil sqCap
  let Kbill := max ceil.1 ceil.2
  let unit := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis R m depth
  let invPrice := unit.1 * (rate.determinant : ℝ)
  have hceilNN := earlyMixedPrice_nonneg (κ := κ) (q := q) j dual basis atlas windows
    R rateM m depth 2 countRate.property
  have hKbill : 0 ≤ Kbill := hceilNN.1.trans (le_max_left _ _)
  have hKsq : 0 ≤ sqCap := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hunit1 : 0 ≤ unit.1 :=
    zero_le_one.trans (mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis R m depth).1
  have hinv : 0 ≤ invPrice := mul_nonneg hunit1 rate.determinant.property
  have hpos3 : (0 : ℝ) < 3 / 160 := by norm_num
  have hpos40 : (0 : ℝ) < 1 / 40 := by norm_num
  have t1 := fixedSourceThreshold_spec hKbill hpos3 zero_lt_one
  have t2 := fixedSourceThreshold_spec hKsq hpos40 zero_lt_one
  have t3 := fixedSourceThreshold_spec hinv gapPos zero_lt_one
  refine ⟨lt_min t1.1 (lt_min t2.1 t3.1), (min_le_left _ _).trans_lt t1.2.1,
    fun K E hK hE ↦ quartic_block_prices_of_mean_cap hK hE, ?_⟩
  intro L ha hw hamp c hcut hseed hdet hcutL hseedL hgap hmove herr actualCount actualLoss hcnt hloss bill
  have hb1 : L.amplitude ≤ fixedSourceThreshold Kbill (3 / 160) 1 := hamp.trans (min_le_left _ _)
  have hb2 : L.amplitude ≤ fixedSourceThreshold sqCap (1 / 40) 1 :=
    (hamp.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hb3 : L.amplitude ≤ fixedSourceThreshold invPrice rate.gap 1 :=
    (hamp.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hbill := mixedChainPrices_le_early_with_mean (q := q) j dual basis atlas windows L ha hw
    R rate c m depth 2 countRate actualCount M₀ hcut hseed hdet hmove herr hcnt
  have hres : c.cutLoss + (((0 : Fin 3).val + 2 : ℕ) : ℝ) * (actualLoss : ℝ) + c.seedLoss ≤ 1 / 160 := by
    have hdeg : (((0 : Fin 3).val + 2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [hdeg]
    exact reserve_mono (deg := 2) hcutL (show (actualLoss : ℝ) ≤ loss from hloss) hseedL
      (by simpa only [Nat.cast_ofNat] using reserve)
  have hmodes : mixedModeFitsFour (q := q) j dual basis L R c m depth 0 actualCount actualLoss :=
    ⟨hres,
      fixed_threshold_mul_le_one hKbill hpos3 L.positive hb1 (hbill.2.2.1.trans (le_max_left _ _)),
      fixed_threshold_mul_le_one hKbill hpos3 L.positive hb1 (hbill.2.2.2.trans (le_max_right _ _))⟩
  have hinvPaid : unit.1 * ((rate.determinant : ℝ) * L.amplitude ^ rate.gap) ≤ 1 := by
    rw [← mul_assoc]
    exact fixed_threshold_mul_le_one hinv gapPos L.positive hb3 le_rfl
  have hsmallGain : unit.1 * ((c.determinant : ℝ) * L.amplitude ^ c.gap) ≤ 1 :=
    contraction_mono_det_gap hunit1 c.determinant.property
      (show (c.determinant : ℝ) ≤ rate.determinant from hdet) hgap L.positive L.small hinvPaid
  have hsq : bill.1 ^ 2 + bill.2 ^ 2 ≤ sqCap :=
    add_le_add (pow_le_pow_left₀ hbill.1 hbill.2.2.1 2) (pow_le_pow_left₀ hbill.2.1 hbill.2.2.2 2)
  refine ⟨hmodes, ?_, hsmallGain, ?_, fixed_threshold_schedule hKsq L.positive hb2, hsq⟩
  · intro hM3
    exact mixedModeFitsFour.with_means (q := q) j dual basis hmodes
      ((show (c.meanMovement : ℝ) ≤ M₀ from hmove).trans hM3)
      ((show (c.meanError : ℝ) ≤ M₀ from herr).trans hM3)
  · exact ⟨add_le_add (show (c.meanMovement : ℝ) ≤ M₀ from hmove) le_rfl,
      add_le_add (show (c.meanError : ℝ) ≤ M₀ from herr) le_rfl⟩

/-- Existential pre-state quantifier-ordered cap theorem for the quadratic stage.
Given pre-state rates `(R, rate, m, depth, countRate, loss)` and an allowed
mean-price factor `M₀` (covering both unperturbed `U` and displaced primaries
`V = U.displaced B C x y`), produces a strictly positive pre-state cap `cap > 0`
discharging `mixedModeFitsFour`, `mixedReturnFitsFour` (when `M₀ ≤ 3`), the
unit-inverse contraction, the square-discount schedule, and the block velocity
and comparison price bounds. -/
theorem exists_prechosen_quadratic_cap
    (atlas : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry atlas)
    (R : MixedInverseRates) (rate : MixedStageRates) (m depth : ℕ)
    (countRate loss M₀ : ℝ≥0)
    (gapPos : 0 < rate.gap)
    (reserve : rate.cutLoss + 2 * (loss : ℝ) + rate.seedLoss ≤ 1 / 160) :
    ∃ cap : ℝ, 0 < cap ∧ cap < 1 ∧
      (∀ (K E : Fin 4 → ℝ≥0),
        (∀ i : Fin 4, K i ≤ (![1, M₀ + 1, M₀ + 1, M₀ + 1] : Fin 4 → ℝ≥0) i) →
        (∀ i : Fin 4, E i ≤ (![1, M₀ + 1, M₀ + 1, M₀ + 1] : Fin 4 → ℝ≥0) i) →
        quarticBlockVelocityPrice K ≤ 4 * (1 + 3 * (M₀ + 1)) ∧
        quarticBlockComparisonPrice m K E ≤
          4 * (1 + 3 * (M₀ + 1)) + 2 ^ m * (10 * (1 + 3 * (M₀ + 1)) ^ 2)) ∧
      ∀ (L : MixedPhysicalSite κ «ι» n M),
        L.atlas = atlas → L.window = windows.window → L.amplitude ≤ cap →
        ∀ (c : MixedStageRates),
          c.cut ≤ rate.cut → c.seed ≤ rate.seed → c.determinant ≤ rate.determinant →
          c.cutLoss ≤ rate.cutLoss → c.seedLoss ≤ rate.seedLoss → rate.gap ≤ c.gap →
          c.meanMovement ≤ M₀ → c.meanError ≤ M₀ →
        ∀ (actualCount actualLoss : ℝ≥0),
          actualCount ≤ countRate → actualLoss ≤ loss →
          mixedModeFitsFour (q := q) j dual basis L R c m depth 0 actualCount actualLoss ∧
          ((M₀ : ℝ) ≤ 3 →
            mixedReturnFitsFour (q := q) j dual basis L R c m depth 0 actualCount actualLoss) ∧
          (mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis R m depth).1 *
            ((c.determinant : ℝ) * L.amplitude ^ c.gap) ≤ 1 ∧
          ((c.meanMovement : ℝ) + 1 ≤ (M₀ : ℝ) + 1 ∧ (c.meanError : ℝ) + 1 ≤ (M₀ : ℝ) + 1) := by
  have spec := preChosenQuadraticCap_spec (κ := κ) (q := q) j dual basis atlas windows
    R rate m depth countRate loss M₀ gapPos reserve
  refine ⟨preChosenQuadraticCap (κ := κ) (q := q) j dual basis atlas windows
      R rate m depth countRate M₀,
    spec.1, spec.2.1, spec.2.2.1, ?_⟩
  intro L ha hw hamp c hcut hseed hdet hcutL hseedL hgap hmove herr actualCount actualLoss hcnt hloss
  have h := spec.2.2.2 L ha hw hamp c hcut hseed hdet hcutL hseedL hgap hmove herr actualCount actualLoss hcnt hloss
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

section PrepaidSplitCap

variable [DecidableEq «ι»] [CompactSpace M]

/-- Single pre-state amplitude cap discharging EVERY threshold premise of BOTH
`RegisteredGridSpectrum.exists_prepaid_quadratic_split_stage` (short depth
`depth - 520`) AND `RegisteredGridSpectrum.exists_prepaid_split_stage` /
`HistoryCompleteSplit.history_complete_split` (full depth `depth`). -/
def preChosenPrepaidQuadraticCap
    (atlas : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (fraction : {t : ℝ // 0 < t}) : ℝ :=
  let depth := nativeGridFeedbackDepth n r
  let short := depth - 520
  let grade₀ := quarticFeedbackBase m₀ depth 0
  let rates := fun t : Fin 3 ↦ (rawRates t).buffered
  let prices := cost.physicalAtlasPrices atlas windows.window windows.closed windows.inside r m₀
  let count := nativeGridCountRate «ι» n
  let pars := pricedGridParameters (κ := κ) (q := q) j dual basis atlas windows r m₀ rawRates cost
  let ratesAt := prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis
    r m₀ depth rates prices count pars
  let tariff : MixedStageRates := { ratesAt 0 with gap := 2 * physicalFeedbackGain r }
  let early₀ := earlyMixedPrice (κ := κ) (q := q) j dual basis atlas windows
    (rates 0) tariff grade₀ short 2 cost.primaryCount.coefficient
  let earlyAll := earlyMixedWeightPrices (κ := κ) (q := q) j dual basis atlas windows
    m₀ depth rates ratesAt cost.primaryCount.coefficient
  let fast := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis (rates 0) grade₀ short
  let offer := prepaidGridReturn (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis
    (rates 0) grade₀ short (prices.det 0)
  min
    (min (fixedSourceThreshold (max early₀.1 early₀.2) (3 / 160) 1)
         (physicalFeedbackEntryCap r (prices.det 0) (max fast.1 offer.1)))
    (min (fixedSourceThreshold (∑ a : Fin 3, ((earlyAll a).1 ^ 2 + (earlyAll a).2 ^ 2)) (1 / 40) 1)
         (pricedGridAmplitudeCap (κ := κ) (q := q) j dual basis atlas windows r m₀ rawRates cost fraction))

theorem preChosenPrepaidQuadraticCap_spec
    (atlas : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (fraction : {t : ℝ // 0 < t}) :
    let cap := preChosenPrepaidQuadraticCap (κ := κ) (q := q) j dual basis atlas windows
      r m₀ rawRates cost fraction
    0 < cap ∧ cap < 1 ∧
    ∀ (site : MixedPhysicalSite κ «ι» n M),
      site.atlas = atlas → site.window = windows.window → site.amplitude ≤ cap →
      let depth := nativeGridFeedbackDepth n r
      let short := depth - 520
      let grade₀ := quarticFeedbackBase m₀ depth 0
      let rates := fun t : Fin 3 ↦ (rawRates t).buffered
      let winSite : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let count := nativeGridCountRate «ι» n
      let pars := pricedGridParameters (κ := κ) (q := q) j dual basis site.atlas winSite r m₀ rawRates cost
      let ratesAt := prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis
        r m₀ depth rates prices count pars
      let tariff : MixedStageRates := { ratesAt 0 with gap := 2 * physicalFeedbackGain r }
      let early₀ := earlyMixedPrice (κ := κ) (q := q) j dual basis site.atlas winSite
        (rates 0) tariff grade₀ short 2 cost.primaryCount.coefficient
      let earlyAll := earlyMixedWeightPrices (κ := κ) (q := q) j dual basis site.atlas winSite
        m₀ depth rates ratesAt cost.primaryCount.coefficient
      let fast := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis (rates 0) grade₀ short
      let offer := prepaidGridReturn (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis
        (rates 0) grade₀ short (prices.det 0)
      let sqCap := ∑ a : Fin 3, ((earlyAll a).1 ^ 2 + (earlyAll a).2 ^ 2)
      early₀.1 * site.amplitude ^ (3 / 160 : ℝ) ≤ 1 ∧
      early₀.2 * site.amplitude ^ (3 / 160 : ℝ) ≤ 1 ∧
      site.amplitude ≤ physicalFeedbackEntryCap r (prices.det 0) (max fast.1 offer.1) ∧
      site.amplitude ≤ pricedGridAmplitudeCap (κ := κ) (q := q) j dual basis site.atlas winSite
        r m₀ rawRates cost fraction ∧
      (∀ coeff gain : ℝ, coeff ≤ sqCap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1) := by
  let depth := nativeGridFeedbackDepth n r
  let short := depth - 520
  let grade₀ := quarticFeedbackBase m₀ depth 0
  let rates := fun t : Fin 3 ↦ (rawRates t).buffered
  let prices := cost.physicalAtlasPrices atlas windows.window windows.closed windows.inside r m₀
  let count := nativeGridCountRate «ι» n
  let pars := pricedGridParameters (κ := κ) (q := q) j dual basis atlas windows r m₀ rawRates cost
  let ratesAt := prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis
    r m₀ depth rates prices count pars
  let tariff : MixedStageRates := { ratesAt 0 with gap := 2 * physicalFeedbackGain r }
  let early₀ := earlyMixedPrice (κ := κ) (q := q) j dual basis atlas windows
    (rates 0) tariff grade₀ short 2 cost.primaryCount.coefficient
  let earlyAll := earlyMixedWeightPrices (κ := κ) (q := q) j dual basis atlas windows
    m₀ depth rates ratesAt cost.primaryCount.coefficient
  let fast := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis (rates 0) grade₀ short
  let offer := prepaidGridReturn (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis
    (rates 0) grade₀ short (prices.det 0)
  let sqCap := ∑ a : Fin 3, ((earlyAll a).1 ^ 2 + (earlyAll a).2 ^ 2)
  have hE0nn : 0 ≤ max early₀.1 early₀.2 :=
    (earlyMixedPrice_nonneg (κ := κ) (q := q) j dual basis atlas windows
      (rates 0) tariff grade₀ short 2 cost.primaryCount.coefficient.property).1.trans (le_max_left _ _)
  have hsqNN : 0 ≤ sqCap := Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hfast1 : 1 ≤ fast.1 :=
    (mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis (rates 0) grade₀ short).1
  have t1 := fixedSourceThreshold_spec hE0nn (by norm_num : (0 : ℝ) < 3 / 160) zero_lt_one
  have t2 := physicalFeedbackEntryCap_spec (r := r) (prices.determinant 0).property
    (hfast1.trans (le_max_left fast.1 offer.1))
  have t3 := fixedSourceThreshold_spec hsqNN (by norm_num : (0 : ℝ) < 1 / 40) zero_lt_one
  have t4 := pricedGridAmplitudeCap_spec (κ := κ) (q := q) j dual basis atlas windows r m₀ rawRates cost fraction
  refine ⟨lt_min (lt_min t1.1 t2.1) (lt_min t3.1 t4.1),
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt t1.2.1, ?_⟩
  intro site ha hw hamp
  cases ha
  have hwin : (⟨site.window, site.closed, site.inside⟩ : MixedPriceGeometry site.atlas) = windows :=
    mixedPriceGeometry_eq hw
  cases hwin
  have h1 : site.amplitude ≤ fixedSourceThreshold (max early₀.1 early₀.2) (3 / 160) 1 :=
    (hamp.trans (min_le_left _ _)).trans (min_le_left _ _)
  have h2 : site.amplitude ≤ physicalFeedbackEntryCap r (prices.det 0) (max fast.1 offer.1) :=
    (hamp.trans (min_le_left _ _)).trans (min_le_right _ _)
  have h3 : site.amplitude ≤ fixedSourceThreshold sqCap (1 / 40) 1 :=
    (hamp.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h4 : site.amplitude ≤ pricedGridAmplitudeCap (κ := κ) (q := q) j dual basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost fraction :=
    (hamp.trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨fixed_threshold_mul_le_one hE0nn (by norm_num) site.positive h1 (le_max_left _ _),
    fixed_threshold_mul_le_one hE0nn (by norm_num) site.positive h1 (le_max_right _ _),
    h2, h4, fixed_threshold_schedule hsqNN site.positive h3⟩

theorem exists_prechosen_prepaid_quadratic_cap
    (atlas : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (fraction : {t : ℝ // 0 < t}) :
    ∃ cap : ℝ, 0 < cap ∧ cap < 1 ∧
      ∀ (site : MixedPhysicalSite κ «ι» n M),
        site.atlas = atlas → site.window = windows.window → site.amplitude ≤ cap →
        let depth := nativeGridFeedbackDepth n r
        let short := depth - 520
        let grade₀ := quarticFeedbackBase m₀ depth 0
        let rates := fun t : Fin 3 ↦ (rawRates t).buffered
        let winSite : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
        let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
        let count := nativeGridCountRate «ι» n
        let pars := pricedGridParameters (κ := κ) (q := q) j dual basis site.atlas winSite r m₀ rawRates cost
        let ratesAt := prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis
          r m₀ depth rates prices count pars
        let tariff : MixedStageRates := { ratesAt 0 with gap := 2 * physicalFeedbackGain r }
        let early₀ := earlyMixedPrice (κ := κ) (q := q) j dual basis site.atlas winSite
          (rates 0) tariff grade₀ short 2 cost.primaryCount.coefficient
        let earlyAll := earlyMixedWeightPrices (κ := κ) (q := q) j dual basis site.atlas winSite
          m₀ depth rates ratesAt cost.primaryCount.coefficient
        let fast := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis (rates 0) grade₀ short
        let offer := prepaidGridReturn (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis
          (rates 0) grade₀ short (prices.det 0)
        let sqCap := ∑ a : Fin 3, ((earlyAll a).1 ^ 2 + (earlyAll a).2 ^ 2)
        early₀.1 * site.amplitude ^ (3 / 160 : ℝ) ≤ 1 ∧
        early₀.2 * site.amplitude ^ (3 / 160 : ℝ) ≤ 1 ∧
        site.amplitude ≤ physicalFeedbackEntryCap r (prices.det 0) (max fast.1 offer.1) ∧
        site.amplitude ≤ pricedGridAmplitudeCap (κ := κ) (q := q) j dual basis site.atlas winSite
          r m₀ rawRates cost fraction ∧
        (∀ coeff gain : ℝ, coeff ≤ sqCap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1) :=
  ⟨preChosenPrepaidQuadraticCap (κ := κ) (q := q) j dual basis atlas windows r m₀ rawRates cost fraction,
    preChosenPrepaidQuadraticCap_spec (κ := κ) (q := q) j dual basis atlas windows r m₀ rawRates cost fraction⟩

/-- On any `reachedMixedPhysicalSite` built from pre-state parameters `pars`,
`site.atlas`, `site.window`, `site.exponent`, and all five threshold inequalities
of `preChosenPrepaidQuadraticCap_spec` hold automatically from `p.amplitude ≤ cap`. -/
theorem reached_quadratic_cap_discharges
    (atlas : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks atlas)
    (c : «ι» → E n) (s : {t : ℝ // 0 < t}) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (fraction : {t : ℝ // 0 < t})
    (windows : FeedbackMaterialWindows atlas κ)
    (p : PhysicalIterationState (n := n) (M := M))
    (hamp : p.amplitude ≤ preChosenPrepaidQuadraticCap (κ := κ) (q := q) j dual basis
      atlas windows.geometry r m₀ rawRates cost fraction) :
    let pars := pricedGridParameters (κ := κ) (q := q) j dual basis atlas windows.geometry r m₀ rawRates cost
    let site := reachedMixedPhysicalSite atlas B c s hs g Fstar smooth μ hμ hμ₁ r pars p windows
    let depth := nativeGridFeedbackDepth n r
    let short := depth - 520
    let grade₀ := quarticFeedbackBase m₀ depth 0
    let rates := fun t : Fin 3 ↦ (rawRates t).buffered
    let winSite : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let count := nativeGridCountRate «ι» n
    let ratesAt := prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis
      r m₀ depth rates prices count pars
    let tariff : MixedStageRates := { ratesAt 0 with gap := 2 * physicalFeedbackGain r }
    let early₀ := earlyMixedPrice (κ := κ) (q := q) j dual basis site.atlas winSite
      (rates 0) tariff grade₀ short 2 cost.primaryCount.coefficient
    let earlyAll := earlyMixedWeightPrices (κ := κ) (q := q) j dual basis site.atlas winSite
      m₀ depth rates ratesAt cost.primaryCount.coefficient
    let fast := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis (rates 0) grade₀ short
    let offer := prepaidGridReturn (κ := κ) («ι» := «ι») (q := q) (M := M) j dual basis
      (rates 0) grade₀ short (prices.det 0)
    let sqCap := ∑ a : Fin 3, ((earlyAll a).1 ^ 2 + (earlyAll a).2 ^ 2)
    site.atlas = atlas ∧ site.window = windows.geometry.window ∧
    site.exponent = blockExponent r + 2 * pars.β ∧
    early₀.1 * site.amplitude ^ (3 / 160 : ℝ) ≤ 1 ∧
    early₀.2 * site.amplitude ^ (3 / 160 : ℝ) ≤ 1 ∧
    site.amplitude ≤ physicalFeedbackEntryCap r (prices.det 0) (max fast.1 offer.1) ∧
    site.amplitude ≤ pricedGridAmplitudeCap (κ := κ) (q := q) j dual basis site.atlas winSite
      r m₀ rawRates cost fraction ∧
    (∀ coeff gain : ℝ, coeff ≤ sqCap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1) := by
  intro pars site
  have hspec := (preChosenPrepaidQuadraticCap_spec (κ := κ) (q := q) j dual basis
    atlas windows.geometry r m₀ rawRates cost fraction).2.2 site rfl rfl hamp
  exact ⟨rfl, rfl, rfl, hspec⟩

end PrepaidSplitCap

end PreChosenCaps

/-! ## Section 4: Quadratic stage solver bridges

1. `quadratic_solve_of_mixed_stage_input` & `quadratic_solve_five_of_mixed_stage_input`:
   Turn any `MixedStageInput ... V V V 0 cover` under `preChosenQuadraticCap`
   directly into `QuarticComponentSolve ... 1 (quarticSecondForcing L.demand V.weight)`
   with `Native` and `uses` retained.
2. `quadratic_solve_of_prepaid_split_data`:
   Handles BOTH the all-pure branch (no geometry required) AND the mixed branch
   via `exists_prepaid_quadratic_split_stage`, turning prepaid split data under
   `preChosenPrepaidQuadraticCap` directly into BOTH `RegisteredSplitStage ... V V V 0`
   AND `QuarticComponentSolve ... 1 (quarticSecondForcing site.demand V.weight) ... 5 5 {A.output.weight}`,
   with `Native`, `uses`, `hasLetterOrder 2`, `carriedByRooms`, and mixed-slot velocity jets.
3. `quadratic_solve_of_carrier_sources`:
   Wires `RegisteredGridSpectrum.exists_mixed_unit_blanks` into `quadratic_solve_of_prepaid_split_data`.
4. `quadratic_solve_of_history_complete_split`:
   Directly wires `RegisteredGridSpectrum.history_complete_split` at `i = 0` under
   `preChosenPrepaidQuadraticCap`.
-/

section QuadraticSolvers

set_option backward.isDefEq.respectTransparency false

section MixedStageBridge

variable {κ «ι» J S F Cut M : Type*} {n q : ℕ} [DecidableEq κ] [DecidableEq Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype J] [DecidableEq J] [Fintype «ι»] [T2Space M]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)

/-- Turn any quadratic `MixedStageInput ... V V V 0 cover` under the pre-chosen
quadratic cap directly into `QuarticComponentSolve ... 1 (quarticSecondForcing
L.demand V.weight)` at price `(M₀ + 1, M₀ + 1)`, retaining both `Native` and
`uses` for downstream stages. Works for arbitrary `V` (unperturbed or displaced). -/
theorem quadratic_solve_of_mixed_stage_input
    (atlas : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry atlas)
    (R : MixedInverseRates) (rate c : MixedStageRates) (m N depth : ℕ)
    (order : m ≤ N) (countRate loss M₀ : ℝ≥0)
    (gapPos : 0 < rate.gap)
    (reserve : rate.cutLoss + 2 * (loss : ℝ) + rate.seedLoss ≤ 1 / 160)
    (hcut : c.cut ≤ rate.cut) (hseed : c.seed ≤ rate.seed) (hdet : c.determinant ≤ rate.determinant)
    (hcutL : c.cutLoss ≤ rate.cutLoss) (hseedL : c.seedLoss ≤ rate.seedLoss) (hgap : rate.gap ≤ c.gap)
    (hmove : c.meanMovement ≤ M₀) (herr : c.meanError ≤ M₀)
    {L : MixedPhysicalSite κ «ι» n M} (ha : L.atlas = atlas) (hw : L.window = windows.window)
    (hamp : L.amplitude ≤ preChosenQuadraticCap (κ := κ) (q := q) j dual basis atlas windows
      R rate N depth countRate M₀)
    {V : MixedPhysicalWeight κ n M} {cover : MixedPrimaryCover L V}
    (hcnt : cover.countRate ≤ countRate) (hloss : cover.loss ≤ loss)
    (S₀ : MixedStageInput (Cut := Cut) (q := q) j dual basis L R c N depth V V V 0 cover) :
    let B := S₀.output j dual basis
    QuarticComponentSolve L.chart L.obs 1 (quarticSecondForcing L.demand V.weight)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ
      ((M₀ : ℝ) + 1) ((M₀ : ℝ) + 1) {B.weight} ∧
    Nonempty (B.Native L.chart L.obs (N + 2) L.δ) ∧
    Nonempty (B.Native L.chart L.obs (m + 2) L.δ) ∧
    L.uses B (L.forcing V V V 0) := by
  intro B
  have hcap := (preChosenQuadraticCap_spec (κ := κ) (q := q) j dual basis atlas windows
    R rate N depth countRate loss M₀ gapPos reserve).2.2.2
    L ha hw hamp c hcut hseed hdet hcutL hseedL hgap hmove herr cover.countRate cover.loss hcnt hloss
  have raw : QuarticComponentSolve L.chart L.obs 1 (quarticSecondForcing L.demand V.weight)
      L.reference N (Real.sqrt L.amplitude) L.σ L.amplitude L.δ
      ((c.meanMovement : ℝ) + 1) ((c.meanError : ℝ) + 1) {B.weight} :=
    componentSolve_of_paid_modes j dual basis S₀ hcap.1 (fun h ↦ by omega) (fun h ↦ by omega)
  have solved : QuarticComponentSolve L.chart L.obs 1 (quarticSecondForcing L.demand V.weight)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ
      ((M₀ : ℝ) + 1) ((M₀ : ℝ) + 1) {B.weight} :=
    quarticComponentSolve_retain_field raw order L.positive.le
      (Real.rpow_nonneg L.positive.le _) hcap.2.2.2.1.1 hcap.2.2.2.1.2 rfl
  have natHigh : B.Native L.chart L.obs (N + 2) L.δ := S₀.native j dual basis
  exact ⟨solved, ⟨natHigh⟩, ⟨natHigh.lower (Nat.add_le_add_right order 2)⟩,
    S₀.uses_source j dual basis⟩

/-- Specialization of `quadratic_solve_of_mixed_stage_input` to `M₀ ≤ 4`,
producing the exact price-5 quadratic component solve
`QuarticComponentSolve ... 1 (quarticSecondForcing L.demand V.weight) ... 5 5 {B.weight}`. -/
theorem quadratic_solve_five_of_mixed_stage_input
    (atlas : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry atlas)
    (R : MixedInverseRates) (rate c : MixedStageRates) (m N depth : ℕ)
    (order : m ≤ N) (countRate loss M₀ : ℝ≥0) (hM₀ : (M₀ : ℝ) ≤ 4)
    (gapPos : 0 < rate.gap)
    (reserve : rate.cutLoss + 2 * (loss : ℝ) + rate.seedLoss ≤ 1 / 160)
    (hcut : c.cut ≤ rate.cut) (hseed : c.seed ≤ rate.seed) (hdet : c.determinant ≤ rate.determinant)
    (hcutL : c.cutLoss ≤ rate.cutLoss) (hseedL : c.seedLoss ≤ rate.seedLoss) (hgap : rate.gap ≤ c.gap)
    (hmove : c.meanMovement ≤ M₀) (herr : c.meanError ≤ M₀)
    {L : MixedPhysicalSite κ «ι» n M} (ha : L.atlas = atlas) (hw : L.window = windows.window)
    (hamp : L.amplitude ≤ preChosenQuadraticCap (κ := κ) (q := q) j dual basis atlas windows
      R rate N depth countRate M₀)
    {V : MixedPhysicalWeight κ n M} {cover : MixedPrimaryCover L V}
    (hcnt : cover.countRate ≤ countRate) (hloss : cover.loss ≤ loss)
    (S₀ : MixedStageInput (Cut := Cut) (q := q) j dual basis L R c N depth V V V 0 cover) :
    let B := S₀.output j dual basis
    QuarticComponentSolve L.chart L.obs 1 (quarticSecondForcing L.demand V.weight)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 {B.weight} ∧
    Nonempty (B.Native L.chart L.obs (N + 2) L.δ) ∧
    Nonempty (B.Native L.chart L.obs (m + 2) L.δ) ∧
    L.uses B (L.forcing V V V 0) := by
  intro B
  obtain ⟨hsolve, hnatN, hnatM, huses⟩ :=
    quadratic_solve_of_mixed_stage_input (Cut := Cut) (q := q) j dual basis atlas windows
      R rate c m N depth order countRate loss M₀ gapPos reserve
      hcut hseed hdet hcutL hseedL hgap hmove herr ha hw hamp hcnt hloss S₀
  have hfive : (M₀ : ℝ) + 1 ≤ 5 := by linarith
  exact ⟨quarticComponentSolve_retain_field hsolve le_rfl L.positive.le
      (Real.rpow_nonneg L.positive.le _) hfive hfive rfl,
    hnatN, hnatM, huses⟩

end MixedStageBridge

section PrepaidSplitBridge

variable {κ «ι» J S F Cut M : Type*} {n q : ℕ} [DecidableEq κ] [DecidableEq Cut] [Fintype Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype J] [DecidableEq J] [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
  (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)
local notation "X" => E n

omit [DecidableEq Cut] in
/-- General-`κ, J, F` all-pure branch for `RegisteredSplitStage`: when every
selected label has support size `≤ 1`, no mixed word geometry is needed. -/
private theorem pure_split_stage_general
    {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (mean : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates cost U V Z i)
    (move : (cost.meanMovement i : ℝ) ≤ 3) (last : (cost.meanError i : ℝ) ≤ 3)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (single : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ
        (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i) a (p a))
    (one : quarticModeBill (site.withMaterialPhases phase wave) i.succ
      (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i) harm
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (pure : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) :
    let live := site.withMaterialPhases phase wave
    let grade₀ := quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i
    let cell := mixedGridCell G.labels
    ∃ A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z i Cut,
      A.spectrum = G ∧ A.mean = mean ∧ A.output.hasLetterOrder (i.val + 2) ∧
      (∀ windows' : Cut → Set M, (∀ t, tsupport (G.partition t) ⊆ windows' t) →
        (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
          tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ windows' (cell a)) →
        A.output.carriedByRooms windows' G.palette) ∧
      ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
          tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
            closure (RegisteredGridSpectrum.localSourceSet site phase wave G a)) →
        live.uses A.output (live.forcing U V Z i)) ∧
      ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 → ∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (p a).imagField (harm.packetValue b z a)) →
        Nonempty (A.output.Native site.chart site.obs (grade₀ + 2) site.δ)) ∧
      (∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
        ∃ t : Fin G.count, mixedGridCell A.spectrum.labels a = cell t ∧
          mixedGridLabel A.spectrum.labels a = mixedGridLabel G.labels t ∧
          A.modes a = p t ∧ A.data.wavelength a = harm.wavelength t) ∧
      ∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 := by
  intro live grade₀ cell
  let data : QuarticComponentData n «ι» G.count := {
    harm with meanValue := mean.value
              meanError := mean.error }
  have read (a) : G.reads data a := (single a (pure a)).1
  have ready (a) : data.ModeReady site.chart site.obs site.reference site.σ site.δ
      grade₀ a (p a) := (single a (pure a)).2
  let keep := fun a : Fin G.count ↦ 2 ≤ (mixedGridLabel G.labels a).support.card
  have empty : Finset.univ.filter keep = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact Nat.not_le.mpr (Nat.lt_succ_of_le (pure a)) (Finset.mem_filter.mp ha).2
  have mixed : quarticModeBill live i.succ grade₀ data keep := by
    intro b z hz
    constructor
    · rw [empty, Finset.sum_empty, mul_zero]
      exact mul_nonneg (Real.rpow_nonneg site.positive.le _)
        (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _)
    · intro d hd
      rw [empty, Finset.sum_empty, mul_zero]
      exact Real.rpow_nonneg site.positive.le _
  let A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z i Cut :=
    ⟨G, mean, data, p, read, rfl, rfl, move, last, fun a _ ↦ ready a, fun a _ ↦ ready a, one, mixed⟩
  let P := finiteNormalMean Finset.univ mean.summands
  refine ⟨A, rfl, rfl, G.hasLetterOrder data.wavelength P p, ?_, ?_, ?_, ?_, pure⟩
  · intro windows' sub hp
    exact G.output_carried data.wavelength P p windows' G.palette (fun _ _ hit ↦ hit)
      (fun a ↦ hp a (pure a))
  · intro hp
    exact RegisteredGridSpectrum.uses_of_local_source site phase wave G data.wavelength P p
      (fun a ↦ hp a (pure a))
  · intro hp
    have physical := RegisteredGridSpectrum.physical_mean (q := q) site phase wave G j β basis
      r m₀ rawRates cost mean data read rfl rfl
    exact ⟨MixedPhysicalWeight.nativeOfComponents data P p (mixedGridLabel G.labels)
      (fun b z hz ↦ (physical b z hz).1)
      (fun b z hz a ↦ ⟨(ready a b z hz).1, hp a (pure a) b z hz⟩)⟩
  · intro a _
    exact ⟨a, rfl, rfl, rfl, rfl⟩

/-- Parameter-stripped prepaid quadratic split-stage bridge.
Under the single pre-state cap `preChosenPrepaidQuadraticCap`, handles BOTH
the all-pure branch and the mixed branch (via `exists_prepaid_quadratic_split_stage`)
for an arbitrary primary `V : MixedPhysicalWeight κ n M` (including smooth mean
perturbations `V = U.displaced B C x y`), producing BOTH `RegisteredSplitStage ... V V V 0 Cut`
AND `QuarticComponentSolve ... 1 (quarticSecondForcing site.demand V.weight) ... 5 5 {A.output.weight}`
while retaining `Native`, `uses`, `hasLetterOrder 2`, room-carrying, and mixed-slot velocity jets. -/
theorem quadratic_solve_of_prepaid_split_data
    (atlas : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (fraction : {t : ℝ // 0 < t})
    (move : (cost.meanMovement 0 : ℝ) ≤ 3) (last : (cost.meanError 0 : ℝ) ≤ 3)
    {V : MixedPhysicalWeight κ n M}
    (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (ha : site.atlas = atlas) (hw : site.window = windows.window)
    (hamp : site.amplitude ≤ preChosenPrepaidQuadraticCap (κ := κ) (q := q) j β basis
      atlas windows r m₀ rawRates cost fraction)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) V V V 0 Cut)
    (mean : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates cost V V V 0)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (single : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ
        (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0) a (p a))
    (one : quarticModeBill (site.withMaterialPhases phase wave) (0 : Fin 3).succ
      (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0) harm
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) V)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) *
      ((pricedGridParameters (κ := κ) (q := q) j β basis site.atlas
          ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β +
       (pricedGridParameters (κ := κ) (q := q) j β basis site.atlas
          ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).η))
    (width : site.exponent = blockExponent r + 2 *
      (pricedGridParameters (κ := κ) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β)
    (o : «ι» → X) (b : {t : ℝ // 0 < t}) (index : Cut → Fin n → ℤ)
    (body : ∀ t, G.body t = physicalGridSourceBody site.atlas site.center site.scale o b (G.origin t) (index t))
    (maskOn : ∀ t, (G.partition t : M → ℝ) = physicalGridMask site.atlas site.center site.scale o b (G.origin t) (index t))
    (size : (b : ℝ) ≤ 1)
    (fits : ∀ y : ℝ, (y = blockExponent r ∨ y = blockExponent r + 2 *
      (pricedGridParameters (κ := κ) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β) →
      Real.sqrt (site.amplitude ^ y) ≤ b)
    (primary :
      let depth := nativeGridFeedbackDepth n r
      let order := quarticFeedbackSourceOrder m₀ depth 0
      let rates := fun t : Fin 3 ↦ (rawRates t).buffered
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let pars := pricedGridParameters (κ := κ) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost
      let book := prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m₀ depth
        rates prices (nativeGridCountRate «ι» n)
      ∀ y : ℝ, (y = blockExponent r ∨ y = blockExponent r + 2 * pars.β) →
        ∀ a z, z ∈ site.obs a →
          let w : {t : ℝ // 0 < t} :=
            ⟨Real.sqrt (site.amplitude ^ y), Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
          (site.withMaterialPhases phase wave).observedVelocityWindow V a order w (book.2 0)
            (pars.β + pars.η) 0 z)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) :
    let live := site.withMaterialPhases phase wave
    let depth := nativeGridFeedbackDepth n r
    let short := depth - 520
    let grade₀ := quarticFeedbackBase m₀ depth 0
    let order := quarticFeedbackSourceOrder m₀ depth 0
    let rows := grade₀ + 3 + short
    let rates := fun t : Fin 3 ↦ (rawRates t).buffered
    let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let pars := pricedGridParameters (κ := κ) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost
    let tau := pars.β + pars.η
    let book := prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m₀ depth
      rates prices (nativeGridCountRate «ι» n)
    let offer := prepaidGridReturn (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis
      (rates 0) grade₀ short (prices.det 0)
    let cell := mixedGridCell G.labels
    let keep := fun a : Fin G.count ↦ 2 ≤ (mixedGridLabel G.labels a).support.card
    let maskAt := fun (a : Fin G.count) (y : X) ↦
      G.partition (cell a) ((live.chart (G.origin (cell a))).symm y)
    ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (κ →₀ ℤ) → MixedIntegerWord κ «ι» S F n q,
        let baseWord := mixedGridWord live G.labels G.origin geometry
        ∀ a, keep a →
          (rates 0).words j β basis ({(baseWord a).blank with seed := 1} : MixedIntegerWord κ «ι» S F n q)
            (site.chart (baseWord a).source) site.G site.slope site.amplitude rows ∧
          (baseWord a).domain ∩ tsupport (maskAt a) ⊆ (baseWord a).outerBody ∧
          (baseWord a).samples = G.body (cell a) ∧
          G.body (cell a) ⊆ (baseWord a).domain ∧
          (site.chart (baseWord a).source).symm '' (baseWord a).outerBody ⊆ site.window (baseWord a).source ∧
          ((baseWord a).exponent = blockExponent r ∨ (baseWord a).exponent = blockExponent r + 2 * pars.β) ∧
          site.amplitude ^ pars.detLoss ≤ (prices.det 0 : ℝ) * (baseWord a).determinant) →
    ∃ A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost V V V 0 Cut,
      A.spectrum = G ∧ A.mean = mean ∧
      QuarticComponentSolve site.chart site.obs 1 (quarticSecondForcing site.demand V.weight)
        site.reference m₀ (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 5 5
        {A.output.weight} ∧
      A.output.hasLetterOrder 2 ∧
      (∀ windows' : Cut → Set M, (∀ t, tsupport (G.partition t) ⊆ windows' t) →
        (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
          tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ windows' (cell a)) →
        A.output.carriedByRooms windows' G.palette) ∧
      ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
          tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
            closure (RegisteredGridSpectrum.localSourceSet site phase wave G a)) →
        live.uses A.output (live.forcing V V V 0)) ∧
      ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 → ∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (p a).imagField (harm.packetValue b z a)) →
        Nonempty (A.output.Native site.chart site.obs (grade₀ + 2) site.δ)) ∧
      (∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
        ∃ t : Fin G.count, mixedGridCell A.spectrum.labels a = cell t ∧
          mixedGridLabel A.spectrum.labels a = mixedGridLabel G.labels t ∧
          A.modes a = p t ∧ A.data.wavelength a = harm.wavelength t) ∧
      ((∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1) ∨
        ∃ geometry : Cut → (κ →₀ ℤ) → MixedIntegerWord κ «ι» S F n q,
          ∀ a : Fin A.spectrum.count, 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card →
            let base := mixedGridWord live A.spectrum.labels A.spectrum.origin geometry a
            let mask := fun y : X ↦ A.spectrum.partition (mixedGridCell A.spectrum.labels a)
              ((site.chart base.source).symm y)
            let D₀ := base.prepaidMaterialCell j live V V V 0 mask order
              (prices.mask 0) (book.2 0) (book.2 1) (book.2 2) tau
            let T := WeightCarrierTable.integer A.output.weight A.output.label
              (live.phase D₀.source) (live.wavelength D₀.source)
            tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆
              (site.chart D₀.source).symm '' D₀.body ∧
            ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed * offer.2.value site.amplitude site.δ 0 1 ∧
              ∀ N ≤ grade₀ + 2, ∀ v : {t : ℝ // 0 < t},
                let fee := (max 1 ((v : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent))) ^ N * f
                let e := site.chart D₀.source
                ForcingJet N v D₀.domain D₀.samples
                  (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).1) fee ∧
                ForcingJet N v D₀.domain D₀.samples
                  (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) fee) := by
  intro live depth short grade₀ order rows rates prices pars tau book offer cell keep maskAt evidence
  rcases evidence with pure | ⟨geometry, mixed⟩
  · obtain ⟨A, eqA, eqM, hord, hrooms, huses, hnat, hsing, hallPure⟩ :=
      pure_split_stage_general (q := q) j β basis site phase wave G r m₀ rawRates cost
        mean move last harm p single one pure
    exact ⟨A, eqA, eqM, A.solve, hord, hrooms, huses, hnat, hsing, Or.inl hallPure⟩
  · have hcap := (preChosenPrepaidQuadraticCap_spec (κ := κ) (q := q) j β basis atlas windows
      r m₀ rawRates cost fraction).2.2 site ha hw hamp
    obtain ⟨A, eqA, eqM, hord, hrooms, huses, hnat, hsing, hrows⟩ :=
      RegisteredGridSpectrum.exists_prepaid_quadratic_split_stage (q := q) j β basis
        site phase wave G geometry r m₀ rawRates cost mean move last harm p single one
        cover many loss hcap.1 hcap.2.1 width hcap.2.2.1 o b index body maskOn size fits
        primary overlap
        (fun a ha' ↦ (mixed a ha').1)
        (fun a ha' ↦ (mixed a ha').2.1)
        (fun a ha' ↦ (mixed a ha').2.2.1)
        (fun a ha' ↦ (mixed a ha').2.2.2.1)
        (fun a ha' ↦ (mixed a ha').2.2.2.2.1)
        (fun a ha' ↦ (mixed a ha').2.2.2.2.2.1)
        (fun a ha' ↦ (mixed a ha').2.2.2.2.2.2)
    exact ⟨A, eqA, eqM, A.solve, hord, hrooms, huses, hnat, hsing, Or.inr ⟨geometry, hrows⟩⟩

/-- Direct carrier-source quadratic stage solver: composes
`RegisteredGridSpectrum.exists_mixed_unit_blanks` with
`quadratic_solve_of_prepaid_split_data` so callers with `MaterialGridCarrierSource`
obtain both `RegisteredSplitStage ... V V V 0` and
`QuarticComponentSolve ... 1 (quarticSecondForcing site.demand V.weight) ... 5 5 {A.output.weight}`
in a single call. -/
theorem quadratic_solve_of_carrier_sources
    (atlas : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (cost : NativeGridSeedCosts) (fraction : {t : ℝ // 0 < t})
    (move : (cost.meanMovement 0 : ℝ) ≤ 3) (last : (cost.meanError 0 : ℝ) ≤ 3)
    {V : MixedPhysicalWeight κ n M}
    (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (ha : site.atlas = atlas) (hw : site.window = windows.window)
    (hamp : site.amplitude ≤ preChosenPrepaidQuadraticCap (κ := κ) (q := q) j β basis
      atlas windows r m₀ (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost fraction)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) V V V 0 Cut)
    (mean : MaterialGridMeanData (q := q) j β basis site phase wave r m₀
      (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost V V V 0)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (single : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ
        (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0) a (p a))
    (one : quarticModeBill (site.withMaterialPhases phase wave) (0 : Fin 3).succ
      (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0) harm
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) V)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) *
      ((pricedGridParameters (κ := κ) (q := q) j β basis site.atlas
          ⟨site.window, site.closed, site.inside⟩ r m₀
          (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost).β +
       (pricedGridParameters (κ := κ) (q := q) j β basis site.atlas
          ⟨site.window, site.closed, site.inside⟩ r m₀
          (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost).η))
    (width : site.exponent = blockExponent r + 2 *
      (pricedGridParameters (κ := κ) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀
        (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost).β)
    (o : «ι» → X) (b : {t : ℝ // 0 < t}) (index : Cut → Fin n → ℤ)
    (body : ∀ t, G.body t = physicalGridSourceBody site.atlas site.center site.scale o b (G.origin t) (index t))
    (maskOn : ∀ t, (G.partition t : M → ℝ) = physicalGridMask site.atlas site.center site.scale o b (G.origin t) (index t))
    (carry : ∀ u, tsupport (site.atlas.part u) ⊆ site.window u)
    (collar : 2 * materialGridRadius n b ≤ site.atlas.radius)
    (gridSize :
      let pars := pricedGridParameters (κ := κ) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀
        (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost
      ∀ Δ : ℝ, site.amplitude ^ pars.detLoss ≤ (commonMaterialDeterminantPrice cost.determinant : ℝ) * Δ →
        materialGridRadius n b ≤ (commonMaterialSpectralFraction
          (fun k ↦ (kernel k).spectralFraction j β basis (inverse k)) : ℝ) * Δ)
    (size : (b : ℝ) ≤ 1)
    (fits : ∀ y : ℝ, (y = blockExponent r ∨ y = blockExponent r + 2 *
      (pricedGridParameters (κ := κ) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀
        (fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)) cost).β) →
      Real.sqrt (site.amplitude ^ y) ≤ b)
    (primary :
      let depth := nativeGridFeedbackDepth n r
      let order := quarticFeedbackSourceOrder m₀ depth 0
      let rawRates := fun t : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse t)
      let rates := fun t : Fin 3 ↦ (rawRates t).buffered
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let pars := pricedGridParameters (κ := κ) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost
      let book := prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m₀ depth
        rates prices (nativeGridCountRate «ι» n)
      ∀ y : ℝ, (y = blockExponent r ∨ y = blockExponent r + 2 * pars.β) →
        ∀ a z, z ∈ site.obs a →
          let w : {t : ℝ // 0 < t} :=
            ⟨Real.sqrt (site.amplitude ^ y), Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
          (site.withMaterialPhases phase wave).observedVelocityWindow V a order w (book.2 0)
            (pars.β + pars.η) 0 z)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    {high : ℕ} (lower : quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 3 +
      (nativeGridFeedbackDepth n r - 520) ≤ high) :
    let live := site.withMaterialPhases phase wave
    let rawRates := fun t : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse t)
    let pars := pricedGridParameters (κ := κ) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost
    let key := mixedGridLabel G.labels
    let cut := mixedGridCell G.labels
    let owner := fun a ↦ G.origin (cut a)
    let center := fun a ↦ nativeGridCenter (o (owner a)) b (index (cut a))
    (∀ a, 2 ≤ (key a).support.card →
      Metric.closedBall (center a) (materialGridRadius n b) ⊆ site.obs (owner a) →
      ∃ x Δ : ℝ, (x = blockExponent r ∨ x = blockExponent r + 2 * pars.β) ∧ Δ ≤ 1 ∧
        site.amplitude ^ pars.detLoss ≤ (cost.det 0 : ℝ) * Δ ∧
        Nonempty (MaterialGridCarrierSource (q := q) live j β basis (inverse 0) (kernel 0) high
          (owner a) (key a) (center a) (materialGridRadius n b) x Δ)) →
    ∃ A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost V V V 0 Cut,
      A.spectrum = G ∧ A.mean = mean ∧
      QuarticComponentSolve site.chart site.obs 1 (quarticSecondForcing site.demand V.weight)
        site.reference m₀ (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 5 5
        {A.output.weight} ∧
      A.output.hasLetterOrder 2 ∧
      ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
          tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
            closure (RegisteredGridSpectrum.localSourceSet site phase wave G a)) →
        live.uses A.output (live.forcing V V V 0)) ∧
      ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 → ∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z
          (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 2) site.δ
          (p a).imagField (harm.packetValue b z a)) →
        Nonempty (A.output.Native site.chart site.obs
          (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 2) site.δ)) := by
  intro live rawRates pars key cut owner center source
  have blanks := G.exists_mixed_unit_blanks j β basis inverse kernel cost pars o b index
    body maskOn carry collar gridSize lower source
  have evidence :
      (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (κ →₀ ℤ) → MixedIntegerWord κ «ι» S F n q,
        let baseWord := mixedGridWord live G.labels G.origin geometry
        let maskAt := fun (a : Fin G.count) (y : X) ↦
          G.partition (cut a) ((live.chart (G.origin (cut a))).symm y)
        ∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
          (rawRates 0).buffered.words j β basis
            ({(baseWord a).blank with seed := 1} : MixedIntegerWord κ «ι» S F n q)
            (site.chart (baseWord a).source) site.G site.slope site.amplitude
            (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 3 +
              (nativeGridFeedbackDepth n r - 520)) ∧
          (baseWord a).domain ∩ tsupport (maskAt a) ⊆ (baseWord a).outerBody ∧
          (baseWord a).samples = G.body (cut a) ∧
          G.body (cut a) ⊆ (baseWord a).domain ∧
          (site.chart (baseWord a).source).symm '' (baseWord a).outerBody ⊆ site.window (baseWord a).source ∧
          ((baseWord a).exponent = blockExponent r ∨ (baseWord a).exponent = blockExponent r + 2 * pars.β) ∧
          site.amplitude ^ pars.detLoss ≤
            ((cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).det 0 : ℝ) *
              (baseWord a).determinant := by
    rcases blanks with pure | ⟨geometry, hgeom⟩
    · exact Or.inl pure
    · refine Or.inr ⟨geometry, fun a ha' ↦ ?_⟩
      obtain ⟨hraw, hsupp, hins, hwin, hkind, hfloor, hsamp⟩ := hgeom a ha'
      exact ⟨hraw, hsupp, hsamp, hins, hwin, hkind, hfloor⟩
  obtain ⟨A, eqA, eqM, hsolve, hord, _, huses, hnat, _, _⟩ :=
    quadratic_solve_of_prepaid_split_data (q := q) j β basis atlas windows r m₀ rawRates cost
      fraction move last site phase wave ha hw hamp G mean harm p single one
      cover many loss width o b index body maskOn size fits primary overlap evidence
  exact ⟨A, eqA, eqM, hsolve, hord, huses, hnat⟩

end PrepaidSplitBridge

section HistoryCompleteBridge

variable {«ι» Cut M : Type*} {S : Type} {n q : ℕ} [DecidableEq Cut] [Fintype Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}

/-- Direct quadratic (`i = 0`) consumption of `HistoryCompleteSplit.history_complete_split`
under the pre-state cap `preChosenPrepaidQuadraticCap`. Automatically discharges
`ancestry`, the square-discount schedule `(cap, u, hu, paid, fits)`, `small`, and
the vacuous cubic/quartic velocity hypotheses, returning both
`RegisteredSplitStage ... V V V 0 Cut` and
`QuarticComponentSolve ... 1 (quarticSecondForcing site.demand V.weight) ... 5 5 {A.output.weight}`. -/
theorem quadratic_solve_of_history_complete_split
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (fraction : Pos)
    (move : (cost.meanMovement 0 : ℝ) ≤ 3) (last : (cost.meanError 0 : ℝ) ≤ 3)
    {V : MixedPhysicalWeight (ℕ ⊕ ℕ) n M}
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (ha : site.atlas = atlas) (hw : site.window = windows.window)
    (hamp : site.amplitude ≤ preChosenPrepaidQuadraticCap (κ := ℕ ⊕ ℕ) (q := q) j β basis
      atlas windows r m₀ rawRates cost fraction)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) V V V 0 Cut)
    (mean : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates cost V V V 0)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (single : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ
        (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0) a (p a))
    (one : quarticModeBill (site.withMaterialPhases phase wave) (0 : Fin 3).succ
      (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0) harm
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) V)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) *
      ((pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis site.atlas
          ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β +
       (pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis site.atlas
          ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).η))
    (width : site.exponent = blockExponent r + 2 *
      (pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (o : «ι» → X) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (body : ∀ t, G.body t = physicalGridSourceBody site.atlas site.center site.scale o mesh
      (G.origin t) (index t))
    (mask : ∀ t, (G.partition t : M → ℝ) = physicalGridMask site.atlas site.center site.scale o mesh
      (G.origin t) (index t))
    (size : (mesh : ℝ) ≤ 1)
    (fitsFine : Real.sqrt (site.amplitude ^ (blockExponent r + 2 *
      (pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β)) ≤ mesh) :
    let live := site.withMaterialPhases phase wave
    let depth := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depth 0
    let order := quarticFeedbackSourceOrder m₀ depth 0
    let rates := fun t : Fin 3 ↦ (rawRates t).buffered
    let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let pars := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost
    let tau := pars.β + pars.η
    let book := prepaidGridBook (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := q) (M := M) j β basis m₀ depth
      rates prices (nativeGridCountRate «ι» n)
    let offer := prepaidGridReturn (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := q) (M := M) j β basis
      (rates 0) grade₀ depth (prices.det 0)
    let fine := blockExponent r + 2 * pars.β
    let cell := mixedGridCell G.labels
    let keep := fun a : Fin G.count ↦ 2 ≤ (mixedGridLabel G.labels a).support.card
    let maskAt := fun (a : Fin G.count) (y : X) ↦
      G.partition (cell a) ((live.chart (G.origin (cell a))).symm y)
    ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → ((ℕ ⊕ ℕ) →₀ ℤ) → MixedIntegerWord (ℕ ⊕ ℕ) «ι» S X n q,
        ∀ a, keep a →
          let W := mixedGridWord live G.labels G.origin geometry a
          (rates 0).words j β basis ({W.blank with seed := 1} : MixedIntegerWord (ℕ ⊕ ℕ) «ι» S X n q)
            (site.chart W.source) site.G site.slope site.amplitude order ∧
          W.domain ∩ tsupport (maskAt a) ⊆ W.outerBody ∧ G.body (cell a) ⊆ W.domain ∧
          (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
          W.exponent = fine ∧ site.amplitude ^ pars.detLoss ≤ (cost.buffered.det 0 : ℝ) * W.determinant ∧
          W.samples = G.body (cell a)) →
    (let v : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
     ∀ a z, z ∈ site.obs a → live.observedVelocityWindow V a order v (book.2 0) tau 0 z) →
    ∃ A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost V V V 0 Cut,
      A.spectrum = G ∧ A.mean = mean ∧
      QuarticComponentSolve site.chart site.obs 1 (quarticSecondForcing site.demand V.weight)
        site.reference m₀ (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 5 5
        {A.output.weight} ∧
      A.output.hasLetterOrder 2 ∧
      (∀ windows' : Cut → Set M, (∀ t, tsupport (G.partition t) ⊆ windows' t) →
        (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
          tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ windows' (cell a)) →
        A.output.carriedByRooms windows' G.palette) ∧
      ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
          tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
            closure (RegisteredGridSpectrum.localSourceSet site phase wave G a)) →
        live.uses A.output (live.forcing V V V 0)) ∧
      ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 → ∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (p a).imagField (harm.packetValue b z a)) →
        Nonempty (A.output.Native site.chart site.obs (grade₀ + 2) site.δ)) ∧
      (∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
        ∃ t : Fin G.count, mixedGridCell A.spectrum.labels a = cell t ∧
          mixedGridLabel A.spectrum.labels a = mixedGridLabel G.labels t ∧
          A.modes a = p t ∧ A.data.wavelength a = harm.wavelength t) ∧
      ((∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1) ∨
        ∃ geometry : Cut → ((ℕ ⊕ ℕ) →₀ ℤ) → MixedIntegerWord (ℕ ⊕ ℕ) «ι» S X n q,
          ∀ a : Fin A.spectrum.count, 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card →
            let base := mixedGridWord live A.spectrum.labels A.spectrum.origin geometry a
            let mask' := fun y : X ↦ A.spectrum.partition (mixedGridCell A.spectrum.labels a)
              ((site.chart base.source).symm y)
            ((rates 0).words j β basis ({base.blank with seed := 1} : MixedIntegerWord (ℕ ⊕ ℕ) «ι» S X n q)
                (site.chart base.source) site.G site.slope site.amplitude order ∧
              base.domain ∩ tsupport mask' ⊆ base.outerBody ∧
              (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
              base.exponent = fine) ∧
            let D₀ := base.prepaidMaterialCell j live V V V 0 mask' order
              (prices.mask 0) (book.2 0) (book.2 1) (book.2 2) tau
            let T := WeightCarrierTable.integer A.output.weight A.output.label
              (live.phase D₀.source) (live.wavelength D₀.source)
            tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆
              (site.chart D₀.source).symm '' D₀.body ∧
            ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed * offer.2.value site.amplitude site.δ 0 1 ∧
              ∀ N ≤ grade₀ + 2, ∀ v : Pos,
                let fee := (max 1 ((v : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent))) ^ N * f
                let e := site.chart D₀.source
                ForcingJet N v D₀.domain D₀.samples
                  (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).1) fee ∧
                ForcingJet N v D₀.domain D₀.samples
                  (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) fee) := by
  intro live depth grade₀ order rates prices pars tau book offer fine cell keep maskAt evidence primaryVel
  have hcap := (preChosenPrepaidQuadraticCap_spec (κ := ℕ ⊕ ℕ) (q := q) j β basis atlas windows
    r m₀ rawRates cost fraction).2.2 site ha hw hamp
  obtain ⟨A, eqA, eqM, hord, hrooms, huses, hnat, hsing, hbranch⟩ :=
    RegisteredGridSpectrum.history_complete_split (q := q) j β basis site phase wave G r m₀
      rawRates cost mean move last harm p single one cover (Or.inl ⟨by simp, by simp⟩)
      many loss (u := 1) le_rfl hcap.2.2.2.2 le_rfl width fraction hcap.2.2.2.1 overlap
      o mesh index body mask size fitsFine evidence primaryVel (by simp) (by simp)
  exact ⟨A, eqA, eqM, A.solve, hord, hrooms, huses, hnat, hsing, hbranch⟩

end HistoryCompleteBridge

end QuadraticSolvers

end CriticalEmbedding.Convergence
end
