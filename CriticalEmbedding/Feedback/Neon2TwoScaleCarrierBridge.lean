import CriticalEmbedding.Feedback.Neon2PrimaryMarginAndSplitGlue
import CriticalEmbedding.Feedback.TaylorPaidGridCarrier
import CriticalEmbedding.Feedback.HistoryVisibleCarrier

/-!
# Unconditional Two-Register (`ℕ ⊕ ℕ`) `MaterialGridCarrierSource` Bridge Across All Four Stages

This module lifts the single-register visible carrier machinery (`HistoryVisibleCarrier`,
`HistorySelectedSource`, `HistoryPhaseRegister`) to the full two-register setting
`Reg = ℕ ⊕ ℕ` (`Sum.inl` for the primary `X = total familyL sL`, `Sum.inr` for the fresh
fine primary `P₀ = relabelToRight (total familyR sR)` and its rescaling `P = √A_tight • P₀`),
while also **breaking the quantifier circularity** between `(rawRates, kernels, fee)` and
`par : PhysicalFeedbackParameters n stage` (such as `twoTierSampling = pricedGridParameters ... rawRates cost`).

## Main Results
1. **Section 1 — Two-Register Padding & Installed Affine Phases**:
   - `twoScalePad`, `twoScaleRegister`, `twoScale_register_support`, `twoScale_register_frequency`,
   - `twoScale_affine_pad` (2-register counterpart of `history_affine_pad`),
   - `twoScale_phase_register` (positivity of waves + affine phase formula + exact `doubleVisitPhase`
     germs on BOTH `Sum.inl` and `Sum.inr` simultaneously!).
2. **Section 2 — Carrier Order-Lowering, Cover Scaling/Enlargement & Two-Register Common Witness**:
   - `materialGridCarrierSource_lower_order` (lowers `N₂` to any `N₁ ≤ N₂`),
   - `mixedInverseRates_paidBy_refl`, `scaleMixedWeight_cover` (identical `fourierCellPrimaryPalette`),
     `enlargePrimaryCover`,
   - `twoScale_common_primary_point_stage01`, `twoScale_common_primary_point_crossR`,
     `twoScale_common_primary_point_stage2`, and `twoScale_restrict_word` (any selected word `l`
     at Stages `0, 1, R, 2` has ONE physical point `z ∈ K` simultaneously meeting every active
     `Sum.inl` body in `coverU` and every active `Sum.inr` body in `coverP`).
3. **Section 3 — Non-Circular Pre-State Observer & Two-Register Visibility / Fine Pencil**:
   - `twoScale_observed_letters_prestate` (returns `B ≥ 1, T ≥ 1` BEFORE `par`, breaking the
     `rawRates ↔ par` circularity!),
   - `twoScale_retained_visibility`, `twoScale_fine_pencil`.
4. **Section 4 — Universal Paid Carrier Producer & Simultaneous All-Four-Stages Theorem**:
   - `twoScale_visible_carrier_paid_of_word` (upgradable `PaidBy` producer for ANY word `l`
     with common witness, with `(request, quote, stable, fee, one)` chosen BEFORE `par`!),
   - `twoScale_visible_carrier_all_four_stages_paid` & `twoScale_visible_carrier_all_four_stages`:
     ONE pre-state `(rawRates : Fin 3 → MixedInverseRates, kernels : Fin 3 → MaterialGridKernelCosts, fee : ℝ)`
     with `1 ≤ fee` and `∀ i, MaterialGridKernelCosts.rates basis (rawRates i) = rawRates i`
     chosen BEFORE `par`, yielding ONE `limit : Pos` and SIMULTANEOUS `MaterialGridCarrierSource`
     for ALL 4 stages (`0`, `1`, Cross-stage `R`, and Stage `2` `U₄`) on the SAME `site` and SAME `par`!
5. **Section 5 — Two-Scale `roomPaletteBound` Bridge**:
   - `twoScale_roomPaletteBound_of_visible_rooms` and `twoScale_roomPaletteBound_of_enlarged_cover`
     discharging `roomPaletteBound` for union palettes `palU ∪ palP` directly from `coverU, coverP`.
-/

noncomputable section
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

open Set Function Filter Metric Module Manifold IsManifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal RealInnerProductSpace

namespace CriticalEmbedding.Feedback.Neon2TwoScaleCarrier

open CriticalEmbedding.Phase1
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2PrimarySplitGlue
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Two-Register Padding, Embedding & Installed Affine Phases -/

section TwoRegisterPadding

/-- Two-register padding on `ℕ ⊕ ℕ`: places `fL` on `Sum.inl 0..N₁-1`, `fR` on `Sum.inr 0..N₂-1`,
and fallback `d` on all unused addresses. -/
def twoScalePad {N₁ N₂ : ℕ} {α : Type*} (fL : Fin N₁ → α) (fR : Fin N₂ → α) (d : α) :
    Reg → α
  | .inl i => if hi : i < N₁ then fL ⟨i, hi⟩ else d
  | .inr j => if hj : j < N₂ then fR ⟨j, hj⟩ else d

@[simp] theorem twoScalePad_inl_read {N₁ N₂ : ℕ} {α : Type*}
    (fL : Fin N₁ → α) (fR : Fin N₂ → α) (d : α) (i : Fin N₁) :
    twoScalePad fL fR d (Sum.inl i.val) = fL i := by
  simp [twoScalePad, i.isLt]

@[simp] theorem twoScalePad_inr_read {N₁ N₂ : ℕ} {α : Type*}
    (fL : Fin N₁ → α) (fR : Fin N₂ → α) (d : α) (j : Fin N₂) :
    twoScalePad fL fR d (Sum.inr j.val) = fR j := by
  simp [twoScalePad, j.isLt]

theorem twoScalePad_inl_unused {N₁ N₂ : ℕ} {α : Type*}
    (fL : Fin N₁ → α) (fR : Fin N₂ → α) (d : α) {i : ℕ} (hi : ¬ i < N₁) :
    twoScalePad fL fR d (Sum.inl i) = d := by
  simp [twoScalePad, hi]

theorem twoScalePad_inr_unused {N₁ N₂ : ℕ} {α : Type*}
    (fL : Fin N₁ → α) (fR : Fin N₂ → α) (d : α) {j : ℕ} (hj : ¬ j < N₂) :
    twoScalePad fL fR d (Sum.inr j) = d := by
  simp [twoScalePad, hj]

/-- Injective register embedding `Fin N₁ ⊕ Fin N₂ ↪ ℕ ⊕ ℕ` mapping left primary slots to `Sum.inl`
and right fine primary slots to `Sum.inr`. -/
def twoScaleRegister (N₁ N₂ : ℕ) : (Fin N₁ ⊕ Fin N₂) ↪ Reg where
  toFun
    | .inl i => .inl i.val
    | .inr j => .inr j.val
  inj' := by
    rintro (i₁ | j₁) (i₂ | j₂) h <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · exact congrArg Sum.inr (Fin.ext h)

@[simp] theorem twoScalePad_register {N₁ N₂ : ℕ} {α : Type*}
    (fL : Fin N₁ → α) (fR : Fin N₂ → α) (d : α) (a : Fin N₁ ⊕ Fin N₂) :
    twoScalePad fL fR d (twoScaleRegister N₁ N₂ a) = Sum.elim fL fR a := by
  cases a with
  | inl i => exact twoScalePad_inl_read fL fR d i
  | inr j => exact twoScalePad_inr_read fL fR d j

/-- Exact alignment with W1's `mergeLeftRightPhases` / `mergeLeftRightWaves`: on `Sum.inl k`
`twoScalePad` agrees definitionally with `historyPad fL d (.inl k)`, and on `Sum.inr k` it
agrees definitionally with `historyPad fR d (.inl k)`. -/
theorem twoScalePad_eq_mergeLeftRight {N₁ N₂ : ℕ} {α : Type*}
    (fL : Fin N₁ → α) (fR : Fin N₂ → α) (d : α) (a : Reg) :
    twoScalePad fL fR d a = match a with
      | .inl k => historyPad fL d (.inl k)
      | .inr k => historyPad fR d (.inl k) := by
  cases a <;> rfl

/-- Common-refinement identity for `bandWidth` (left schedule embedded into `levelsL * levelsR`). -/
theorem bandWidth_mul_right {n stage levelsL levelsR : ℕ}
    (par : PhysicalFeedbackParameters n stage) (posL : 0 < levelsL) (posR : 0 < levelsR)
    (h : ℝ) (i : ℕ) :
    bandWidth par (levelsL * levelsR) h (i * levelsR) = bandWidth par levelsL h i := by
  have hL : (levelsL : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr posL.ne'
  have hR : (levelsR : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr posR.ne'
  unfold bandWidth stepExponent
  congr 2
  push_cast
  field_simp [hL, hR]

/-- Common-refinement identity for `bandWidth` (right schedule embedded into `levelsL * levelsR`). -/
theorem bandWidth_mul_left {n stage levelsL levelsR : ℕ}
    (par : PhysicalFeedbackParameters n stage) (posL : 0 < levelsL) (posR : 0 < levelsR)
    (h : ℝ) (j : ℕ) :
    bandWidth par (levelsL * levelsR) h (j * levelsL) = bandWidth par levelsR h j := by
  have hL : (levelsL : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr posL.ne'
  have hR : (levelsR : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr posR.ne'
  unfold bandWidth stepExponent
  congr 2
  push_cast
  field_simp [hL, hR]

theorem twoScale_register_support {N₁ N₂ : ℕ}
    (m : (Fin N₁ ⊕ Fin N₂) →₀ ℤ) (l : Reg →₀ ℤ)
    (same : m.embDomain (twoScaleRegister N₁ N₂) = l) :
    (∀ a, a ∈ l.support ↔ ∃ i ∈ m.support, twoScaleRegister N₁ N₂ i = a) ∧
    (∀ i, l (twoScaleRegister N₁ N₂ i) = m i) ∧
    (∑ a ∈ l.support, |(l a : ℝ)|) = (∑ i ∈ m.support, |(m i : ℝ)|) ∧
    l.support.card = m.support.card := by
  let addr := twoScaleRegister N₁ N₂
  have supp : l.support = m.support.map addr := by rw [← same]; rfl
  have atIdx (i : Fin N₁ ⊕ Fin N₂) : l (addr i) = m i := by rw [← same]; simp [addr]
  refine ⟨fun a => ?_, atIdx, ?_, ?_⟩
  · rw [supp]
    exact Finset.mem_map
  · rw [supp, Finset.sum_map]
    simp only [atIdx]
  · rw [supp, Finset.card_map]

theorem twoScale_register_frequency {n N₁ N₂ : ℕ}
    (m : (Fin N₁ ⊕ Fin N₂) →₀ ℤ) (word : Reg →₀ ℤ)
    (signed : m.embDomain (twoScaleRegister N₁ N₂) = word)
    (period : Fin N₁ ⊕ Fin N₂ → ℝ) (registered : Reg → ℝ)
    (same : ∀ i, registered (twoScaleRegister N₁ N₂ i) = period i)
    (reference : ℝ) (frozen : Fin N₁ ⊕ Fin N₂ → StrongDual ℝ (E n)) (freq : Reg → StrongDual ℝ (E n))
    (equal : ∀ i ∈ m.support, freq (twoScaleRegister N₁ N₂ i) = frozen i) :
    materialSignedReading word reference registered freq =
      ∑ i ∈ m.support, ((m i : ℝ) * (reference / period i)) • frozen i := by
  let addr := twoScaleRegister N₁ N₂
  have supp : word.support = m.support.map addr := by rw [← signed]; rfl
  have atIdx (i : Fin N₁ ⊕ Fin N₂) : word (addr i) = m i := by rw [← signed]; simp [addr]
  unfold materialSignedReading
  rw [supp, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i hi
  rw [atIdx i, same i, equal i hi]

variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Cov" => StrongDual ℝ X

/-- Exact two-register counterpart of `history_affine_pad`: padding left and right collared
affine phases by `0` equals the collared affine phase of the padded owners, covectors, and offsets. -/
theorem twoScale_affine_pad {N₁ N₂ : ℕ}
    (base : MixedPhysicalSite Reg L n M)
    {atlas : BufferedScalarAtlas L n M} {window : L → Set M}
    (collar : MaterialPhaseCollar atlas window)
    (ownerL : Fin N₁ → L) (ξL : Fin N₁ → Cov) (offsetL : Fin N₁ → ℝ)
    (ownerR : Fin N₂ → L) (ξR : Fin N₂ → Cov) (offsetR : Fin N₂ → ℝ) (o : L) :
    let phase := twoScalePad
      (fun j => (collar.affine base.center base.scale (ownerL j) (ξL j) (offsetL j)).phase)
      (fun k => (collar.affine base.center base.scale (ownerR k) (ξR k) (offsetR k)).phase) 0
    phase = fun a => (collar.affine base.center base.scale
      (twoScalePad ownerL ownerR o a)
      (twoScalePad ξL ξR 0 a)
      (twoScalePad offsetL offsetR 0 a)).phase := by
  intro phase
  have zero (a : L) : (collar.affine base.center base.scale a 0 0).phase = 0 := by
    funext x
    change (0 : ℝ) + 0 = 0
    exact add_zero _
  funext a
  cases a with
  | inl i =>
    by_cases hi : i < N₁
    · have read (j : Fin N₁) : phase (Sum.inl j.val) =
          (collar.affine base.center base.scale
            (twoScalePad ownerL ownerR o (Sum.inl j.val))
            (twoScalePad ξL ξR 0 (Sum.inl j.val))
            (twoScalePad offsetL offsetR 0 (Sum.inl j.val))).phase := by
        unfold phase
        rw [twoScalePad_inl_read, twoScalePad_inl_read, twoScalePad_inl_read, twoScalePad_inl_read]
      exact read ⟨i, hi⟩
    · unfold phase
      rw [twoScalePad_inl_unused _ _ _ hi, twoScalePad_inl_unused ownerL ownerR o hi,
        twoScalePad_inl_unused ξL ξR 0 hi, twoScalePad_inl_unused offsetL offsetR 0 hi, zero]
  | inr j =>
    by_cases hj : j < N₂
    · have read (k : Fin N₂) : phase (Sum.inr k.val) =
          (collar.affine base.center base.scale
            (twoScalePad ownerL ownerR o (Sum.inr k.val))
            (twoScalePad ξL ξR 0 (Sum.inr k.val))
            (twoScalePad offsetL offsetR 0 (Sum.inr k.val))).phase := by
        unfold phase
        rw [twoScalePad_inr_read, twoScalePad_inr_read, twoScalePad_inr_read, twoScalePad_inr_read]
      exact read ⟨j, hj⟩
    · unfold phase
      rw [twoScalePad_inr_unused _ _ _ hj, twoScalePad_inr_unused ownerL ownerR o hj,
        twoScalePad_inr_unused ξL ξR 0 hj, twoScalePad_inr_unused offsetL offsetR 0 hj, zero]

/-- Exact two-register counterpart of `history_phase_register`: simultaneously installs collared
affine phases and wavelengths on BOTH `Sum.inl` (`sampledPrimaryLabel`) and `Sum.inr`
(`sampledPrimaryRightLabel`) with exact `doubleVisitPhase` germs on both registers. -/
theorem twoScale_phase_register {N₁ N₂ : ℕ}
    (base : MixedPhysicalSite Reg L n M)
    (collar : MaterialPhaseCollar base.atlas base.window)
    (ownerL : Fin N₁ → L) (pointL : Fin N₁ → X) (ξL : Fin N₁ → Cov) (dL : Fin N₁ → Pos)
    (ownerR : Fin N₂ → L) (pointR : Fin N₂ → X) (ξR : Fin N₂ → Cov) (dR : Fin N₂ → Pos) :
    let offsetL := fun j => -(ξL j (pointL j))
    let offsetR := fun k => -(ξR k (pointR k))
    let phase := twoScalePad
      (fun j => (collar.affine base.center base.scale (ownerL j) (ξL j) (offsetL j)).phase)
      (fun k => (collar.affine base.center base.scale (ownerR k) (ξR k) (offsetR k)).phase) 0
    let wave := twoScalePad (fun j => (dL j : ℝ) ^ 2) (fun k => (dR k : ℝ) ^ 2) 1
    let site := base.withMaterialPhases phase wave
    (∀ a, 0 < wave a) ∧
    (∀ o : L, phase = fun a => (collar.affine base.center base.scale
      (twoScalePad ownerL ownerR o a)
      (twoScalePad ξL ξR 0 a)
      (twoScalePad offsetL offsetR 0 a)).phase) ∧
    (∀ (i : L) (j : Fin N₁),
      site.wavelength i (Sum.inl j.val) = (dL j : ℝ) ^ 2 ∧
      ∀ z ∈ (site.chart i).target, (site.chart i).symm z ∈ site.window (ownerL j) →
        let back := ((site.chart (ownerL j)) : M → X) ∘ ((site.chart i).symm : X → M)
        materialIntegerPhase (sampledPrimaryLabel j) (site.phase i) (site.wavelength i) =ᶠ[𝓝 z]
          (doubleVisitPhase (registeredPrimaryWidth (dL j)) (pointL j) (ξL j)) ∘ back) ∧
    (∀ (i : L) (k : Fin N₂),
      site.wavelength i (Sum.inr k.val) = (dR k : ℝ) ^ 2 ∧
      ∀ z ∈ (site.chart i).target, (site.chart i).symm z ∈ site.window (ownerR k) →
        let back := ((site.chart (ownerR k)) : M → X) ∘ ((site.chart i).symm : X → M)
        materialIntegerPhase (sampledPrimaryRightLabel k) (site.phase i) (site.wavelength i) =ᶠ[𝓝 z]
          (doubleVisitPhase (registeredPrimaryWidth (dR k)) (pointR k) (ξR k)) ∘ back) := by
  intro offsetL offsetR phase wave site
  refine ⟨?_, fun o => twoScale_affine_pad base collar ownerL ξL offsetL ownerR ξR offsetR o, ?_, ?_⟩
  · rintro (a | b)
    · by_cases ha : a < N₁
      · rw [show wave (Sum.inl a) = (dL ⟨a, ha⟩ : ℝ) ^ 2 from
          twoScalePad_inl_read (fun j => (dL j : ℝ) ^ 2) (fun k => (dR k : ℝ) ^ 2) 1 ⟨a, ha⟩]
        exact sq_pos_of_pos (dL ⟨a, ha⟩).property
      · unfold wave
        rw [twoScalePad_inl_unused _ _ _ ha]
        exact one_pos
    · by_cases hb : b < N₂
      · rw [show wave (Sum.inr b) = (dR ⟨b, hb⟩ : ℝ) ^ 2 from
          twoScalePad_inr_read (fun j => (dL j : ℝ) ^ 2) (fun k => (dR k : ℝ) ^ 2) 1 ⟨b, hb⟩]
        exact sq_pos_of_pos (dR ⟨b, hb⟩).property
      · unfold wave
        rw [twoScalePad_inr_unused _ _ _ hb]
        exact one_pos
  · intro i j
    have tune : site.wavelength i (Sum.inl j.val) = (dL j : ℝ) ^ 2 :=
      twoScalePad_inl_read (fun a => (dL a : ℝ) ^ 2) (fun b => (dR b : ℝ) ^ 2) 1 j
    refine ⟨tune, ?_⟩
    intro z hz live back
    have germ := collar.affine_germ base.center base.scale (ownerL j) i (ξL j)
      (offsetL j) z hz (interior_subset (collar.protects (ownerL j) live))
    have same : site.phase i (Sum.inl j.val) =ᶠ[𝓝 z] fun x => ξL j (back x - pointL j) := by
      change (phase (Sum.inl j.val)) ∘ ((base.chart i).symm : X → M) =ᶠ[𝓝 z] _
      unfold phase
      rw [twoScalePad_inl_read]
      filter_upwards [germ] with x hx
      refine hx.trans ?_
      change ξL j (back x) + -(ξL j (pointL j)) = ξL j (back x - pointL j)
      rw [map_sub, sub_eq_add_neg]
    filter_upwards [same] with x hx
    rw [Function.comp_apply, double_visit_phase_eq]
    simp [sampledPrimaryLabel, materialIntegerPhase, Finsupp.prod, hx, tune, GaussianPrimary.phase,
      mul_comm Complex.I]
  · intro i k
    have tune : site.wavelength i (Sum.inr k.val) = (dR k : ℝ) ^ 2 :=
      twoScalePad_inr_read (fun a => (dL a : ℝ) ^ 2) (fun b => (dR b : ℝ) ^ 2) 1 k
    refine ⟨tune, ?_⟩
    intro z hz live back
    have germ := collar.affine_germ base.center base.scale (ownerR k) i (ξR k)
      (offsetR k) z hz (interior_subset (collar.protects (ownerR k) live))
    have same : site.phase i (Sum.inr k.val) =ᶠ[𝓝 z] fun x => ξR k (back x - pointR k) := by
      change (phase (Sum.inr k.val)) ∘ ((base.chart i).symm : X → M) =ᶠ[𝓝 z] _
      unfold phase
      rw [twoScalePad_inr_read]
      filter_upwards [germ] with x hx
      refine hx.trans ?_
      change ξR k (back x) + -(ξR k (pointR k)) = ξR k (back x - pointR k)
      rw [map_sub, sub_eq_add_neg]
    filter_upwards [same] with x hx
    rw [Function.comp_apply, double_visit_phase_eq]
    simp [sampledPrimaryRightLabel, materialIntegerPhase, Finsupp.prod, hx, tune,
      GaussianPrimary.phase, mul_comm Complex.I]

end TwoRegisterPadding

/-! ## Section 2: Carrier Lowering, Cover Operations & Two-Register Common Primary Point -/

section CarrierAndCommonWitness

variable {n q : ℕ} {M L κ J F : Type*} {S : Type}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype L] [DecidableEq L] [DecidableEq κ] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "X" => CriticalEmbedding.E n

/-- Lower the derivative jet order `N₂` of a `MaterialGridCarrierSource` to any `N₁ ≤ N₂`. -/
def materialGridCarrierSource_lower_order
    {site : MixedPhysicalSite κ L n M}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {dual : Basis J ℝ (StrongDual ℝ X)} {basis : Basis J ℝ F}
    {rates : MixedInverseRates} {kernel : MaterialGridKernelCosts}
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    {i : L} {label : κ →₀ ℤ} {center : X} {r exponent Δ : ℝ}
    (src : MaterialGridCarrierSource (q := q) site tensor dual basis rates kernel N₂ i label center r exponent Δ) :
    MaterialGridCarrierSource (q := q) site tensor dual basis rates kernel N₁ i label center r exponent Δ where
  domain := src.domain
  openDomain := src.openDomain
  readingDomain := src.readingDomain
  frame := src.frame
  strength := src.strength
  referenceBasis := src.referenceBasis
  nominal := src.nominal
  angleBound := src.angleBound
  centerCost := src.centerCost
  spectrum := src.spectrum
  fastest := src.fastest
  phaseSmooth := src.phaseSmooth
  phaseFirst := src.phaseFirst
  hessian := src.hessian
  phaseJets := fun k hk hle => src.phaseJets k hk (hle.trans hN)
  rowSlope := src.rowSlope
  material := {
    smooth := src.material.smooth
    immersion := src.material.immersion
    gram := src.material.gram
    position := fun d hd => src.material.position d (hd.trans hN)
    rowSmooth := src.material.rowSmooth
    onto := src.material.onto
    reading := src.material.reading
    normal := src.material.normal
    components := src.material.components
    rows := fun d h1 hd => src.material.rows d h1 (hd.trans hN)
    frameSmooth := src.material.frameSmooth
    strengthSmooth := src.material.strengthSmooth
    inverse := src.material.inverse
    frameJets := fun d hd => src.material.frameJets d (hd.trans hN) }

/-- Reflexivity of `MixedInverseRates.PaidBy`. -/
theorem mixedInverseRates_paidBy_refl (R : MixedInverseRates) : R.PaidBy R :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

private theorem tsupport_const_smul_subset {α β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [Module ℝ β] (c : ℝ) (f : α → β) :
    tsupport (c • f) ⊆ tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  apply subset_closure
  intro hf
  exact hx (by simp only [Pi.smul_apply, hf, smul_zero])

/-- Scaling a `MixedPhysicalWeight` preserves its `MixedPrimaryCover` with identical `source`,
`body`, `primary`, `countRate`, and `loss` (hence identical `fourierCellPrimaryPalette`). -/
def scaleMixedWeight_cover {site : MixedPhysicalSite κ L n M}
    {W : MixedPhysicalWeight κ n M} (cover : MixedPrimaryCover site W) (c : ℝ) :
    MixedPrimaryCover site (scaleMixedWeight W c) where
  source := cover.source
  body := cover.body
  primary := cover.primary
  closed := cover.closed
  realBody := fun a => (tsupport_const_smul_subset c (W.weight.realField a)).trans (cover.realBody a)
  imagBody := fun a => (tsupport_const_smul_subset c (W.weight.imagField a)).trans (cover.imagBody a)
  label := cover.label
  countRate := cover.countRate
  loss := cover.loss
  count := cover.count

@[simp] theorem fourierCellPrimaryPalette_scaleMixedWeight
    {site : MixedPhysicalSite κ L n M} {W : MixedPhysicalWeight κ n M}
    (cover : MixedPrimaryCover site W) (c : ℝ) (b : L) (O : Set X) :
    fourierCellPrimaryPalette site (scaleMixedWeight W c) (scaleMixedWeight_cover cover c) b O =
      fourierCellPrimaryPalette site W cover b O := rfl

/-- Monotone enlargement of `(countRate, loss)` on a `MixedPrimaryCover`, keeping all supports
and labels completely unchanged. -/
def enlargePrimaryCover {site : MixedPhysicalSite κ L n M}
    {U : MixedPhysicalWeight κ n M} (cover : MixedPrimaryCover site U)
    (countRate' loss' : ℝ≥0) (hC : cover.countRate ≤ countRate') (hL : cover.loss ≤ loss') :
    MixedPrimaryCover site U where
  source := cover.source
  body := cover.body
  primary := cover.primary
  closed := cover.closed
  realBody := cover.realBody
  imagBody := cover.imagBody
  label := cover.label
  countRate := countRate'
  loss := loss'
  count := fun b z hz => by
    have hpow : site.amplitude ^ (-(cover.loss : ℝ)) ≤ site.amplitude ^ (-(loss' : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_le_neg (by exact_mod_cast hL))
    exact (cover.count b z hz).trans (mul_le_mul (by exact_mod_cast hC) hpow
      (Real.rpow_nonneg site.positive.le _) countRate'.property)

theorem integerPrimaryWords_one_le_two {P : Finset κ} {x : κ →₀ ℤ}
    (hx : x ∈ integerPrimaryWords P 1) : x ∈ integerPrimaryWords P 2 := by
  simpa only [add_zero] using integerPrimaryWords_add hx (integerPrimaryWords_zero_mem P 1)

theorem appendMixedWeight_tsupport_ancestry {site : MixedPhysicalSite κ L n M}
    {A B : MixedPhysicalWeight κ n M} {pal : Finset κ} {deg : ℕ} {b : L} {y : X}
    (hA : ∀ a, (site.chart b).symm y ∈ tsupport (A.weight.realField a) ∪ tsupport (A.weight.imagField a) →
      A.label a ∈ integerPrimaryWords pal deg)
    (hB : ∀ a, (site.chart b).symm y ∈ tsupport (B.weight.realField a) ∪ tsupport (B.weight.imagField a) →
      B.label a ∈ integerPrimaryWords pal deg) :
    ∀ a, (site.chart b).symm y ∈
      tsupport ((appendMixedWeight A B).weight.realField a) ∪
      tsupport ((appendMixedWeight A B).weight.imagField a) →
      (appendMixedWeight A B).label a ∈ integerPrimaryWords pal deg := by
  intro a ha
  change Sum.elim A.label B.label (finSumFinEquiv.symm a) ∈ integerPrimaryWords pal deg
  change (site.chart b).symm y ∈
      tsupport (Sum.elim A.weight.realField B.weight.realField (finSumFinEquiv.symm a)) ∪
      tsupport (Sum.elim A.weight.imagField B.weight.imagField (finSumFinEquiv.symm a)) at ha
  cases hp : finSumFinEquiv.symm a with
  | inl i =>
    rw [hp] at ha
    exact hA i ha
  | inr j =>
    rw [hp] at ha
    exact hB j ha

private theorem primary_cover_ancestry_union_left {site : MixedPhysicalSite κ L n M}
    {U : MixedPhysicalWeight κ n M} (coverU : MixedPrimaryCover site U)
    {b : L} {O : Set X} {palR : Finset κ} {y : X} (hy : y ∈ O) :
    let pal := fourierCellPrimaryPalette site U coverU b O ∪ palR
    ∀ a, (site.chart b).symm y ∈ tsupport (U.weight.realField a) ∪ tsupport (U.weight.imagField a) →
      U.label a ∈ integerPrimaryWords pal 1 := by
  intro pal a active
  have body : (site.chart b).symm y ∈ (site.chart (coverU.source a)).symm '' coverU.body a :=
    active.elim (fun h => coverU.realBody a h) (fun h => coverU.imagBody a h)
  have memL : coverU.primary a ∈ fourierCellPrimaryPalette site U coverU b O :=
    Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, body⟩, rfl⟩
  have mem : coverU.primary a ∈ pal := Finset.mem_union_left palR memL
  exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters pal _).2
    (Or.inr ⟨coverU.primary a, mem, coverU.label a⟩))

private theorem primary_cover_ancestry_union_right {site : MixedPhysicalSite κ L n M}
    {P₀ : MixedPhysicalWeight κ n M} (coverP : MixedPrimaryCover site P₀)
    {b : L} {O : Set X} {palL : Finset κ} {y : X} (hy : y ∈ O) :
    let pal := palL ∪ fourierCellPrimaryPalette site P₀ coverP b O
    ∀ a, (site.chart b).symm y ∈ tsupport (P₀.weight.realField a) ∪ tsupport (P₀.weight.imagField a) →
      P₀.label a ∈ integerPrimaryWords pal 1 := by
  intro pal a active
  have body : (site.chart b).symm y ∈ (site.chart (coverP.source a)).symm '' coverP.body a :=
    active.elim (fun h => coverP.realBody a h) (fun h => coverP.imagBody a h)
  have memR : coverP.primary a ∈ fourierCellPrimaryPalette site P₀ coverP b O :=
    Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, body⟩, rfl⟩
  have mem : coverP.primary a ∈ pal := Finset.mem_union_right palL memR
  exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters pal _).2
    (Or.inr ⟨coverP.primary a, mem, coverP.label a⟩))

/-- **Two-Register Common Primary Point for Stages `0` and `1`** (`(U, U, U, 0)` and `(U, Y, U, 1)`). -/
theorem twoScale_common_primary_point_stage01 [T2Space M] [CompactSpace M]
    (site : MixedPhysicalSite κ L n M) (U V Z : MixedPhysicalWeight κ n M) (i : Fin 3)
    (coverU : MixedPrimaryCover site U) (P₀ : MixedPhysicalWeight κ n M)
    (coverP : MixedPrimaryCover site P₀)
    (b : L) (alphabet : Finset κ) (K : Set X) (inside : K ⊆ (site.chart b).target)
    (priorB : 1 ≤ i.val → site.uses V (site.forcing U U U 0))
    (priorC : 2 ≤ i.val → site.uses Z (site.forcing U V U 1))
    (l : κ →₀ ℤ) (selected : l ∈ selectedReturnWordSet alphabet (i.val + 2) K (site.forcing U V Z i b)) :
    ∃ z ∈ K, (∑ k ∈ l.support, |(l k : ℝ)|) ≤ 4 ∧
      ∀ j ∈ l.support,
        (∃ a, coverU.primary a = j ∧ (site.chart b).symm z ∈ (site.chart (coverU.source a)).symm '' coverU.body a) ∨
        (∃ a, coverP.primary a = j ∧ (site.chart b).symm z ∈ (site.chart (coverP.source a)).symm '' coverP.body a) := by
  obtain ⟨z, hz, touch⟩ := selected_word_common_primary_point site U V Z i coverU b alphabet K
    inside priorB priorC l selected
  have mass : (∑ k ∈ l.support, |(l k : ℝ)|) ≤ 4 := by
    have bound := (selectedReturnWordSet_spec selected).2.2.1
    exact bound.trans (by exact_mod_cast (show i.val + 2 ≤ 4 by omega))
  exact ⟨z, hz, mass, fun j hj => Or.inl (touch j hj)⟩

private theorem mem_selectedReturnWordSet_cast {α : Type*} [DecidableEq α]
    {l : α →₀ ℤ} {pal : Finset α} {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {K : Set X} {f : X → X → X → ((α →₀ ℤ) →₀ ℝ) × ((α →₀ ℤ) →₀ ℝ)}
    (h : l ∈ selectedReturnWordSet pal k₁ K f) :
    l ∈ selectedReturnWordSet pal k₂ K f := hk ▸ h

/-- Specialized Stage-0 wrapper (literal degree `2`, zero unfolding of `selectedReturnWordSet`). -/
theorem twoScale_common_primary_point_stage0 [T2Space M] [CompactSpace M]
    (site : MixedPhysicalSite κ L n M) (U P₀ : MixedPhysicalWeight κ n M)
    (coverU : MixedPrimaryCover site U) (coverP : MixedPrimaryCover site P₀)
    (b : L) (alphabet : Finset κ) (K : Set X) (inside : K ⊆ (site.chart b).target)
    (l : κ →₀ ℤ) (selected : l ∈ selectedReturnWordSet alphabet 2 K (site.forcing U U U 0 b)) :
    ∃ z ∈ K, (∑ k ∈ l.support, |(l k : ℝ)|) ≤ 4 ∧
      ∀ j ∈ l.support,
        (∃ a, coverU.primary a = j ∧ (site.chart b).symm z ∈ (site.chart (coverU.source a)).symm '' coverU.body a) ∨
        (∃ a, coverP.primary a = j ∧ (site.chart b).symm z ∈ (site.chart (coverP.source a)).symm '' coverP.body a) :=
  twoScale_common_primary_point_stage01 site U U U 0 coverU P₀ coverP
    b alphabet K inside (fun bad => by omega) (fun bad => by omega) l
    (mem_selectedReturnWordSet_cast (show 2 = (0 : Fin 3).val + 2 by decide) selected)

/-- Specialized Stage-1 wrapper (literal degree `3`, zero unfolding of `selectedReturnWordSet`). -/
theorem twoScale_common_primary_point_stage1 [T2Space M] [CompactSpace M]
    (site : MixedPhysicalSite κ L n M) (U Y P₀ : MixedPhysicalWeight κ n M)
    (coverU : MixedPrimaryCover site U) (coverP : MixedPrimaryCover site P₀)
    (hY : site.uses Y (site.forcing U U U 0))
    (b : L) (alphabet : Finset κ) (K : Set X) (inside : K ⊆ (site.chart b).target)
    (l : κ →₀ ℤ) (selected : l ∈ selectedReturnWordSet alphabet 3 K (site.forcing U Y U 1 b)) :
    ∃ z ∈ K, (∑ k ∈ l.support, |(l k : ℝ)|) ≤ 4 ∧
      ∀ j ∈ l.support,
        (∃ a, coverU.primary a = j ∧ (site.chart b).symm z ∈ (site.chart (coverU.source a)).symm '' coverU.body a) ∨
        (∃ a, coverP.primary a = j ∧ (site.chart b).symm z ∈ (site.chart (coverP.source a)).symm '' coverP.body a) :=
  twoScale_common_primary_point_stage01 site U Y U 1 coverU P₀ coverP
    b alphabet K inside (fun _ => hY) (fun bad => by omega) l
    (mem_selectedReturnWordSet_cast (show 3 = (1 : Fin 3).val + 2 by decide) selected)

/-- General two-register common primary point for cross-stage `(U, P, U, 1)` for ANY
right primary weight `P` with primary cover `coverP`. -/
theorem twoScale_common_primary_point_cross [T2Space M] [CompactSpace M]
    (site : MixedPhysicalSite κ L n M) (U P : MixedPhysicalWeight κ n M)
    (coverU : MixedPrimaryCover site U) (coverP : MixedPrimaryCover site P)
    (b : L) (alphabet : Finset κ) (K : Set X) (inside : K ⊆ (site.chart b).target)
    (l : κ →₀ ℤ)
    (selected : l ∈ selectedReturnWordSet alphabet 3 K (site.forcing U P U 1 b)) :
    ∃ z ∈ K, (∑ k ∈ l.support, |(l k : ℝ)|) ≤ 4 ∧
      ∀ j ∈ l.support,
        (∃ a, coverU.primary a = j ∧ (site.chart b).symm z ∈ (site.chart (coverU.source a)).symm '' coverU.body a) ∨
        (∃ a, coverP.primary a = j ∧ (site.chart b).symm z ∈ (site.chart (coverP.source a)).symm '' coverP.body a) := by
  obtain ⟨_, _, hmass, z, hz, u, v, active⟩ := selectedReturnWordSet_spec selected
  obtain ⟨O_U, opU, validU, memU, readU⟩ := exists_local_primary_palette site U coverU b z (inside hz)
  obtain ⟨O_P, opP, _, memP, readP⟩ := exists_local_primary_palette site P coverP b z (inside hz)
  let O := O_U ∩ O_P
  have memO : z ∈ O := ⟨memU, memP⟩
  let palU := fourierCellPrimaryPalette site U coverU b O
  let palP := fourierCellPrimaryPalette site P coverP b O
  let pal := palU ∪ palP
  have hPalU : palU ⊆ fourierCellPrimaryPalette site U coverU b O_U := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, y, hy, hbody⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy.1, hbody⟩, rfl⟩
  have hPalP : palP ⊆ fourierCellPrimaryPalette site P coverP b O_P := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, y, hy, hbody⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy.2, hbody⟩, rfl⟩
  have hU_vel : ∀ y ∈ O, ∀ d : X,
      IntegerVelocityWordsAt (U.carriers (site.phase b) (site.wavelength b)) pal 1 (site.chart b) y d :=
    fun y hy => grid_velocities site U pal 1 b y (primary_cover_ancestry_union_left coverU hy)
  have hP_vel : ∀ y ∈ O, ∀ d : X,
      IntegerVelocityWordsAt (P.carriers (site.phase b) (site.wavelength b)) pal 2 (site.chart b) y d :=
    fun y hy => grid_velocities site P pal 2 b y
      (fun a ha => integerPrimaryWords_one_le_two (primary_cover_ancestry_union_right coverP hy a ha))
  have hword : l ∈ integerPrimaryWords pal 3 := by
    have hact := (foldedIntegerSource_ne_zero_iff _ _).1 active
    exact mixedWord_mem_of_local_forcing
      (U.carriers (site.phase b) (site.wavelength b))
      (P.carriers (site.phase b) (site.wavelength b))
      (U.carriers (site.phase b) (site.wavelength b))
      pal (site.chart b) 1 hU_vel (fun _ => hP_vel) (fun bad => by omega) l ⟨z, memO, u, v, hact⟩
  refine ⟨z, hz, hmass.trans (by norm_num), ?_⟩
  intro j hj
  have hjPal : j ∈ pal := (integerPrimaryWords_support_mass hword).1 hj
  rcases Finset.mem_union.mp hjPal with hjL | hjR
  · exact Or.inl (readU j (hPalU hjL))
  · exact Or.inr (readP j (hPalP hjR))

/-- **Two-Register Common Primary Point for Cross-Stage `R`** (`(U, scaleMixedWeight P₀ c, U, 1)`):
Every selected word has ONE point `z ∈ K` simultaneously meeting every active left primary body
in `coverU` and every active right primary body in `coverP`! -/
theorem twoScale_common_primary_point_crossR [T2Space M] [CompactSpace M]
    (site : MixedPhysicalSite κ L n M) (U P₀ : MixedPhysicalWeight κ n M) (c : ℝ)
    (coverU : MixedPrimaryCover site U) (coverP : MixedPrimaryCover site P₀)
    (b : L) (alphabet : Finset κ) (K : Set X) (inside : K ⊆ (site.chart b).target)
    (l : κ →₀ ℤ)
    (selected : l ∈ selectedReturnWordSet alphabet 3 K (site.forcing U (scaleMixedWeight P₀ c) U 1 b)) :
    ∃ z ∈ K, (∑ k ∈ l.support, |(l k : ℝ)|) ≤ 4 ∧
      ∀ j ∈ l.support,
        (∃ a, coverU.primary a = j ∧ (site.chart b).symm z ∈ (site.chart (coverU.source a)).symm '' coverU.body a) ∨
        (∃ a, coverP.primary a = j ∧ (site.chart b).symm z ∈ (site.chart (coverP.source a)).symm '' coverP.body a) :=
  twoScale_common_primary_point_cross site U (scaleMixedWeight P₀ c) coverU
    (scaleMixedWeight_cover coverP c) b alphabet K inside l selected

/-- General two-register common primary point for Stage `2` (`U₄`) for ANY right primary weight `P`
with primary cover `coverP` (free of `scaleMixedWeight` unfolding). -/
theorem twoScale_common_primary_point_stage2_general [T2Space M] [CompactSpace M]
    (site : MixedPhysicalSite κ L n M) (U P Y Z R : MixedPhysicalWeight κ n M)
    (coverU : MixedPrimaryCover site U) (coverP : MixedPrimaryCover site P)
    (hY : site.uses Y (site.forcing U U U 0))
    (hZ : site.uses Z (site.forcing U Y U 1))
    (hR : site.uses R (site.forcing U P U 1))
    (b : L) (alphabet : Finset κ) (K : Set X) (inside : K ⊆ (site.chart b).target)
    (l : κ →₀ ℤ)
    (selected : l ∈ selectedReturnWordSet alphabet 4 K
      (site.forcing U (appendMixedWeight Y P) (appendMixedWeight Z R) 2 b)) :
    ∃ z ∈ K, (∑ k ∈ l.support, |(l k : ℝ)|) ≤ 4 ∧
      ∀ j ∈ l.support,
        (∃ a, coverU.primary a = j ∧ (site.chart b).symm z ∈ (site.chart (coverU.source a)).symm '' coverU.body a) ∨
        (∃ a, coverP.primary a = j ∧ (site.chart b).symm z ∈ (site.chart (coverP.source a)).symm '' coverP.body a) := by
  obtain ⟨_, _, hmass, z, hz, u, v, active⟩ := selectedReturnWordSet_spec selected
  obtain ⟨O_U, opU, validU, memU, readU⟩ := exists_local_primary_palette site U coverU b z (inside hz)
  obtain ⟨O_P, opP, _, memP, readP⟩ := exists_local_primary_palette site P coverP b z (inside hz)
  let O := O_U ∩ O_P
  have opO : IsOpen O := opU.inter opP
  have validO : O ⊆ (site.chart b).target := Set.inter_subset_left.trans validU
  have memO : z ∈ O := ⟨memU, memP⟩
  let palU := fourierCellPrimaryPalette site U coverU b O
  let palP := fourierCellPrimaryPalette site P coverP b O
  let pal := palU ∪ palP
  have hPalU : palU ⊆ fourierCellPrimaryPalette site U coverU b O_U := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, y, hy, hbody⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy.1, hbody⟩, rfl⟩
  have hPalP : palP ⊆ fourierCellPrimaryPalette site P coverP b O_P := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, y, hy, hbody⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy.2, hbody⟩, rfl⟩
  have hU_anc : ∀ y ∈ O, ∀ a,
      (site.chart b).symm y ∈ tsupport (U.weight.realField a) ∪ tsupport (U.weight.imagField a) →
      U.label a ∈ integerPrimaryWords pal 1 :=
    fun y hy => primary_cover_ancestry_union_left coverU hy
  have hU_vel : ∀ y ∈ O, ∀ d : X,
      IntegerVelocityWordsAt (U.carriers (site.phase b) (site.wavelength b)) pal 1 (site.chart b) y d :=
    fun y hy => grid_velocities site U pal 1 b y (hU_anc y hy)
  have hP_anc : ∀ y ∈ O, ∀ a,
      (site.chart b).symm y ∈ tsupport (P.weight.realField a) ∪ tsupport (P.weight.imagField a) →
      P.label a ∈ integerPrimaryWords pal 2 :=
    fun y hy a ha => integerPrimaryWords_one_le_two (primary_cover_ancestry_union_right coverP hy a ha)
  have hP_vel : ∀ y ∈ O, ∀ d : X,
      IntegerVelocityWordsAt (P.carriers (site.phase b) (site.wavelength b)) pal 2 (site.chart b) y d :=
    fun y hy => grid_velocities site P pal 2 b y (hP_anc y hy)
  have hY_anc : ∀ y ∈ O, ∀ a,
      (site.chart b).symm y ∈ tsupport (Y.weight.realField a) ∪ tsupport (Y.weight.imagField a) →
      Y.label a ∈ integerPrimaryWords pal 2 := fun y hy a ha =>
    grid_returned_label site Y U U U 0 pal b O (hY b O opO validO)
      hU_vel (fun bad => by omega) (fun bad => by omega) y hy a ha
  have hY_vel : ∀ y ∈ O, ∀ d : X,
      IntegerVelocityWordsAt (Y.carriers (site.phase b) (site.wavelength b)) pal 2 (site.chart b) y d :=
    fun y hy => grid_velocities site Y pal 2 b y (hY_anc y hy)
  have hYP_vel : ∀ y ∈ O, ∀ d : X,
      IntegerVelocityWordsAt ((appendMixedWeight Y P).carriers (site.phase b) (site.wavelength b))
        pal 2 (site.chart b) y d :=
    fun y hy => grid_velocities site (appendMixedWeight Y P) pal 2 b y
      (appendMixedWeight_tsupport_ancestry (hY_anc y hy) (hP_anc y hy))
  have hZ_anc : ∀ y ∈ O, ∀ a,
      (site.chart b).symm y ∈ tsupport (Z.weight.realField a) ∪ tsupport (Z.weight.imagField a) →
      Z.label a ∈ integerPrimaryWords pal 3 := fun y hy a ha =>
    grid_returned_label site Z U Y U 1 pal b O (hZ b O opO validO)
      hU_vel (fun _ => hY_vel) (fun bad => by omega) y hy a ha
  have hR_anc : ∀ y ∈ O, ∀ a,
      (site.chart b).symm y ∈ tsupport (R.weight.realField a) ∪ tsupport (R.weight.imagField a) →
      R.label a ∈ integerPrimaryWords pal 3 := fun y hy a ha =>
    grid_returned_label site R U P U 1 pal b O (hR b O opO validO)
      hU_vel (fun _ => hP_vel) (fun bad => by omega) y hy a ha
  have hZR_vel : ∀ y ∈ O, ∀ d : X,
      IntegerVelocityWordsAt ((appendMixedWeight Z R).carriers (site.phase b) (site.wavelength b))
        pal 3 (site.chart b) y d :=
    fun y hy => grid_velocities site (appendMixedWeight Z R) pal 3 b y
      (appendMixedWeight_tsupport_ancestry (hZ_anc y hy) (hR_anc y hy))
  have hword : l ∈ integerPrimaryWords pal 4 := by
    have hact := (foldedIntegerSource_ne_zero_iff _ _).1 active
    exact mixedWord_mem_of_local_forcing
      (U.carriers (site.phase b) (site.wavelength b))
      ((appendMixedWeight Y P).carriers (site.phase b) (site.wavelength b))
      ((appendMixedWeight Z R).carriers (site.phase b) (site.wavelength b))
      pal (site.chart b) 2 hU_vel (fun _ => hYP_vel) (fun _ => hZR_vel) l ⟨z, memO, u, v, hact⟩
  refine ⟨z, hz, hmass.trans (by norm_num), ?_⟩
  intro j hj
  have hjPal : j ∈ pal := (integerPrimaryWords_support_mass hword).1 hj
  rcases Finset.mem_union.mp hjPal with hjL | hjR
  · exact Or.inl (readU j (hPalU hjL))
  · exact Or.inr (readP j (hPalP hjR))

/-- **Two-Register Common Primary Point for Stage `2` (`U₄`)**
(`(U, appendMixedWeight Y (scaleMixedWeight P₀ c), appendMixedWeight Z R, 2)`):
Every selected word has ONE point `z ∈ K` simultaneously meeting every active left primary body
in `coverU` and every active right primary body in `coverP`! -/
theorem twoScale_common_primary_point_stage2 [T2Space M] [CompactSpace M]
    (site : MixedPhysicalSite κ L n M) (U P₀ Y Z R : MixedPhysicalWeight κ n M) (c : ℝ)
    (coverU : MixedPrimaryCover site U) (coverP : MixedPrimaryCover site P₀)
    (hY : site.uses Y (site.forcing U U U 0))
    (hZ : site.uses Z (site.forcing U Y U 1))
    (hR : site.uses R (site.forcing U (scaleMixedWeight P₀ c) U 1))
    (b : L) (alphabet : Finset κ) (K : Set X) (inside : K ⊆ (site.chart b).target)
    (l : κ →₀ ℤ)
    (selected : l ∈ selectedReturnWordSet alphabet 4 K
      (site.forcing U (appendMixedWeight Y (scaleMixedWeight P₀ c)) (appendMixedWeight Z R) 2 b)) :
    ∃ z ∈ K, (∑ k ∈ l.support, |(l k : ℝ)|) ≤ 4 ∧
      ∀ j ∈ l.support,
        (∃ a, coverU.primary a = j ∧ (site.chart b).symm z ∈ (site.chart (coverU.source a)).symm '' coverU.body a) ∨
        (∃ a, coverP.primary a = j ∧ (site.chart b).symm z ∈ (site.chart (coverP.source a)).symm '' coverP.body a) :=
  twoScale_common_primary_point_stage2_general site U (scaleMixedWeight P₀ c) Y Z R
    coverU (scaleMixedWeight_cover coverP c) hY hZ hR b alphabet K inside l selected

/-- Restrict a two-register word `l : (ℕ ⊕ ℕ) →₀ ℤ` with a common primary witness `z` in
`coverU` (on `Sum.inl`) and `coverP` (on `Sum.inr`) to `m : (Fin N₁ ⊕ Fin N₂) →₀ ℤ`. -/
theorem twoScale_restrict_word
    (site : MixedPhysicalSite Reg L n M)
    (U P₀ : MixedPhysicalWeight Reg n M)
    (coverU : MixedPrimaryCover site U) (coverP : MixedPrimaryCover site P₀)
    (namedU : ∀ a, U.label a = sampledPrimaryLabel a)
    (namedP : ∀ a, P₀.label a = sampledPrimaryRightLabel a)
    (b : L) (z : X) (l : Reg →₀ ℤ)
    (mass : (∑ k ∈ l.support, |(l k : ℝ)|) ≤ 4)
    (touch : ∀ k ∈ l.support,
      (∃ a, coverU.primary a = k ∧ (site.chart b).symm z ∈ (site.chart (coverU.source a)).symm '' coverU.body a) ∨
      (∃ a, coverP.primary a = k ∧ (site.chart b).symm z ∈ (site.chart (coverP.source a)).symm '' coverP.body a)) :
    let index := twoScaleRegister U.weight.count P₀.weight.count
    ∃ m : (Fin U.weight.count ⊕ Fin P₀.weight.count) →₀ ℤ,
      m.embDomain index = l ∧ m.support.card = l.support.card ∧
      (∑ a ∈ m.support, |(m a : ℝ)|) ≤ 4 ∧
      (∀ i, Sum.inl i ∈ m.support →
        (site.chart b).symm z ∈ (site.chart (coverU.source i)).symm '' coverU.body i) ∧
      (∀ j, Sum.inr j ∈ m.support →
        (site.chart b).symm z ∈ (site.chart (coverP.source j)).symm '' coverP.body j) := by
  intro index
  have hLabU (a : Fin U.weight.count) : coverU.primary a = Sum.inl a.val := by
    by_contra diff
    rcases coverU.label a with eq | eq
    · have wrong := congrArg (fun f : Reg →₀ ℤ => f (Sum.inl a.val)) ((namedU a).symm.trans eq)
      simp [sampledPrimaryLabel, Ne.symm diff] at wrong
    · have wrong := congrArg (fun f : Reg →₀ ℤ => f (Sum.inl a.val)) ((namedU a).symm.trans eq)
      simp [sampledPrimaryLabel, Ne.symm diff] at wrong
  have hLabP (a : Fin P₀.weight.count) : coverP.primary a = Sum.inr a.val := by
    by_contra diff
    rcases coverP.label a with eq | eq
    · have wrong := congrArg (fun f : Reg →₀ ℤ => f (Sum.inr a.val)) ((namedP a).symm.trans eq)
      simp [sampledPrimaryRightLabel, Ne.symm diff] at wrong
    · have wrong := congrArg (fun f : Reg →₀ ℤ => f (Sum.inr a.val)) ((namedP a).symm.trans eq)
      simp [sampledPrimaryRightLabel, Ne.symm diff] at wrong
  let m : (Fin U.weight.count ⊕ Fin P₀.weight.count) →₀ ℤ :=
    Finsupp.equivFunOnFinite.symm (fun a => l (index a))
  have read (a : Fin U.weight.count ⊕ Fin P₀.weight.count) : m a = l (index a) := rfl
  have signed : m.embDomain index = l := by
    ext p
    by_cases yes : ∃ a, index a = p
    · obtain ⟨a, rfl⟩ := yes
      simpa using read a
    · have miss : p ∉ l.support := by
        intro hp
        rcases touch p hp with ⟨a, eq, _⟩ | ⟨a, eq, _⟩
        · exact yes ⟨Sum.inl a, (hLabU a).symm.trans eq⟩
        · exact yes ⟨Sum.inr a, (hLabP a).symm.trans eq⟩
      have gone : p ∉ (m.embDomain index).support := by
        intro hp
        obtain ⟨a, _, eq⟩ := Finset.mem_map.mp (show p ∈ m.support.map index from hp)
        exact yes ⟨a, eq⟩
      exact (Finsupp.notMem_support_iff.mp gone).trans (Finsupp.notMem_support_iff.mp miss).symm
  obtain ⟨_, _, hsum, hcard⟩ := twoScale_register_support m l signed
  refine ⟨m, signed, hcard.symm, hsum ▸ mass, ?_, ?_⟩
  · intro i hi
    have hmem : Sum.inl i.val ∈ l.support := by
      rw [← signed]
      exact Finset.mem_map.mpr ⟨Sum.inl i, hi, rfl⟩
    rcases touch (Sum.inl i.val) hmem with ⟨a, eq, hbody⟩ | ⟨a, eq, _⟩
    · have ha : a = i := Fin.ext (Sum.inl.inj ((hLabU a).symm.trans eq))
      subst ha
      exact hbody
    · exact absurd ((hLabP a).symm.trans eq) (by simp)
  · intro j hj
    have hmem : Sum.inr j.val ∈ l.support := by
      rw [← signed]
      exact Finset.mem_map.mpr ⟨Sum.inr j, hj, rfl⟩
    rcases touch (Sum.inr j.val) hmem with ⟨a, eq, _⟩ | ⟨a, eq, hbody⟩
    · exact absurd ((hLabU a).symm.trans eq) (by simp)
    · have ha : a = j := Fin.ext (Sum.inr.inj ((hLabP a).symm.trans eq))
      subst ha
      exact hbody

end CarrierAndCommonWitness

/-! ## Section 3: Non-Circular Pre-State Observer & Two-Register Visibility / Fine Pencil -/

section NonCircularObserverAndPencil

variable {n stage levelsL levelsR : ℕ} {M L : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Cov" => StrongDual ℝ X

/-- Combined two-register retained index embedding `Fin countL ⊕ Fin countR ↪ KeyL ⊕ KeyR`,
supporting two INDEPENDENT layer counts `(levelsL, levelsR)`! -/
def twoScaleRetainedIndex
    (familyL : Fin levelsL → PhysicalBand n M)
    (familyR : Fin levelsR → PhysicalBand n M)
    {BankL : Fin levelsL → Type*} {BankR : Fin levelsR → Type*}
    (slotL : ∀ t, Fin (familyL t).count ↪ BankL t)
    (slotR : ∀ t, Fin (familyR t).count ↪ BankR t) :
    (Fin (Fintype.card (PhysicalBand.Label familyL)) ⊕
     Fin (Fintype.card (PhysicalBand.Label familyR))) ↪
    ((Σ t, BankL t) ⊕ (Σ t, BankR t)) where
  toFun := Sum.map (historyRetainedIndex familyL slotL) (historyRetainedIndex familyR slotR)
  inj' := by
    rintro (i₁ | j₁) (i₂ | j₂) h <;> simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq] at h
    · exact congrArg Sum.inl ((historyRetainedIndex familyL slotL).injective h)
    · exact congrArg Sum.inr ((historyRetainedIndex familyR slotR).injective h)

/-- Two-schedule band width on the disjoint union `KeyL ⊕ KeyR`:
`bandWidth par levelsL h (t.val + 1)` on `Sum.inl ⟨t, _⟩` and
`bandWidth par levelsR h (t.val + 1)` on `Sum.inr ⟨t, _⟩`. -/
def twoScaleKeyWidth (par : PhysicalFeedbackParameters n stage) (h : ℝ)
    {BankL : Fin levelsL → Type*} {BankR : Fin levelsR → Type*} :
    ((Σ t : Fin levelsL, BankL t) ⊕ (Σ t : Fin levelsR, BankR t)) → ℝ :=
  Sum.elim (fun a => bandWidth par levelsL h (a.1.val + 1))
    (fun b => bandWidth par levelsR h (b.1.val + 1))

/-- **Non-Circular Pre-State Observer Reading**: produces atlas constants `B ≥ 1` and `T ≥ 1`
BEFORE `par : PhysicalFeedbackParameters n stage` is chosen, then for ANY `par` yields `limit : Pos`
and the full `history_observed_letters` bounds on `Reg = ℕ ⊕ ℕ`.
This breaks the circularity between `(rawRates, kernels)` and `par = pricedGridParameters ... rawRates cost`! -/
theorem twoScale_observed_letters_prestate
    (atlas : BufferedScalarAtlas L n M) (window : L → Set M)
    (closed : ∀ i, IsClosed (window i)) (inside : ∀ i, window i ⊆ (atlas.chart i).source)
    (carried : ∀ i, tsupport (atlas.part i) ⊆ window i)
    (collar : MaterialPhaseCollar atlas window)
    {A ε fee value : ℝ} (big : 1 ≤ A) (ep : 0 < ε) (fnn : 0 ≤ fee) :
    let span := historyCenterSpan n A
    ∃ B : ℝ, 1 ≤ B ∧ ∃ T : ℝ, 1 ≤ T ∧
    ∀ (par : PhysicalFeedbackParameters n stage),
    ∃ limit : Pos,
    ∀ site : MixedPhysicalSite Reg L n M, site.atlas = atlas → site.window = window →
    site.amplitude ≤ (limit : ℝ) →
    (∀ (i j : L) (p y : M),
      p ∈ site.window j → p ∈ site.window i → y ∈ (site.chart i).source →
      (site.scale : ℝ) * dist (site.chart i y) (site.chart i p) ≤ ε →
      y ∈ (site.chart j).source ∧
        dist (site.chart j y) (site.chart j p) ≤ A * dist (site.chart i y) (site.chart i p)) →
    let h := site.amplitude
    let e := blockExponent stage
    let reach := h ^ (e / 2 - par.β)
    let u := 33 * h ^ (e / 2 - e / 640) / 128
    ∀ (origins : L → X) (mesh : Pos), (mesh : ℝ) = Real.sqrt (h ^ e) →
    ∀ (o : L) (m : Fin n → ℤ) (y : X),
      y ∈ physicalGridSourceBody site.atlas site.center site.scale origins mesh o m →
    let z := nativeGridCenter (origins o) mesh m
    let Z := closedBall z (materialGridRadius n mesh)
    let ob := site.chart o
    Z ⊆ site.obs o →
    ∀ (word : Reg →₀ ℤ) (owner : Reg → L) (point center : Reg → X)
      (d : Reg → Pos) (letter : Reg → Cov) (offset : Reg → ℝ) (draw : Reg → X → Cov),
    let chart := fun k => site.chart (owner k)
    let phase := fun k => (collar.affine site.center site.scale (owner k) (letter k) (offset k)).phase
      ∘ (ob.symm : X → M)
    (∀ k ∈ word.support,
      (d k : ℝ) ≤ (mesh : ℝ) ∧
      closedBall (center k) (8 * u) ⊆ (chart k).target ∩ (chart k).symm ⁻¹' site.window (owner k) ∧
      point k ∈ closedBall (center k) (4 * u) ∧ ob.symm y ∈ site.window (owner k) ∧
      dist (chart k (ob.symm y)) (point k) ≤ (d k : ℝ) * (2 / h ^ par.β) ∧
      ∀ ref ∈ closedBall (center k) (8 * u), ‖draw k ref‖ ≤ value ∧
        ‖letter k - draw k ref‖ ≤ (fee / u) * dist (point k) ref) →
    0 < u ∧ u ≤ 1 ∧ 2 * materialGridRadius n mesh ≤ (collar.radius : ℝ) ∧
    ∀ a ∈ word.support,
    let own := chart a
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let J := fderiv ℝ back z
    let frozen := fun k =>
      let cross := ((chart k) : M → X) ∘ (own.symm : X → M)
      (draw k (cross (point a))).comp (fderiv ℝ cross (point a))
    (∀ x ∈ Z, ob.symm x ∈ own.source ∧ ob.symm x ∈ site.window (owner a) ∧
      back x ∈ closedBall (center a) (8 * u) ∧ dist (back x) (point a) ≤ span * reach) ∧
    ∀ k ∈ word.support,
      ‖frozen k‖ ≤ value * B ∧ ‖(frozen k).comp J‖ ≤ value * B * T ∧
      dist (fderiv ℝ (phase k) z) ((frozen k).comp J) ≤
        historyDriftFee A B T span fee value * (reach / u) := by
  intro span
  obtain ⟨B, bp, crossing⟩ := history_center_pair atlas window closed inside
  obtain ⟨T, tp, observer⟩ := history_observer_reading (Key := Reg) atlas window closed inside
  refine ⟨B, bp, T, tp, ?_⟩
  intro par
  obtain ⟨sp, limit, flight⟩ := history_center_span par (lt_min ep collar.radius.property) big
  refine ⟨limit, ?_⟩
  intro site same paid small compare h e reach u origins mesh width o m y hit z Z ob seen
    word owner point center d letter offset draw chart phase live
  obtain ⟨up, unit, _, narrow, short, wide, coarse⟩ := flight h site.positive site.small small
  obtain ⟨diameter, cap⟩ := coarse mesh width
  have an := zero_le_one.trans big
  have actual (i : L) : tsupport (site.atlas.part i) ⊆ site.window i := by
    rw [same, paid]
    exact carried i
  have target (x : X) (hx : x ∈ Z) : x ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ (seen hx)
  have placed (a : Reg) (ha : a ∈ word.support) (x : X) (hx : x ∈ Z) :
      ob.symm x ∈ (chart a).source ∧ ob.symm x ∈ site.window (owner a) ∧
      chart a (ob.symm x) ∈ closedBall (center a) (8 * u) ∧
      dist (chart a (ob.symm x)) (point a) ≤ span * reach := by
    obtain ⟨size, src, inner, visit, close, _⟩ := live a ha
    obtain ⟨valid, belongs, room, _, motion⟩ := (history_center_placement site an compare actual
      origins mesh o m short (diameter.trans (min_le_left _ _))
      (cap (d a) size) inner src hit visit close).2.2 x hx (target x hx)
    exact ⟨valid, belongs, room, motion⟩
  refine ⟨up, unit, diameter.trans (min_le_right _ _), ?_⟩
  intro a ha own back J frozen
  refine ⟨placed a ha, ?_⟩
  have centerMem : z ∈ Z := mem_closedBall_self (materialGridRadius_pos n mesh).le
  obtain ⟨_, first, root, moved⟩ := placed a ha z centerMem
  have Jcap := (observer site same paid o (owner a) z (seen centerMem) first).2.2.1
  intro k hk
  obtain ⟨_, second, _, nearby⟩ := placed k hk z centerMem
  obtain ⟨_, source, inner, _, _, cost⟩ := live k hk
  obtain ⟨ref, travel, bound, drift⟩ := crossing site same paid o (owner a) (owner k)
    A ε (span * reach) u an up (narrow.trans (min_le_left _ _)) wide (compare _ _)
    (center a) (center k) (point a) (point k) z (target z centerMem)
    (live a ha).2.1 source (live a ha).2.2.1 inner first second root moved nearby
  obtain ⟨size, changeFee⟩ := cost _ ref
  exact history_frequency_drift (zero_le_one.trans bp) fnn (zero_le_one.trans sp)
    (show 0 ≤ reach from Real.rpow_nonneg site.positive.le _) up unit atlas window collar
    site same paid o (owner a) (owner k) z (point a) (point k) (seen centerMem) second
    (letter k) _ (offset k) Jcap travel bound (drift _ _) size changeFee

/-- Two-register counterpart of `history_retained_visibility`: a common physical point `p : M`
meeting all active supports of `m : (Fin countL ⊕ Fin countR) →₀ ℤ` implies mutual visibility
in `historyVisibleZone` across BOTH registers. -/
theorem twoScale_retained_visibility (par : PhysicalFeedbackParameters n stage)
    {δ A : ℝ} (dp : 0 < δ) (big : 1 ≤ A) :
    ∃ entry : Pos, ∀ site : MixedPhysicalSite Reg L n M, site.amplitude ≤ (entry : ℝ) →
    (∀ (i j : L) (p y : M),
      p ∈ site.window j → p ∈ site.window i → y ∈ (site.chart i).source →
      (site.scale : ℝ) * dist (site.chart i y) (site.chart i p) ≤ δ →
      y ∈ (site.chart j).source ∧
        dist (site.chart j y) (site.chart j p) ≤ A * dist (site.chart i y) (site.chart i p)) →
    let h := site.amplitude
    let e := blockExponent stage
    let halo := ((A + 1) * 2) * h ^ (e / 2 - par.β)
    ∀ u : Pos, (u : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 →
    ∀ {levelsL levelsR : ℕ}, 0 < levelsL → 0 < levelsR →
    ∀ (familyL : Fin levelsL → PhysicalBand n M)
      (familyR : Fin levelsR → PhysicalBand n M)
      {BankL : Fin levelsL → Type*} {BankR : Fin levelsR → Type*}
      [∀ t, Fintype (BankL t)] [∀ t, Fintype (BankR t)]
      (slotL : ∀ t, Fin (familyL t).count ↪ BankL t)
      (slotR : ∀ t, Fin (familyR t).count ↪ BankR t),
    let Key := (Σ t, BankL t) ⊕ (Σ t, BankR t)
    let idx := twoScaleRetainedIndex familyL familyR slotL slotR
    let width := twoScaleKeyWidth par h (BankL := BankL) (BankR := BankR)
    ∀ (owner : Key → L) (center point : Key → X) (window : Key → Set X),
    let zone := historyVisibleZone site.chart owner point window halo
    (∀ a, closedBall (center a) (8 * (u : ℝ)) ⊆ window a) →
    ∀ (p : M) (m : (Fin (Fintype.card (PhysicalBand.Label familyL)) ⊕
                    Fin (Fintype.card (PhysicalBand.Label familyR))) →₀ ℤ),
    2 ≤ m.support.card → (∑ i ∈ m.support, |(m i : ℝ)|) ≤ 4 →
    (∀ i ∈ m.support, let a := idx i
      point a ∈ (site.chart (owner a)).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
      p ∈ site.window (owner a) ∧
      ‖site.chart (owner a) p - point a‖ ≤ width a * (2 / h ^ par.β)) →
    let full := m.embDomain idx
    2 ≤ full.support.card ∧ (∑ a ∈ full.support, |(full a : ℝ)|) ≤ 4 ∧
    (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) ∧
    (∀ a ∈ full.support, ∃ i ∈ m.support, idx i = a) ∧
    (∀ i, full (idx i) = m i) := by
  obtain ⟨entry, gate⟩ := history_cluster_collar par dp A big
  refine ⟨entry, ?_⟩
  intro site entered compare h e halo u scale levelsL levelsR posL posR familyL familyR
    BankL BankR _ _ slotL slotR Key idx width owner center point window zone inside p m
    multiple mass active full
  obtain ⟨collar, room, identity, paid⟩ := gate h site.positive entered
  let reach := 2 * h ^ (e / 2 - par.β)
  have fits : A * reach + reach ≤ (u : ℝ) := identity.symm.le.trans (room.trans_eq scale.symm)
  have close (i) (hi : i ∈ m.support) :
      dist (site.chart (owner (idx i)) p) (point (idx i)) ≤ reach := by
    rw [dist_eq_norm]
    cases i with
    | inl j₁ =>
      have range := band_range par posL site.positive site.small
        ((historyRetainedIndex familyL slotL j₁).1.val + 1)
        (historyRetainedIndex familyL slotL j₁).1.isLt
      exact (active (Sum.inl j₁) hi).2.2.2.trans (paid ⟨_, range.1⟩ range.2.2.1)
    | inr j₂ =>
      have range := band_range par posR site.positive site.small
        ((historyRetainedIndex familyR slotR j₂).1.val + 1)
        (historyRetainedIndex familyR slotR j₂).1.isLt
      exact (active (Sum.inr j₂) hi).2.2.2.trans (paid ⟨_, range.1⟩ range.2.2.1)
  have supp : full.support = m.support.map idx := rfl
  have same (i) : full (idx i) = m i := by simp [full]
  have pre (a) (ha : a ∈ full.support) : ∃ i ∈ m.support, idx i = a :=
    Finset.mem_map.mp (supp ▸ ha)
  refine ⟨by rw [supp, Finset.card_map]; exact multiple, ?_, ?_, pre, same⟩
  · rw [supp, Finset.sum_map]
    simpa only [same] using mass
  · intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := pre a ha
    obtain ⟨j, hj, rfl⟩ := pre b hb
    obtain ⟨src, seen, nearby⟩ := history_visible_pair site (zero_le_one.trans big) collar fits
      u.property compare (active i hi).1 (active i hi).2.2.1 (active j hj).2.2.1
      (close i hi) (close j hj) (active j hj).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, src, inside _ seen, nearby.trans_eq identity.symm⟩

/-- Two-register counterpart of `history_fine_pencil`: transfers the simultaneous draw
determinant test on `full = m.embDomain idx : Key →₀ ℤ` (with independent layer counts
`(levelsL, levelsR)`) to `materialSignedReading l ref tune freq`. -/
theorem twoScale_fine_pencil {J : Type*} [Fintype J] [DecidableEq J]
    (par : PhysicalFeedbackParameters n stage) (h : ℝ)
    (familyL : Fin levelsL → PhysicalBand n M)
    (familyR : Fin levelsR → PhysicalBand n M)
    {BankL : Fin levelsL → Type*} {BankR : Fin levelsR → Type*}
    (slotL : ∀ t, Fin (familyL t).count ↪ BankL t)
    (slotR : ∀ t, Fin (familyR t).count ↪ BankR t)
    (sameL : ∀ t i, (familyL t).wavelength i = (bandWidth par levelsL h (t.val + 1)) ^ 2)
    (sameR : ∀ t i, (familyR t).wavelength i = (bandWidth par levelsR h (t.val + 1)) ^ 2)
    (pencil : ((Σ t, BankL t) ⊕ (Σ t, BankR t)) → Cov → Matrix J J ℝ)
    (frozen : ((Σ t, BankL t) ⊕ (Σ t, BankR t)) → ((Σ t, BankL t) ⊕ (Σ t, BankR t)) → Cov)
    (m : (Fin (Fintype.card (PhysicalBand.Label familyL)) ⊕
          Fin (Fintype.card (PhysicalBand.Label familyR))) →₀ ℤ)
    (word : Reg →₀ ℤ)
    (signed : m.embDomain (twoScaleRegister _ _) = word)
    (tune : Reg → ℝ)
    (hTuneL : ∀ i, tune (Sum.inl i.val) = PhysicalBand.wave familyL i)
    (hTuneR : ∀ j, tune (Sum.inr j.val) = PhysicalBand.wave familyR j) :
    let Key := (Σ t, BankL t) ⊕ (Σ t, BankR t)
    let idx := twoScaleRetainedIndex familyL familyR slotL slotR
    let full := m.embDomain idx
    let reference := h ^ (blockExponent stage + 2 * par.β)
    let width := twoScaleKeyWidth par h (BankL := BankL) (BankR := BankR)
    (∃ a ∈ full.support,
      let coeff := fun b : Key => (full b : ℝ) * (reference / (width b) ^ 2)
      h ^ par.detLoss < |(pencil a (∑ b ∈ full.support, coeff b • frozen a b)).det|) →
    ∃ i ∈ m.support, ∀ freq : Reg → Cov,
      (∀ j ∈ m.support, freq (twoScaleRegister _ _ j) = frozen (idx i) (idx j)) →
      h ^ par.detLoss < |(pencil (idx i) (materialSignedReading word reference tune freq)).det| := by
  intro Key idx full reference width draw
  obtain ⟨a, ha, det⟩ := draw
  have supp : full.support = m.support.map idx := rfl
  rw [supp] at ha
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
  have hWave (j : Fin (Fintype.card (PhysicalBand.Label familyL)) ⊕
                  Fin (Fintype.card (PhysicalBand.Label familyR))) :
      Sum.elim (PhysicalBand.wave familyL) (PhysicalBand.wave familyR) j = (width (idx j)) ^ 2 := by
    cases j with
    | inl j₁ =>
      exact sameL (PhysicalBand.read familyL j₁).1 (PhysicalBand.read familyL j₁).2
    | inr j₂ =>
      exact sameR (PhysicalBand.read familyR j₂).1 (PhysicalBand.read familyR j₂).2
  have hTune (j : Fin (Fintype.card (PhysicalBand.Label familyL)) ⊕
                  Fin (Fintype.card (PhysicalBand.Label familyR))) :
      tune (twoScaleRegister _ _ j) =
        Sum.elim (PhysicalBand.wave familyL) (PhysicalBand.wave familyR) j := by
    cases j with
    | inl j₁ => exact hTuneL j₁
    | inr j₂ => exact hTuneR j₂
  refine ⟨i, hi, ?_⟩
  intro freq read
  have hSum1 : materialSignedReading word reference tune freq =
      ∑ j ∈ m.support, ((m j : ℝ) * (reference /
        Sum.elim (PhysicalBand.wave familyL) (PhysicalBand.wave familyR) j)) •
        frozen (idx i) (idx j) :=
    twoScale_register_frequency m word signed
      (Sum.elim (PhysicalBand.wave familyL) (PhysicalBand.wave familyR))
      tune hTune reference (fun j => frozen (idx i) (idx j)) freq read
  have hSum2 : (∑ b ∈ full.support, ((full b : ℝ) * (reference / (width b) ^ 2)) • frozen (idx i) b) =
      ∑ j ∈ m.support, ((m j : ℝ) * (reference /
        Sum.elim (PhysicalBand.wave familyL) (PhysicalBand.wave familyR) j)) •
        frozen (idx i) (idx j) := by
    rw [supp, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro j _
    have hcoeff : full (idx j) = m j := by simp [full]
    rw [hcoeff, hWave j]
  rw [hSum1, ← hSum2]
  exact det

theorem twoScale_observed_letters_at_aperture
    (atlas : BufferedScalarAtlas L n M) (window : L → Set M)
    (closed : ∀ i, IsClosed (window i)) (inside : ∀ i, window i ⊆ (atlas.chart i).source)
    (carried : ∀ i, tsupport (atlas.part i) ⊆ window i)
    (collar : MaterialPhaseCollar atlas window)
    {A ε fee value : ℝ} (big : 1 ≤ A) (ep : 0 < ε) (fnn : 0 ≤ fee) :
    let span := historyCenterSpan n A
    ∃ B : ℝ, 1 ≤ B ∧ ∃ T : ℝ, 1 ≤ T ∧
    ∀ (aperture : PhysicalFeedbackParameters n stage),
    ∃ limit : Pos,
    ∀ site : MixedPhysicalSite Reg L n M, site.atlas = atlas → site.window = window →
    site.amplitude ≤ (limit : ℝ) →
    (∀ (i j : L) (p y : M),
      p ∈ site.window j → p ∈ site.window i → y ∈ (site.chart i).source →
      (site.scale : ℝ) * dist (site.chart i y) (site.chart i p) ≤ ε →
      y ∈ (site.chart j).source ∧
        dist (site.chart j y) (site.chart j p) ≤ A * dist (site.chart i y) (site.chart i p)) →
    let h := site.amplitude
    let e := blockExponent stage
    let reach := h ^ (e / 2 - aperture.β)
    let u := 33 * h ^ (e / 2 - e / 640) / 128
    ∀ (origins : L → X) (mesh : Pos), (mesh : ℝ) ≤ reach →
    ∀ (o : L) (m : Fin n → ℤ) (y : X),
      y ∈ physicalGridSourceBody site.atlas site.center site.scale origins mesh o m →
    let z := nativeGridCenter (origins o) mesh m
    let Z := closedBall z (materialGridRadius n mesh)
    let ob := site.chart o
    Z ⊆ site.obs o →
    ∀ (word : Reg →₀ ℤ) (owner : Reg → L) (point center : Reg → X)
      (letter : Reg → Cov) (offset : Reg → ℝ) (draw : Reg → X → Cov),
    let chart := fun k => site.chart (owner k)
    let phase := fun k => (collar.affine site.center site.scale (owner k) (letter k) (offset k)).phase
      ∘ (ob.symm : X → M)
    (∀ k ∈ word.support,
      closedBall (center k) (8 * u) ⊆ (chart k).target ∩ (chart k).symm ⁻¹' site.window (owner k) ∧
      point k ∈ closedBall (center k) (4 * u) ∧ ob.symm y ∈ site.window (owner k) ∧
      dist (chart k (ob.symm y)) (point k) ≤ 2 * reach ∧
      ∀ ref ∈ closedBall (center k) (8 * u), ‖draw k ref‖ ≤ value ∧
        ‖letter k - draw k ref‖ ≤ (fee / u) * dist (point k) ref) →
    0 < u ∧ u ≤ 1 ∧ 2 * materialGridRadius n mesh ≤ (collar.radius : ℝ) ∧
    ∀ a ∈ word.support,
    let own := chart a
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let J := fderiv ℝ back z
    let frozen := fun k =>
      let cross := ((chart k) : M → X) ∘ (own.symm : X → M)
      (draw k (cross (point a))).comp (fderiv ℝ cross (point a))
    (∀ x ∈ Z, ob.symm x ∈ own.source ∧ ob.symm x ∈ site.window (owner a) ∧
      back x ∈ closedBall (center a) (8 * u) ∧ dist (back x) (point a) ≤ span * reach) ∧
    ∀ k ∈ word.support,
      ‖frozen k‖ ≤ value * B ∧ ‖(frozen k).comp J‖ ≤ value * B * T ∧
      dist (fderiv ℝ (phase k) z) ((frozen k).comp J) ≤
        historyDriftFee A B T span fee value * (reach / u) := by
  intro span
  obtain ⟨B, bp, crossing⟩ := history_center_pair atlas window closed inside
  obtain ⟨T, tp, observer⟩ := history_observer_reading (Key := Reg) atlas window closed inside
  refine ⟨B, bp, T, tp, ?_⟩
  intro aperture
  obtain ⟨sp, limit, flight⟩ := history_center_span aperture (lt_min ep collar.radius.property) big
  refine ⟨limit, ?_⟩
  intro site same paid small compare h e reach u origins mesh width o m y hit z Z ob seen
    word owner point center letter offset draw chart phase live
  obtain ⟨up, unit, _, narrow, short, wide, _⟩ := flight h site.positive site.small small
  have an : 0 ≤ A := zero_le_one.trans big
  have size : 2 * materialGridRadius n mesh ≤ 2 * (Real.sqrt (n : ℝ) + 1) * reach := by
    unfold materialGridRadius
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left width (by positivity)
  have cap : A * (2 * materialGridRadius n mesh) + 2 * reach ≤ span * reach := by
    refine (add_le_add (mul_le_mul_of_nonneg_left size an) le_rfl).trans_eq ?_
    unfold span historyCenterSpan
    ring
  have diameter : 2 * materialGridRadius n mesh ≤ min ε (collar.radius : ℝ) := by
    have rn : 0 ≤ 2 * materialGridRadius n mesh := by
      exact mul_nonneg (by norm_num) (materialGridRadius_pos n mesh).le
    have hn : 0 ≤ 2 * reach := mul_nonneg (by norm_num)
      (Real.rpow_nonneg site.positive.le _)
    exact (le_mul_of_one_le_left rn big).trans
      ((le_add_of_nonneg_right hn).trans (cap.trans narrow))
  have actual (i : L) : tsupport (site.atlas.part i) ⊆ site.window i := by
    rw [same, paid]
    exact carried i
  have target (x : X) (hx : x ∈ Z) : x ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ (seen hx)
  have placed (a : Reg) (ha : a ∈ word.support) (x : X) (hx : x ∈ Z) :
      ob.symm x ∈ (chart a).source ∧ ob.symm x ∈ site.window (owner a) ∧
      chart a (ob.symm x) ∈ closedBall (center a) (8 * u) ∧
      dist (chart a (ob.symm x)) (point a) ≤ span * reach := by
    obtain ⟨src, inner, visit, close, _⟩ := live a ha
    obtain ⟨valid, belongs, room, _, motion⟩ := (history_center_placement site an compare actual
      origins mesh o m short (diameter.trans (min_le_left _ _))
      cap inner src hit visit close).2.2 x hx (target x hx)
    exact ⟨valid, belongs, room, motion⟩
  refine ⟨up, unit, diameter.trans (min_le_right _ _), ?_⟩
  intro a ha own back J frozen
  refine ⟨placed a ha, ?_⟩
  have centerMem : z ∈ Z := mem_closedBall_self (materialGridRadius_pos n mesh).le
  obtain ⟨_, first, root, moved⟩ := placed a ha z centerMem
  have Jcap := (observer site same paid o (owner a) z (seen centerMem) first).2.2.1
  intro k hk
  obtain ⟨_, second, _, nearby⟩ := placed k hk z centerMem
  obtain ⟨source, inner, _, _, cost⟩ := live k hk
  obtain ⟨ref, travel, bound, drift⟩ := crossing site same paid o (owner a) (owner k)
    A ε (span * reach) u an up (narrow.trans (min_le_left _ _)) wide (compare _ _)
    (center a) (center k) (point a) (point k) z (target z centerMem)
    (live a ha).1 source (live a ha).2.1 inner first second root moved nearby
  obtain ⟨size, changeFee⟩ := cost _ ref
  exact history_frequency_drift (zero_le_one.trans bp) fnn (zero_le_one.trans sp)
    (show 0 ≤ reach from Real.rpow_nonneg site.positive.le _) up unit atlas window collar
    site same paid o (owner a) (owner k) z (point a) (point k) (seen centerMem) second
    (letter k) _ (offset k) Jcap travel bound (drift _ _) size changeFee

theorem twoScale_retained_visibility_at_aperture (par aperture : PhysicalFeedbackParameters n stage)
    {δ A : ℝ} (dp : 0 < δ) (big : 1 ≤ A) :
    ∃ entry : Pos, ∀ site : MixedPhysicalSite Reg L n M, site.amplitude ≤ (entry : ℝ) →
    (∀ (i j : L) (p y : M),
      p ∈ site.window j → p ∈ site.window i → y ∈ (site.chart i).source →
      (site.scale : ℝ) * dist (site.chart i y) (site.chart i p) ≤ δ →
      y ∈ (site.chart j).source ∧
        dist (site.chart j y) (site.chart j p) ≤ A * dist (site.chart i y) (site.chart i p)) →
    let h := site.amplitude
    let e := blockExponent stage
    let halo := ((A + 1) * 2) * h ^ (e / 2 - aperture.β)
    ∀ u : Pos, (u : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 →
    ∀ {levelsL levelsR : ℕ}, 0 < levelsL → 0 < levelsR →
    ∀ (familyL : Fin levelsL → PhysicalBand n M)
      (familyR : Fin levelsR → PhysicalBand n M)
      {BankL : Fin levelsL → Type*} {BankR : Fin levelsR → Type*}
      [∀ t, Fintype (BankL t)] [∀ t, Fintype (BankR t)]
      (slotL : ∀ t, Fin (familyL t).count ↪ BankL t)
      (slotR : ∀ t, Fin (familyR t).count ↪ BankR t),
    let Key := (Σ t, BankL t) ⊕ (Σ t, BankR t)
    let idx := twoScaleRetainedIndex familyL familyR slotL slotR
    let width := twoScaleKeyWidth par h (BankL := BankL) (BankR := BankR)
    ∀ (owner : Key → L) (center point : Key → X) (window : Key → Set X),
    let zone := historyVisibleZone site.chart owner point window halo
    (∀ a, closedBall (center a) (8 * (u : ℝ)) ⊆ window a) →
    ∀ (p : M) (m : (Fin (Fintype.card (PhysicalBand.Label familyL)) ⊕
                    Fin (Fintype.card (PhysicalBand.Label familyR))) →₀ ℤ),
    2 ≤ m.support.card → (∑ i ∈ m.support, |(m i : ℝ)|) ≤ 4 →
    (∀ i ∈ m.support, let a := idx i
      point a ∈ (site.chart (owner a)).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
      p ∈ site.window (owner a) ∧
      ‖site.chart (owner a) p - point a‖ ≤ 2 * h ^ (e / 2 - aperture.β)) →
    let full := m.embDomain idx
    2 ≤ full.support.card ∧ (∑ a ∈ full.support, |(full a : ℝ)|) ≤ 4 ∧
    (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) ∧
    (∀ a ∈ full.support, ∃ i ∈ m.support, idx i = a) ∧
    (∀ i, full (idx i) = m i) := by
  obtain ⟨entry, gate⟩ := history_cluster_collar aperture dp A big
  refine ⟨entry, ?_⟩
  intro site entered compare h e halo u scale levelsL levelsR posL posR familyL familyR
    BankL BankR _ _ slotL slotR Key idx width owner center point window zone inside p m
    multiple mass active full
  obtain ⟨collar, room, identity, _⟩ := gate h site.positive entered
  let reach := 2 * h ^ (e / 2 - aperture.β)
  have fits : A * reach + reach ≤ (u : ℝ) := identity.symm.le.trans (room.trans_eq scale.symm)
  have close (i) (hi : i ∈ m.support) :
      dist (site.chart (owner (idx i)) p) (point (idx i)) ≤ reach := by
    rw [dist_eq_norm]
    exact (active i hi).2.2.2
  have supp : full.support = m.support.map idx := rfl
  have same (i) : full (idx i) = m i := by simp [full]
  have pre (a) (ha : a ∈ full.support) : ∃ i ∈ m.support, idx i = a :=
    Finset.mem_map.mp (supp ▸ ha)
  refine ⟨by rw [supp, Finset.card_map]; exact multiple, ?_, ?_, pre, same⟩
  · rw [supp, Finset.sum_map]
    simpa only [same] using mass
  · intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := pre a ha
    obtain ⟨j, hj, rfl⟩ := pre b hb
    obtain ⟨src, seen, nearby⟩ := history_visible_pair site (zero_le_one.trans big) collar fits
      u.property compare (active i hi).1 (active i hi).2.2.1 (active j hj).2.2.1
      (close i hi) (close j hj) (active j hj).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, src, inside _ seen, nearby.trans_eq identity.symm⟩

end NonCircularObserverAndPencil

/-! ## Section 4: Universal Two-Register Paid Carrier & Simultaneous All-Four-Stages Producer -/

section TwoScaleVisibleCarrier

variable {n k stage levelsL levelsR : ℕ} {M L : Type*} [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (E n) M] [T2Space M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Cov" => StrongDual ℝ X

/-- **Universal Two-Register Two-Schedule Paid Visible Carrier (`twoScale_visible_carrier_paid_of_word`)**:
Supports TWO INDEPENDENT layer counts `(levelsL, levelsR)` sharing ONE `par : PhysicalFeedbackParameters n stage`
(embedded into the common refinement depth `levelsL * levelsR` via `bandWidth_mul_right`/`bandWidth_mul_left`).
Chooses `(request, quote, stable, det, one)` BEFORE `par` and BEFORE `(rates, kernel)`. -/
theorem twoScale_visible_carrier_paid_of_word
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Basis (Fin n) ℝ Cov) (basis : Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (carried : ∀ i, tsupport (atlas.part i) ⊆ win.window i)
    (collar : MaterialPhaseCollar atlas win.window)
    (posL : 0 < levelsL) (posR : 0 < levelsR)
    (J : ℕ) (jp : 1 ≤ J)
    {A ε fee value graph row inverse α feeG : ℝ}
    (big : 1 ≤ A) (ep : 0 < ε) (fnn : 0 ≤ fee) (vn : 0 ≤ value)
    (hg : 1 ≤ graph) (rn : 0 ≤ row) (up : 0 ≤ inverse) (ap : 0 < α) :
    ∃ request : MixedInverseRates, ∃ quote : MaterialGridKernelCosts,
    MaterialGridKernelCosts.rates basis request = request ∧
    ∃ det : ℝ, 1 ≤ det ∧
    ∀ (rates : MixedInverseRates) (kernel : MaterialGridKernelCosts),
    request.PaidBy rates → quote.angles ≤ kernel.angles →
    quote.rowSlope ≤ kernel.rowSlope → quote.hessian ≤ kernel.hessian →
    ∀ (par : PhysicalFeedbackParameters n stage),
    ∃ limit : Pos,
    ∀ base : MixedPhysicalSite Reg L n M, base.atlas = atlas → base.window = win.window →
    base.amplitude ≤ (limit : ℝ) →
    (∀ (i j : L) (p y : M),
      p ∈ base.window j → p ∈ base.window i → y ∈ (base.chart i).source →
      (base.scale : ℝ) * dist (base.chart i y) (base.chart i p) ≤ ε →
      y ∈ (base.chart j).source ∧
        dist (base.chart j y) (base.chart j p) ≤ A * dist (base.chart i y) (base.chart i p)) →
    let h := base.amplitude
    let e := blockExponent stage
    let halo := ((A + 1) * 2) * h ^ (e / 2 - par.β)
    let ref := h ^ (e + 2 * par.β)
    ∀ u : Pos, (u : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 →
    ∀ (familyL : Fin levelsL → PhysicalBand n M)
      (familyR : Fin levelsR → PhysicalBand n M)
      (sL : Fin levelsL → ℝ) (sR : Fin levelsR → ℝ)
      {BankL : Fin levelsL → Type*} {BankR : Fin levelsR → Type*}
      [∀ t, Fintype (BankL t)] [∀ t, Fintype (BankR t)]
      (slotL : ∀ t, Fin (familyL t).count ↪ BankL t)
      (slotR : ∀ t, Fin (familyR t).count ↪ BankR t),
    let Key := (Σ t, BankL t) ⊕ (Σ t, BankR t)
    let idx := twoScaleRetainedIndex familyL familyR slotL slotR
    let width := twoScaleKeyWidth par h (BankL := BankL) (BankR := BankR)
    let U := PhysicalBand.total familyL sL
    let P₀ := relabelToRight (PhysicalBand.total familyR sR)
    ∀ (owner : Key → L) (center point : Key → X) (active : Key → Set X)
      (pencil : Key → Cov → Matrix (Fin n) (Fin n) ℝ) (draw : Key → X → Cov),
    let zone := historyVisibleZone base.chart owner point active halo
    let chart := fun a => base.chart (owner a)
    let frozen := fun a b =>
      let cross := ((chart b) : M → X) ∘ ((chart a).symm : X → M)
      (draw b (cross (point a))).comp (fderiv ℝ cross (point a))
    (∀ a, closedBall (center a) (8 * (u : ℝ)) ⊆ active a) →
    (∀ a, closedBall (center a) (8 * (u : ℝ)) ⊆
      (chart a).target ∩ (chart a).symm ⁻¹' base.window (owner a)) →
    (∀ t j, (familyL t).wavelength j = (bandWidth par levelsL h (t.val + 1)) ^ 2) →
    (∀ t j, (familyR t).wavelength j = (bandWidth par levelsR h (t.val + 1)) ^ 2) →
    (∀ full : Key →₀ ℤ, 2 ≤ full.support.card → (∑ a ∈ full.support, |(full a : ℝ)|) ≤ 4 →
      (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) →
      ∃ a ∈ full.support,
        let coeff := fun b : Key => (full b : ℝ) * (ref / (width b) ^ 2)
        h ^ par.detLoss < |(pencil a (∑ b ∈ full.support, coeff b • frozen a b)).det|) →
    let srcL := fun j => owner (idx (Sum.inl j))
    let srcR := fun j => owner (idx (Sum.inr j))
    let letterL := fun j => draw (idx (Sum.inl j)) (point (idx (Sum.inl j)))
    let letterR := fun j => draw (idx (Sum.inr j)) (point (idx (Sum.inr j)))
    let offsetL := fun j => -(letterL j (point (idx (Sum.inl j))))
    let offsetR := fun j => -(letterR j (point (idx (Sum.inr j))))
    let φ := twoScalePad
      (fun j => (collar.affine base.center base.scale (srcL j) (letterL j) (offsetL j)).phase)
      (fun j => (collar.affine base.center base.scale (srcR j) (letterR j) (offsetR j)).phase) 0
    let tune := twoScalePad (PhysicalBand.wave familyL) (PhysicalBand.wave familyR) 1
    let site := base.withMaterialPhases φ tune
    ∀ (coverU : MixedPrimaryCover site U) (coverP : MixedPrimaryCover site P₀),
    (∀ j, let a := idx (Sum.inl j)
      point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
      (∀ x ∈ (site.chart (coverU.source j)).symm '' coverU.body j,
        x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ width a * (2 / h ^ par.β)) ∧
      ∀ p ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a p‖ ≤ value ∧
        ‖letterL j - draw a p‖ ≤ (fee / (u : ℝ)) * dist (point a) p) →
    (∀ j, let a := idx (Sum.inr j)
      point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
      (∀ x ∈ (site.chart (coverP.source j)).symm '' coverP.body j,
        x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ width a * (2 / h ^ par.β)) ∧
      ∀ p ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a p‖ ≤ value ∧
        ‖letterR j - draw a p‖ ≤ (fee / (u : ℝ)) * dist (point a) p) →
    ∀ {order Q : ℕ}, J ≤ order → J ≤ Q →
    ∀ (N : ∀ a, NormalMeanChart S k base.reference (chart a) base.σ)
      (metric : S ≃L[ℝ] StrongDual ℝ S) (domain : Key → Set X),
    (∀ a, (N a).stress = tensor ∧
      PurchasedNormalRowBounds (N a) metric order (domain a) (128 * (u : ℝ)) row inverse ∧
      closedBall (center a) (8 * (u : ℝ)) ⊆ domain a ∧ domain a ⊆ (N a).domain) →
    (∀ a : Key,
      ∃ old : ((N a).row (point a)).ker ≃ₗᵢ[ℝ] X, ∀ ξ : Cov,
        |(pencil a ξ).det| ≤ graph * |(materialGridCenterMatrix tensor dual basis
          ((N a).row (point a)) old ξ).det|) →
    (∀ o : L, let G := site.G ∘ ((site.chart o).symm : X → M)
      (∀ z ∈ site.obs o, ∀ w : X, α ^ 2 * ‖w‖ ^ 2 ≤ ‖fderiv ℝ G z w‖ ^ 2) ∧
      (∀ j ≤ Q, ∀ z ∈ site.obs o, (Real.sqrt ref) ^ j * ‖iteratedFDeriv ℝ (j + 1) G z‖ ≤ feeG)) →
    ∀ (origins : L → X) (mesh : Pos), (mesh : ℝ) = Real.sqrt (h ^ e) →
    ∀ (o : L) (cell : Fin n → ℤ),
    let z := nativeGridCenter (origins o) mesh cell
    let ball₀ := closedBall z (materialGridRadius n mesh)
    let mask := physicalGridSourceBody site.atlas site.center site.scale origins mesh o cell
    ball₀ ⊆ site.obs o →
    ∀ (l : Reg →₀ ℤ), 2 ≤ l.support.card → (∑ a ∈ l.support, |(l a : ℝ)|) ≤ 4 →
    (∃ y ∈ mask, ∀ j ∈ l.support,
      (∃ a, coverU.primary a = j ∧ (site.chart o).symm y ∈ (site.chart (coverU.source a)).symm '' coverU.body a) ∨
      (∃ a, coverP.primary a = j ∧ (site.chart o).symm y ∈ (site.chart (coverP.source a)).symm '' coverP.body a)) →
    Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis rates kernel J o l z
      (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det)) := by
  let levelsLR := levelsL * levelsR
  have posLR : 0 < levelsLR := Nat.mul_pos posL posR
  obtain ⟨B, bp, T, tp, observePre⟩ := twoScale_observed_letters_prestate (stage := stage)
    atlas win.window win.closed win.inside carried collar (value := value) big ep fnn
  let drift := historyDriftFee A B T (historyCenterSpan n A) fee value
  have cn : 0 ≤ value * B := mul_nonneg vn (zero_le_one.trans bp)
  have kn : 0 ≤ value * B * T := mul_nonneg cn (zero_le_one.trans tp)
  obtain ⟨request, quote, stable, det, one, realizePaid⟩ :=
    history_grid_carrier_paid (k := k) (stage := stage) (levels := levelsLR) tensor dual basis atlas win collar
      J jp graph (value * B) (value * B * T) value row inverse α feeG hg cn kn vn rn up ap
  refine ⟨request, quote, stable, det, one, ?_⟩
  intro rates kernel pay anglePay rowPay hessPay par
  obtain ⟨limObs, observe⟩ := observePre par
  obtain ⟨limVis, visible⟩ := twoScale_retained_visibility (L := L) (M := M) par ep big
  obtain ⟨limReal, realize⟩ := realizePaid rates kernel pay anglePay rowPay hessPay par posLR A drift big
  refine ⟨⟨min limObs (min limVis limReal), lt_min limObs.property (lt_min limVis.property limReal.property)⟩, ?_⟩
  intro base same aligned entered compare h e halo ref u scale
    familyL familyR sL sR BankL BankR _ _ slotL slotR Key idx width U P₀
    owner center point active pencil draw zone chart frozen room fits schedL schedR tests
    srcL srcR letterL letterR offsetL offsetR φ tune site coverU coverP heldL heldR
    order Q high hj N metric domain rows frames mapPrice
    origins mesh wide o cell z ball₀ mask seen l many mass witness
  obtain ⟨y, hy, touch⟩ := witness
  obtain ⟨m, signed, mcard, mmass, touchL, touchR⟩ :
      ∃ m : (Fin (Fintype.card (PhysicalBand.Label familyL)) ⊕
             Fin (Fintype.card (PhysicalBand.Label familyR))) →₀ ℤ,
        m.embDomain (twoScaleRegister _ _) = l ∧ m.support.card = l.support.card ∧
        (∑ a ∈ m.support, |(m a : ℝ)|) ≤ 4 ∧
        (∀ i, Sum.inl i ∈ m.support →
          (site.chart o).symm y ∈ (site.chart (coverU.source i)).symm '' coverU.body i) ∧
        (∀ j, Sum.inr j ∈ m.support →
          (site.chart o).symm y ∈ (site.chart (coverP.source j)).symm '' coverP.body j) :=
    twoScale_restrict_word site U P₀ coverU coverP (fun _ => rfl) (fun _ => rfl) o y l mass touch
  obtain ⟨fullMany, fullMass, fullVis, _, _⟩ := visible site
    (entered.trans ((min_le_right _ _).trans (min_le_left _ _))) compare u scale posL posR
    familyL familyR slotL slotR owner center point active room ((site.chart o).symm y) m
    (many.trans_eq mcard.symm) mmass (by
      rintro (j₁ | j₂) hj
      · have hbody := touchL j₁ hj
        have hloc := (heldL j₁).2.2.1 _ hbody
        exact ⟨(heldL j₁).1, (heldL j₁).2.1, hloc.1, hloc.2⟩
      · have hbody := touchR j₂ hj
        have hloc := (heldR j₂).2.2.1 _ hbody
        exact ⟨(heldR j₂).1, (heldR j₂).2.1, hloc.1, hloc.2⟩)
  obtain ⟨anchor, hAnchor, hDet⟩ := twoScale_fine_pencil par h familyL familyR slotL slotR
    schedL schedR pencil frozen m l signed tune
    (fun i => twoScalePad_inl_read _ _ _ i)
    (fun j => twoScalePad_inr_read _ _ _ j)
    (tests _ fullMany fullMass fullVis)
  let gradeL : Fin (Fintype.card (PhysicalBand.Label familyL)) → ℕ :=
    fun j => ((PhysicalBand.read familyL j).1.val + 1) * levelsR
  let gradeR : Fin (Fintype.card (PhysicalBand.Label familyR)) → ℕ :=
    fun j => ((PhysicalBand.read familyR j).1.val + 1) * levelsL
  let level : Reg → ℕ := twoScalePad gradeL gradeR 0
  have hHighL (j) : gradeL j ≤ levelsLR :=
    Nat.mul_le_mul_right levelsR (PhysicalBand.read familyL j).1.isLt
  have hHighR (j) : gradeR j ≤ levelsLR :=
    (Nat.mul_le_mul_right levelsL (PhysicalBand.read familyR j).1.isLt).trans_eq (Nat.mul_comm _ _)
  have hWidthL (j) : width (idx (Sum.inl j)) = bandWidth par levelsLR h (gradeL j) :=
    (bandWidth_mul_right par posL posR h ((PhysicalBand.read familyL j).1.val + 1)).symm
  have hWidthR (j) : width (idx (Sum.inr j)) = bandWidth par levelsLR h (gradeR j) :=
    (bandWidth_mul_left par posL posR h ((PhysicalBand.read familyR j).1.val + 1)).symm
  let dL : Fin (Fintype.card (PhysicalBand.Label familyL)) → Pos := fun j =>
    ⟨width (idx (Sum.inl j)),
      (hWidthL j).symm ▸ (band_range par posLR base.positive base.small _ (hHighL j)).1⟩
  let dR : Fin (Fintype.card (PhysicalBand.Label familyR)) → Pos := fun j =>
    ⟨width (idx (Sum.inr j)),
      (hWidthR j).symm ▸ (band_range par posLR base.positive base.small _ (hHighR j)).1⟩
  obtain ⟨suppEq, _, _, _⟩ := twoScale_register_support m l signed
  have hWritten (j) (hj : j ∈ m.support) : twoScaleRegister _ _ j ∈ l.support :=
    (suppEq _).mpr ⟨j, hj, rfl⟩
  let ownerPad := twoScalePad srcL srcR o
  let pointPad := twoScalePad (fun j => point (idx (Sum.inl j))) (fun j => point (idx (Sum.inr j))) 0
  let centerPad := twoScalePad (fun j => center (idx (Sum.inl j))) (fun j => center (idx (Sum.inr j))) 0
  let dPad := twoScalePad dL dR mesh
  let letterPad := twoScalePad letterL letterR 0
  let offsetPad := twoScalePad offsetL offsetR 0
  let drawPad := twoScalePad (fun j => draw (idx (Sum.inl j))) (fun j => draw (idx (Sum.inr j))) 0
  have hscale : (u : ℝ) = 33 * base.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128 := scale
  obtain ⟨up, uShort, diam, readings⟩ := observe base same aligned
    (entered.trans (min_le_left _ _)) compare origins mesh wide o cell y hy seen
    l ownerPad pointPad centerPad dPad letterPad offsetPad drawPad (by
      intro b hb
      obtain ⟨j, hj, rfl⟩ := (suppEq b).mp hb
      cases j with
      | inl j₁ =>
        simp only [ownerPad, pointPad, centerPad, dPad, letterPad, drawPad,
          twoScalePad_register, Sum.elim_inl]
        have hbody := touchL j₁ hj
        have hloc := (heldL j₁).2.2.1 _ hbody
        have hband := band_range par posLR base.positive base.small _ (hHighL j₁)
        refine ⟨((hWidthL j₁).symm ▸ hband.2.2.1).trans_eq wide.symm, ?_, ?_, hloc.1, ?_, ?_⟩
        · simpa only [← hscale] using fits (idx (Sum.inl j₁))
        · simpa only [← hscale] using (heldL j₁).2.1
        · rw [dist_eq_norm]; exact hloc.2
        · intro r hr
          simpa only [← hscale] using (heldL j₁).2.2.2 r (by simpa only [← hscale] using hr)
      | inr j₂ =>
        simp only [ownerPad, pointPad, centerPad, dPad, letterPad, drawPad,
          twoScalePad_register, Sum.elim_inr]
        have hbody := touchR j₂ hj
        have hloc := (heldR j₂).2.2.1 _ hbody
        have hband := band_range par posLR base.positive base.small _ (hHighR j₂)
        refine ⟨((hWidthR j₂).symm ▸ hband.2.2.1).trans_eq wide.symm, ?_, ?_, hloc.1, ?_, ?_⟩
        · simpa only [← hscale] using fits (idx (Sum.inr j₂))
        · simpa only [← hscale] using (heldR j₂).2.1
        · rw [dist_eq_norm]; exact hloc.2
        · intro r hr
          simpa only [← hscale] using (heldR j₂).2.2.2 r (by simpa only [← hscale] using hr))
  have uLeOne : (u : ℝ) ≤ 1 := by simpa only [← hscale] using uShort
  have hAnchorMem : twoScaleRegister _ _ anchor ∈ l.support := hWritten anchor hAnchor
  have hAnchorRead := readings (twoScaleRegister _ _ anchor) hAnchorMem
  let aKey := idx anchor
  have hOwnerAnchor : ownerPad (twoScaleRegister _ _ anchor) = owner aKey := by
    cases anchor <;> simp [ownerPad, aKey, srcL, srcR]
  have hPointAnchor : pointPad (twoScaleRegister _ _ anchor) = point aKey := by
    cases anchor <;> simp [pointPad, aKey]
  have hCenterAnchor : centerPad (twoScaleRegister _ _ anchor) = center aKey := by
    cases anchor <;> simp [centerPad, aKey]
  have hAffine : φ = fun b => (collar.affine base.center base.scale
      (ownerPad b) (letterPad b) (offsetPad b)).phase :=
    twoScale_affine_pad base collar srcL letterL offsetL srcR letterR offsetR o
  have hFastest : ref = (bandWidth par levelsLR h levelsLR) ^ 2 := by
    rw [(band_endpoints (h := h) par posLR).2, Real.sq_sqrt (Real.rpow_nonneg base.positive.le _)]
  have hValid := nativeGridPaletteWindow_spec site origins mesh o cell
  have hyBall : y ∈ ball₀ :=
    ball_subset_closedBall (nativeGridPaletteWindow_subset_receiver site origins mesh o cell (hValid.2.2 hy))
  have hLabels : ∀ b ∈ l.support, level b ≤ levelsLR ∧
      tune b = (bandWidth par levelsLR h (level b)) ^ 2 ∧ ref ≤ tune b ∧
      ‖letterPad b‖ ≤ value ∧ ∃ y' ∈ ball₀, (site.chart o).symm y' ∈ win.window (ownerPad b) := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := (suppEq b).mp hb
    cases j with
    | inl j₁ =>
      have hhi := hHighL j₁
      have hwave : tune (Sum.inl j₁.val) = (bandWidth par levelsLR h (gradeL j₁)) ^ 2 := by
        refine (twoScalePad_inl_read _ _ _ j₁).trans ?_
        exact (schedL (PhysicalBand.read familyL j₁).1 (PhysicalBand.read familyL j₁).2).trans
          (congrArg (· ^ 2) (hWidthL j₁))
      have htop := history_wave_ratio par posLR base.positive base.small hhi le_rfl
      have hrefLe : ref ≤ tune (Sum.inl j₁.val) :=
        hFastest.trans_le (((div_le_one htop.1).mp htop.2.2.2).trans_eq hwave.symm)
      have hpt : point (idx (Sum.inl j₁)) ∈ closedBall (center (idx (Sum.inl j₁))) (8 * (u : ℝ)) :=
        closedBall_subset_closedBall (by linarith only [u.property] : 4 * (u : ℝ) ≤ 8 * (u : ℝ))
          (heldL j₁).2.1
      have hlet : ‖letterL j₁‖ ≤ value := (heldL j₁).2.2.2 _ hpt |>.1
      have hvis : (site.chart o).symm y ∈ win.window (srcL j₁) := by
        rw [← aligned]
        exact ((heldL j₁).2.2.1 _ (touchL j₁ hj)).1
      simpa only [level, letterPad, ownerPad, twoScalePad_register, Sum.elim_inl] using
        ⟨hhi, hwave, hrefLe, hlet, y, hyBall, hvis⟩
    | inr j₂ =>
      have hhi := hHighR j₂
      have hwave : tune (Sum.inr j₂.val) = (bandWidth par levelsLR h (gradeR j₂)) ^ 2 := by
        refine (twoScalePad_inr_read _ _ _ j₂).trans ?_
        exact (schedR (PhysicalBand.read familyR j₂).1 (PhysicalBand.read familyR j₂).2).trans
          (congrArg (· ^ 2) (hWidthR j₂))
      have htop := history_wave_ratio par posLR base.positive base.small hhi le_rfl
      have hrefLe : ref ≤ tune (Sum.inr j₂.val) :=
        hFastest.trans_le (((div_le_one htop.1).mp htop.2.2.2).trans_eq hwave.symm)
      have hpt : point (idx (Sum.inr j₂)) ∈ closedBall (center (idx (Sum.inr j₂))) (8 * (u : ℝ)) :=
        closedBall_subset_closedBall (by linarith only [u.property] : 4 * (u : ℝ) ≤ 8 * (u : ℝ))
          (heldR j₂).2.1
      have hlet : ‖letterR j₂‖ ≤ value := (heldR j₂).2.2.2 _ hpt |>.1
      have hvis : (site.chart o).symm y ∈ win.window (srcR j₂) := by
        rw [← aligned]
        exact ((heldR j₂).2.2.1 _ (touchR j₂ hj)).1
      simpa only [level, letterPad, ownerPad, twoScalePad_register, Sum.elim_inr] using
        ⟨hhi, hwave, hrefLe, hlet, y, hyBall, hvis⟩
  have hVisits : ∀ x ∈ ball₀, (site.chart o).symm x ∈ site.window (owner aKey) ∧
      chart aKey ((site.chart o).symm x) ∈ closedBall (center aKey) (8 * (u : ℝ)) ∧
      dist (chart aKey ((site.chart o).symm x)) (point aKey) ≤
        historyCenterSpan n A * h ^ (e / 2 - par.β) := by
    intro x hx
    have hv := hAnchorRead.1 x hx
    dsimp only at hv
    rw [hOwnerAnchor, hCenterAnchor, hPointAnchor] at hv
    have hv1 := hv.2.2.1
    rw [← hscale] at hv1
    exact ⟨hv.2.1, hv1, hv.2.2.2⟩
  let frozenPad : Reg → Cov :=
    twoScalePad (fun j => frozen aKey (idx (Sum.inl j))) (fun j => frozen aKey (idx (Sum.inr j))) 0
  have hMeasured : ∀ b ∈ l.support,
      ‖frozenPad b‖ ≤ value * B ∧
      ‖(frozenPad b).comp (fderiv ℝ (((chart aKey) : M → X) ∘ ((site.chart o).symm : X → M)) z)‖ ≤
        value * B * T ∧
      dist (fderiv ℝ (site.phase o b) z)
        ((frozenPad b).comp (fderiv ℝ (((chart aKey) : M → X) ∘ ((site.chart o).symm : X → M)) z)) ≤
        drift * (h ^ (e / 2 - par.β) / (u : ℝ)) := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := (suppEq b).mp hb
    have hstep := hAnchorRead.2 (twoScaleRegister _ _ j) hb
    dsimp only at hstep
    have hOwnerJ : ownerPad (twoScaleRegister _ _ j) = owner (idx j) := by
      cases j <;> simp [ownerPad, srcL, srcR]
    have hDrawJ : drawPad (twoScaleRegister _ _ j) = draw (idx j) := by
      cases j <;> simp [drawPad]
    have hFrozenEq :
        (drawPad (twoScaleRegister _ _ j)
          (((base.chart (ownerPad (twoScaleRegister _ _ j)) : M → X) ∘
            ((base.chart (ownerPad (twoScaleRegister _ _ anchor))).symm : X → M))
            (pointPad (twoScaleRegister _ _ anchor)))).comp
          (fderiv ℝ (((base.chart (ownerPad (twoScaleRegister _ _ j)) : M → X) ∘
            ((base.chart (ownerPad (twoScaleRegister _ _ anchor))).symm : X → M)))
            (pointPad (twoScaleRegister _ _ anchor))) =
        frozenPad (twoScaleRegister _ _ j) := by
      rw [hOwnerAnchor, hPointAnchor, hOwnerJ, hDrawJ]
      cases j <;> simp [frozenPad, frozen, chart]
    have hPhaseEq :
        site.phase o (twoScaleRegister _ _ j) =
        (collar.affine base.center base.scale
          (ownerPad (twoScaleRegister _ _ j))
          (letterPad (twoScaleRegister _ _ j))
          (offsetPad (twoScaleRegister _ _ j))).phase ∘ ((base.chart o).symm : X → M) := by
      change (φ (twoScaleRegister _ _ j)) ∘ ((base.chart o).symm : X → M) = _
      rw [hAffine]
    rw [hFrozenEq, hOwnerAnchor, ← hscale] at hstep
    rw [hPhaseEq]
    exact hstep
  obtain ⟨old, charge⟩ := frames aKey
  have hDetAt : h ^ par.detLoss < |(pencil aKey (materialSignedReading l ref tune frozenPad)).det| := by
    refine hDet frozenPad ?_
    intro j _
    cases j <;> simp only [frozenPad, twoScalePad_register, Sum.elim_inl, Sum.elim_inr] <;> rfl
  have rad : 0 ≤ materialGridRadius n mesh := by
    unfold materialGridRadius
    have := mesh.property
    positivity
  exact realize base same aligned
    (entered.trans ((min_le_right _ _).trans (min_le_right _ _))) u scale uLeOne
    ownerPad letterPad offsetPad tune φ hAffine
    o (owner aKey) l level z (materialGridRadius n mesh) rad diam seen mass hLabels high hj
    (N aKey) metric (domain aKey) (center aKey) (point aKey)
    (rows aKey).1 (rows aKey).2.1 (rows aKey).2.2.1 (rows aKey).2.2.2
    (by cases anchor with
      | inl j₁ => exact (heldL j₁).2.1
      | inr j₂ => exact (heldR j₂).2.1)
    hVisits (mapPrice o).1 (mapPrice o).2 frozenPad hMeasured old _ hDetAt (charge _)

private theorem twoScale_four_stages_of_word_oracle
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Basis (Fin n) ℝ Cov) (basis : Basis (Fin n) ℝ X)
    (rates : MixedInverseRates) (kernel : MaterialGridKernelCosts)
    (m₀ depth : ℕ)
    (site : MixedPhysicalSite Reg L n M)
    (U P Y Z R : MixedPhysicalWeight Reg n M)
    (coverU : MixedPrimaryCover site U) (coverP : MixedPrimaryCover site P)
    (hY : site.uses Y (site.forcing U U U 0))
    (hZ : site.uses Z (site.forcing U Y U 1))
    (hR : site.uses R (site.forcing U P U 1))
    (origins : L → X) (mesh : Pos) (o : L) (cell : Fin n → ℤ)
    (palU palP : Finset Reg) (exp Δ : ℝ)
    (mkWord : ∀ (l : Reg →₀ ℤ), 2 ≤ l.support.card → (∑ a ∈ l.support, |(l a : ℝ)|) ≤ 4 →
      (∃ y ∈ physicalGridSourceBody site.atlas site.center site.scale origins mesh o cell,
        ∀ j ∈ l.support,
          (∃ a, coverU.primary a = j ∧
            (site.chart o).symm y ∈ (site.chart (coverU.source a)).symm '' coverU.body a) ∨
          (∃ a, coverP.primary a = j ∧
            (site.chart o).symm y ∈ (site.chart (coverP.source a)).symm '' coverP.body a)) →
      Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis rates kernel
        (quarticFeedbackOrder m₀ depth) o l (nativeGridCenter (origins o) mesh cell)
        (materialGridRadius n mesh) exp Δ)) :
    let z := nativeGridCenter (origins o) mesh cell
    let mask := physicalGridSourceBody site.atlas site.center site.scale origins mesh o cell
    (∀ l ∈ selectedReturnWordSet palU 2 mask (site.forcing U U U 0 o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis rates kernel
        (quarticFeedbackSourceOrder m₀ depth 0) o l z (materialGridRadius n mesh) exp Δ)) ∧
    (∀ l ∈ selectedReturnWordSet palU 3 mask (site.forcing U Y U 1 o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis rates kernel
        (quarticFeedbackSourceOrder m₀ depth 1) o l z (materialGridRadius n mesh) exp Δ)) ∧
    (∀ l ∈ selectedReturnWordSet (palU ∪ palP) 3 mask (site.forcing U P U 1 o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis rates kernel
        (quarticFeedbackSourceOrder m₀ depth 1) o l z (materialGridRadius n mesh) exp Δ)) ∧
    (∀ l ∈ selectedReturnWordSet (palU ∪ palP) 4 mask
        (site.forcing U (appendMixedWeight Y P) (appendMixedWeight Z R) 2 o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis rates kernel
        (quarticFeedbackSourceOrder m₀ depth 2) o l z (materialGridRadius n mesh) exp Δ)) := by
  intro z mask
  have hMaskIn : mask ⊆ (site.chart o).target :=
    (nativeGridPaletteWindow_spec site origins mesh o cell).2.2.trans
      (nativeGridPaletteWindow_spec site origins mesh o cell).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hsel hmany
    obtain ⟨y, hy, hmass, htouch⟩ := twoScale_common_primary_point_stage0 site U P coverU coverP
      o palU mask hMaskIn l hsel
    exact Nonempty.map
      (materialGridCarrierSource_lower_order (quarticFeedbackSourceOrder_le m₀ depth 0))
      (mkWord l hmany hmass ⟨y, hy, htouch⟩)
  · intro l hsel hmany
    obtain ⟨y, hy, hmass, htouch⟩ := twoScale_common_primary_point_stage1 site U Y P coverU coverP
      hY o palU mask hMaskIn l hsel
    exact Nonempty.map
      (materialGridCarrierSource_lower_order (quarticFeedbackSourceOrder_le m₀ depth 1))
      (mkWord l hmany hmass ⟨y, hy, htouch⟩)
  · intro l hsel hmany
    obtain ⟨y, hy, hmass, htouch⟩ := twoScale_common_primary_point_cross site U P coverU coverP
      o (palU ∪ palP) mask hMaskIn l hsel
    exact Nonempty.map
      (materialGridCarrierSource_lower_order (quarticFeedbackSourceOrder_le m₀ depth 1))
      (mkWord l hmany hmass ⟨y, hy, htouch⟩)
  · intro l hsel hmany
    obtain ⟨y, hy, hmass, htouch⟩ := twoScale_common_primary_point_stage2_general site U P Y Z R
      coverU coverP hY hZ hR o (palU ∪ palP) mask hMaskIn l hsel
    exact Nonempty.map
      (materialGridCarrierSource_lower_order (quarticFeedbackSourceOrder_le m₀ depth 2))
      (mkWord l hmany hmass ⟨y, hy, htouch⟩)

/-- **All-Four-Stages Simultaneous Two-Register Two-Schedule Carrier Producer (Upgradable `PaidBy` Form)**:
Supports TWO INDEPENDENT layer counts `(levelsL, levelsR)` sharing ONE `par : PhysicalFeedbackParameters n stage`
(such as `levelsL = (refinement_depth stage).choose` and `levelsR = stage2RefinementDepth stage`!).
Produces ONE pre-state `(request, quote, stable, det, one)` BEFORE `par`, and for ANY
`(rates, kernel)` paying `(request, quote)` and ANY `par` (such as `twoTierSampling`),
yields ONE `limit : Pos` simultaneously supplying `MaterialGridCarrierSource` for ALL 4 STAGES
(`0`, `1`, Cross-stage `R`, and Stage `2` `U₄`)! -/
theorem twoScale_visible_carrier_all_four_stages_paid
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Basis (Fin n) ℝ Cov) (basis : Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (carried : ∀ i, tsupport (atlas.part i) ⊆ win.window i)
    (collar : MaterialPhaseCollar atlas win.window)
    (posL : 0 < levelsL) (posR : 0 < levelsR) (m₀ : ℕ)
    {A ε fee value graph row inverse α feeG : ℝ}
    (big : 1 ≤ A) (ep : 0 < ε) (fnn : 0 ≤ fee) (vn : 0 ≤ value)
    (hg : 1 ≤ graph) (rn : 0 ≤ row) (up : 0 ≤ inverse) (ap : 0 < α) :
    let depth := nativeGridFeedbackDepth n stage
    let Jmax := quarticFeedbackOrder m₀ depth
    ∃ request : MixedInverseRates, ∃ quote : MaterialGridKernelCosts,
    MaterialGridKernelCosts.rates basis request = request ∧
    ∃ det : ℝ, 1 ≤ det ∧
    ∀ (rates : MixedInverseRates) (kernel : MaterialGridKernelCosts),
    request.PaidBy rates → quote.angles ≤ kernel.angles →
    quote.rowSlope ≤ kernel.rowSlope → quote.hessian ≤ kernel.hessian →
    ∀ (par : PhysicalFeedbackParameters n stage),
    ∃ limit : Pos,
    ∀ base : MixedPhysicalSite Reg L n M, base.atlas = atlas → base.window = win.window →
    base.amplitude ≤ (limit : ℝ) →
    (∀ (i j : L) (p y : M),
      p ∈ base.window j → p ∈ base.window i → y ∈ (base.chart i).source →
      (base.scale : ℝ) * dist (base.chart i y) (base.chart i p) ≤ ε →
      y ∈ (base.chart j).source ∧
        dist (base.chart j y) (base.chart j p) ≤ A * dist (base.chart i y) (base.chart i p)) →
    let h := base.amplitude
    let e := blockExponent stage
    let halo := ((A + 1) * 2) * h ^ (e / 2 - par.β)
    let ref := h ^ (e + 2 * par.β)
    ∀ u : Pos, (u : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 →
    ∀ (familyL : Fin levelsL → PhysicalBand n M)
      (familyR : Fin levelsR → PhysicalBand n M)
      (sL : Fin levelsL → ℝ) (sR : Fin levelsR → ℝ)
      {BankL : Fin levelsL → Type*} {BankR : Fin levelsR → Type*}
      [∀ t, Fintype (BankL t)] [∀ t, Fintype (BankR t)]
      (slotL : ∀ t, Fin (familyL t).count ↪ BankL t)
      (slotR : ∀ t, Fin (familyR t).count ↪ BankR t),
    let Key := (Σ t, BankL t) ⊕ (Σ t, BankR t)
    let idx := twoScaleRetainedIndex familyL familyR slotL slotR
    let width := twoScaleKeyWidth par h (BankL := BankL) (BankR := BankR)
    let U := PhysicalBand.total familyL sL
    let P₀ := relabelToRight (PhysicalBand.total familyR sR)
    ∀ (owner : Key → L) (center point : Key → X) (active : Key → Set X)
      (pencil : Key → Cov → Matrix (Fin n) (Fin n) ℝ) (draw : Key → X → Cov),
    let zone := historyVisibleZone base.chart owner point active halo
    let chart := fun a => base.chart (owner a)
    let frozen := fun a b =>
      let cross := ((chart b) : M → X) ∘ ((chart a).symm : X → M)
      (draw b (cross (point a))).comp (fderiv ℝ cross (point a))
    (∀ a, closedBall (center a) (8 * (u : ℝ)) ⊆ active a) →
    (∀ a, closedBall (center a) (8 * (u : ℝ)) ⊆
      (chart a).target ∩ (chart a).symm ⁻¹' base.window (owner a)) →
    (∀ t j, (familyL t).wavelength j = (bandWidth par levelsL h (t.val + 1)) ^ 2) →
    (∀ t j, (familyR t).wavelength j = (bandWidth par levelsR h (t.val + 1)) ^ 2) →
    (∀ full : Key →₀ ℤ, 2 ≤ full.support.card → (∑ a ∈ full.support, |(full a : ℝ)|) ≤ 4 →
      (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) →
      ∃ a ∈ full.support,
        let coeff := fun b : Key => (full b : ℝ) * (ref / (width b) ^ 2)
        h ^ par.detLoss < |(pencil a (∑ b ∈ full.support, coeff b • frozen a b)).det|) →
    let srcL := fun j => owner (idx (Sum.inl j))
    let srcR := fun j => owner (idx (Sum.inr j))
    let letterL := fun j => draw (idx (Sum.inl j)) (point (idx (Sum.inl j)))
    let letterR := fun j => draw (idx (Sum.inr j)) (point (idx (Sum.inr j)))
    let offsetL := fun j => -(letterL j (point (idx (Sum.inl j))))
    let offsetR := fun j => -(letterR j (point (idx (Sum.inr j))))
    let φ := twoScalePad
      (fun j => (collar.affine base.center base.scale (srcL j) (letterL j) (offsetL j)).phase)
      (fun j => (collar.affine base.center base.scale (srcR j) (letterR j) (offsetR j)).phase) 0
    let tune := twoScalePad (PhysicalBand.wave familyL) (PhysicalBand.wave familyR) 1
    let site := base.withMaterialPhases φ tune
    ∀ (coverU : MixedPrimaryCover site U) (coverP : MixedPrimaryCover site P₀),
    (∀ j, let a := idx (Sum.inl j)
      point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
      (∀ x ∈ (site.chart (coverU.source j)).symm '' coverU.body j,
        x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ width a * (2 / h ^ par.β)) ∧
      ∀ p ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a p‖ ≤ value ∧
        ‖letterL j - draw a p‖ ≤ (fee / (u : ℝ)) * dist (point a) p) →
    (∀ j, let a := idx (Sum.inr j)
      point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
      (∀ x ∈ (site.chart (coverP.source j)).symm '' coverP.body j,
        x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ width a * (2 / h ^ par.β)) ∧
      ∀ p ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a p‖ ≤ value ∧
        ‖letterR j - draw a p‖ ≤ (fee / (u : ℝ)) * dist (point a) p) →
    ∀ {order Q : ℕ}, Jmax ≤ order → Jmax ≤ Q →
    ∀ (N : ∀ a, NormalMeanChart S k base.reference (chart a) base.σ)
      (metric : S ≃L[ℝ] StrongDual ℝ S) (domain : Key → Set X),
    (∀ a, (N a).stress = tensor ∧
      PurchasedNormalRowBounds (N a) metric order (domain a) (128 * (u : ℝ)) row inverse ∧
      closedBall (center a) (8 * (u : ℝ)) ⊆ domain a ∧ domain a ⊆ (N a).domain) →
    (∀ a : Key,
      ∃ old : ((N a).row (point a)).ker ≃ₗᵢ[ℝ] X, ∀ ξ : Cov,
        |(pencil a ξ).det| ≤ graph * |(materialGridCenterMatrix tensor dual basis
          ((N a).row (point a)) old ξ).det|) →
    (∀ o : L, let G := site.G ∘ ((site.chart o).symm : X → M)
      (∀ z ∈ site.obs o, ∀ w : X, α ^ 2 * ‖w‖ ^ 2 ≤ ‖fderiv ℝ G z w‖ ^ 2) ∧
      (∀ j ≤ Q, ∀ z ∈ site.obs o, (Real.sqrt ref) ^ j * ‖iteratedFDeriv ℝ (j + 1) G z‖ ≤ feeG)) →
    ∀ (c : ℝ) (Y Z R : MixedPhysicalWeight Reg n M),
    let P := scaleMixedWeight P₀ c
    site.uses Y (site.forcing U U U 0) →
    site.uses Z (site.forcing U Y U 1) →
    site.uses R (site.forcing U P U 1) →
    ∀ (origins : L → X) (mesh : Pos), (mesh : ℝ) = Real.sqrt (h ^ e) →
    ∀ (o : L) (cell : Fin n → ℤ),
    let z := nativeGridCenter (origins o) mesh cell
    let ball₀ := closedBall z (materialGridRadius n mesh)
    let mask := physicalGridSourceBody site.atlas site.center site.scale origins mesh o cell
    let winCell := nativeGridPaletteWindow site origins mesh o cell
    let palU := fourierCellPrimaryPalette site U coverU o winCell
    let palP := fourierCellPrimaryPalette site P₀ coverP o winCell
    ball₀ ⊆ site.obs o →
    (∀ l ∈ selectedReturnWordSet palU 2 mask (site.forcing U U U 0 o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis rates kernel
        (quarticFeedbackSourceOrder m₀ depth 0) o l z
        (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) ∧
    (∀ l ∈ selectedReturnWordSet palU 3 mask (site.forcing U Y U 1 o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis rates kernel
        (quarticFeedbackSourceOrder m₀ depth 1) o l z
        (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) ∧
    (∀ l ∈ selectedReturnWordSet (palU ∪ palP) 3 mask (site.forcing U P U 1 o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis rates kernel
        (quarticFeedbackSourceOrder m₀ depth 1) o l z
        (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) ∧
    (∀ l ∈ selectedReturnWordSet (palU ∪ palP) 4 mask
        (site.forcing U (appendMixedWeight Y P) (appendMixedWeight Z R) 2 o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis rates kernel
        (quarticFeedbackSourceOrder m₀ depth 2) o l z
        (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) := by
  intro depth Jmax
  have hJp : 1 ≤ Jmax := by
    unfold Jmax quarticFeedbackOrder
    omega
  obtain ⟨request, quote, stable, det, one, build⟩ :=
    twoScale_visible_carrier_paid_of_word (k := k) (stage := stage)
      (levelsL := levelsL) (levelsR := levelsR)
      tensor dual basis atlas win carried collar posL posR Jmax hJp
      big ep fnn vn hg rn up ap
  refine ⟨request, quote, stable, det, one, ?_⟩
  intro rates kernel pay anglePay rowPay hessPay par
  obtain ⟨limit, realize⟩ := build rates kernel pay anglePay rowPay hessPay par
  refine ⟨limit, ?_⟩
  intro base same aligned entered compare h e halo ref u scale
    familyL familyR sL sR BankL BankR _ _ slotL slotR Key idx width U P₀
    owner center point active pencil draw zone chart frozen room fits schedL schedR tests
    srcL srcR letterL letterR offsetL offsetR φ tune site coverU coverP heldL heldR
    order Q high hj N metric domain rows frames mapPrice
    c Y Z R P hY hZ hR origins mesh wide o cell z ball₀ mask winCell palU palP seen
  exact twoScale_four_stages_of_word_oracle tensor dual basis rates kernel m₀ depth site U P Y Z R
    coverU (scaleMixedWeight_cover coverP c) hY hZ hR origins mesh o cell palU palP
    (e + 2 * par.β) (materialCenterReserve h par.detLoss det)
    (realize base same aligned entered compare u scale
      familyL familyR sL sR slotL slotR owner center point active pencil draw
      room fits schedL schedR tests coverU coverP heldL heldR high hj
      N metric domain rows frames mapPrice origins mesh wide o cell seen)

/-- **Direct `Fin 3`-Indexed All-Four-Stages Two-Register Two-Schedule Carrier Producer**:
Supports TWO INDEPENDENT layer counts `(levelsL, levelsR)` sharing ONE `par : PhysicalFeedbackParameters n stage`.
Directly produces the joint pre-state `(rawRates : Fin 3 → MixedInverseRates,
kernels : Fin 3 → MaterialGridKernelCosts, hstable, det)` with `1 ≤ det` and
`∀ i, MaterialGridKernelCosts.rates basis (rawRates i) = rawRates i` BEFORE `par`,
and for ANY `par` (e.g. `twoTierSampling`), simultaneously supplies `MaterialGridCarrierSource`
for ALL 4 STAGES (`0, 1, R, 2`) on the SAME `site` and SAME `par`! -/
theorem twoScale_visible_carrier_all_four_stages
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Basis (Fin n) ℝ Cov) (basis : Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (carried : ∀ i, tsupport (atlas.part i) ⊆ win.window i)
    (collar : MaterialPhaseCollar atlas win.window)
    (posL : 0 < levelsL) (posR : 0 < levelsR) (m₀ : ℕ)
    {A ε fee value graph row inverse α feeG : ℝ}
    (big : 1 ≤ A) (ep : 0 < ε) (fnn : 0 ≤ fee) (vn : 0 ≤ value)
    (hg : 1 ≤ graph) (rn : 0 ≤ row) (up : 0 ≤ inverse) (ap : 0 < α) :
    let depth := nativeGridFeedbackDepth n stage
    let Jmax := quarticFeedbackOrder m₀ depth
    ∃ rawRates : Fin 3 → MixedInverseRates,
    ∃ kernels : Fin 3 → MaterialGridKernelCosts,
    (∀ i : Fin 3, MaterialGridKernelCosts.rates basis (rawRates i) = rawRates i) ∧
    ∃ det : ℝ, 1 ≤ det ∧
    ∀ (par : PhysicalFeedbackParameters n stage),
    ∃ limit : Pos,
    ∀ base : MixedPhysicalSite Reg L n M, base.atlas = atlas → base.window = win.window →
    base.amplitude ≤ (limit : ℝ) →
    (∀ (i j : L) (p y : M),
      p ∈ base.window j → p ∈ base.window i → y ∈ (base.chart i).source →
      (base.scale : ℝ) * dist (base.chart i y) (base.chart i p) ≤ ε →
      y ∈ (base.chart j).source ∧
        dist (base.chart j y) (base.chart j p) ≤ A * dist (base.chart i y) (base.chart i p)) →
    let h := base.amplitude
    let e := blockExponent stage
    let halo := ((A + 1) * 2) * h ^ (e / 2 - par.β)
    let ref := h ^ (e + 2 * par.β)
    ∀ u : Pos, (u : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 →
    ∀ (familyL : Fin levelsL → PhysicalBand n M)
      (familyR : Fin levelsR → PhysicalBand n M)
      (sL : Fin levelsL → ℝ) (sR : Fin levelsR → ℝ)
      {BankL : Fin levelsL → Type*} {BankR : Fin levelsR → Type*}
      [∀ t, Fintype (BankL t)] [∀ t, Fintype (BankR t)]
      (slotL : ∀ t, Fin (familyL t).count ↪ BankL t)
      (slotR : ∀ t, Fin (familyR t).count ↪ BankR t),
    let Key := (Σ t, BankL t) ⊕ (Σ t, BankR t)
    let idx := twoScaleRetainedIndex familyL familyR slotL slotR
    let width := twoScaleKeyWidth par h (BankL := BankL) (BankR := BankR)
    let U := PhysicalBand.total familyL sL
    let P₀ := relabelToRight (PhysicalBand.total familyR sR)
    ∀ (owner : Key → L) (center point : Key → X) (active : Key → Set X)
      (pencil : Key → Cov → Matrix (Fin n) (Fin n) ℝ) (draw : Key → X → Cov),
    let zone := historyVisibleZone base.chart owner point active halo
    let chart := fun a => base.chart (owner a)
    let frozen := fun a b =>
      let cross := ((chart b) : M → X) ∘ ((chart a).symm : X → M)
      (draw b (cross (point a))).comp (fderiv ℝ cross (point a))
    (∀ a, closedBall (center a) (8 * (u : ℝ)) ⊆ active a) →
    (∀ a, closedBall (center a) (8 * (u : ℝ)) ⊆
      (chart a).target ∩ (chart a).symm ⁻¹' base.window (owner a)) →
    (∀ t j, (familyL t).wavelength j = (bandWidth par levelsL h (t.val + 1)) ^ 2) →
    (∀ t j, (familyR t).wavelength j = (bandWidth par levelsR h (t.val + 1)) ^ 2) →
    (∀ full : Key →₀ ℤ, 2 ≤ full.support.card → (∑ a ∈ full.support, |(full a : ℝ)|) ≤ 4 →
      (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) →
      ∃ a ∈ full.support,
        let coeff := fun b : Key => (full b : ℝ) * (ref / (width b) ^ 2)
        h ^ par.detLoss < |(pencil a (∑ b ∈ full.support, coeff b • frozen a b)).det|) →
    let srcL := fun j => owner (idx (Sum.inl j))
    let srcR := fun j => owner (idx (Sum.inr j))
    let letterL := fun j => draw (idx (Sum.inl j)) (point (idx (Sum.inl j)))
    let letterR := fun j => draw (idx (Sum.inr j)) (point (idx (Sum.inr j)))
    let offsetL := fun j => -(letterL j (point (idx (Sum.inl j))))
    let offsetR := fun j => -(letterR j (point (idx (Sum.inr j))))
    let φ := twoScalePad
      (fun j => (collar.affine base.center base.scale (srcL j) (letterL j) (offsetL j)).phase)
      (fun j => (collar.affine base.center base.scale (srcR j) (letterR j) (offsetR j)).phase) 0
    let tune := twoScalePad (PhysicalBand.wave familyL) (PhysicalBand.wave familyR) 1
    let site := base.withMaterialPhases φ tune
    ∀ (coverU : MixedPrimaryCover site U) (coverP : MixedPrimaryCover site P₀),
    (∀ j, let a := idx (Sum.inl j)
      point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
      (∀ x ∈ (site.chart (coverU.source j)).symm '' coverU.body j,
        x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ width a * (2 / h ^ par.β)) ∧
      ∀ p ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a p‖ ≤ value ∧
        ‖letterL j - draw a p‖ ≤ (fee / (u : ℝ)) * dist (point a) p) →
    (∀ j, let a := idx (Sum.inr j)
      point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
      (∀ x ∈ (site.chart (coverP.source j)).symm '' coverP.body j,
        x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ width a * (2 / h ^ par.β)) ∧
      ∀ p ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a p‖ ≤ value ∧
        ‖letterR j - draw a p‖ ≤ (fee / (u : ℝ)) * dist (point a) p) →
    ∀ {order Q : ℕ}, Jmax ≤ order → Jmax ≤ Q →
    ∀ (N : ∀ a, NormalMeanChart S k base.reference (chart a) base.σ)
      (metric : S ≃L[ℝ] StrongDual ℝ S) (domain : Key → Set X),
    (∀ a, (N a).stress = tensor ∧
      PurchasedNormalRowBounds (N a) metric order (domain a) (128 * (u : ℝ)) row inverse ∧
      closedBall (center a) (8 * (u : ℝ)) ⊆ domain a ∧ domain a ⊆ (N a).domain) →
    (∀ a : Key,
      ∃ old : ((N a).row (point a)).ker ≃ₗᵢ[ℝ] X, ∀ ξ : Cov,
        |(pencil a ξ).det| ≤ graph * |(materialGridCenterMatrix tensor dual basis
          ((N a).row (point a)) old ξ).det|) →
    (∀ o : L, let G := site.G ∘ ((site.chart o).symm : X → M)
      (∀ z ∈ site.obs o, ∀ w : X, α ^ 2 * ‖w‖ ^ 2 ≤ ‖fderiv ℝ G z w‖ ^ 2) ∧
      (∀ j ≤ Q, ∀ z ∈ site.obs o, (Real.sqrt ref) ^ j * ‖iteratedFDeriv ℝ (j + 1) G z‖ ≤ feeG)) →
    ∀ (c : ℝ) (Y Z R : MixedPhysicalWeight Reg n M),
    let P := scaleMixedWeight P₀ c
    site.uses Y (site.forcing U U U 0) →
    site.uses Z (site.forcing U Y U 1) →
    site.uses R (site.forcing U P U 1) →
    ∀ (origins : L → X) (mesh : Pos), (mesh : ℝ) = Real.sqrt (h ^ e) →
    ∀ (o : L) (cell : Fin n → ℤ),
    let z := nativeGridCenter (origins o) mesh cell
    let ball₀ := closedBall z (materialGridRadius n mesh)
    let mask := physicalGridSourceBody site.atlas site.center site.scale origins mesh o cell
    let winCell := nativeGridPaletteWindow site origins mesh o cell
    let palU := fourierCellPrimaryPalette site U coverU o winCell
    let palP := fourierCellPrimaryPalette site P₀ coverP o winCell
    ball₀ ⊆ site.obs o →
    (∀ l ∈ selectedReturnWordSet palU 2 mask (site.forcing U U U 0 o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 0) (kernels 0)
        (quarticFeedbackSourceOrder m₀ depth 0) o l z
        (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) ∧
    (∀ l ∈ selectedReturnWordSet palU 3 mask (site.forcing U Y U 1 o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 1) (kernels 1)
        (quarticFeedbackSourceOrder m₀ depth 1) o l z
        (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) ∧
    (∀ l ∈ selectedReturnWordSet (palU ∪ palP) 3 mask (site.forcing U P U 1 o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 1) (kernels 1)
        (quarticFeedbackSourceOrder m₀ depth 1) o l z
        (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) ∧
    (∀ l ∈ selectedReturnWordSet (palU ∪ palP) 4 mask
        (site.forcing U (appendMixedWeight Y P) (appendMixedWeight Z R) 2 o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 2) (kernels 2)
        (quarticFeedbackSourceOrder m₀ depth 2) o l z
        (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) := by
  obtain ⟨request, quote, stable, det, one, build⟩ :=
    twoScale_visible_carrier_all_four_stages_paid (k := k) (stage := stage)
      (levelsL := levelsL) (levelsR := levelsR)
      tensor dual basis atlas win carried collar posL posR m₀
      big ep fnn vn hg rn up ap
  refine ⟨fun _ => request, fun _ => quote, fun _ => stable, det, one, ?_⟩
  intro par
  exact build request quote (mixedInverseRates_paidBy_refl request) le_rfl le_rfl le_rfl par

/-- Read the same joint determinant on a wider paid mesh without changing any wave. -/
theorem twoScale_visible_carrier_paid_at_aperture
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Basis (Fin n) ℝ Cov) (basis : Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (carried : ∀ i, tsupport (atlas.part i) ⊆ win.window i)
    (collar : MaterialPhaseCollar atlas win.window)
    (posL : 0 < levelsL) (posR : 0 < levelsR)
    (J : ℕ) (jp : 1 ≤ J)
    {A ε fee value graph row inverse α feeG : ℝ}
    (big : 1 ≤ A) (ep : 0 < ε) (fnn : 0 ≤ fee) (vn : 0 ≤ value)
    (hg : 1 ≤ graph) (rn : 0 ≤ row) (up : 0 ≤ inverse) (ap : 0 < α) :
    ∃ request : MixedInverseRates, ∃ quote : MaterialGridKernelCosts,
    MaterialGridKernelCosts.rates basis request = request ∧
    ∃ det : ℝ, 1 ≤ det ∧
    ∀ (rates : MixedInverseRates) (kernel : MaterialGridKernelCosts),
    request.PaidBy rates → quote.angles ≤ kernel.angles →
    quote.rowSlope ≤ kernel.rowSlope → quote.hessian ≤ kernel.hessian →
    ∀ (par aperture : PhysicalFeedbackParameters n stage),
    par.β ≤ aperture.β → aperture.detLoss = par.detLoss →
    ∃ limit : Pos,
    ∀ base : MixedPhysicalSite Reg L n M, base.atlas = atlas → base.window = win.window →
    base.amplitude ≤ (limit : ℝ) →
    (∀ (i j : L) (p y : M),
      p ∈ base.window j → p ∈ base.window i → y ∈ (base.chart i).source →
      (base.scale : ℝ) * dist (base.chart i y) (base.chart i p) ≤ ε →
      y ∈ (base.chart j).source ∧
        dist (base.chart j y) (base.chart j p) ≤ A * dist (base.chart i y) (base.chart i p)) →
    let h := base.amplitude
    let e := blockExponent stage
    let halo := ((A + 1) * 2) * h ^ (e / 2 - aperture.β)
    let ref := h ^ (e + 2 * par.β)
    ∀ u : Pos, (u : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 →
    ∀ (familyL : Fin levelsL → PhysicalBand n M)
      (familyR : Fin levelsR → PhysicalBand n M)
      (sL : Fin levelsL → ℝ) (sR : Fin levelsR → ℝ)
      {BankL : Fin levelsL → Type*} {BankR : Fin levelsR → Type*}
      [∀ t, Fintype (BankL t)] [∀ t, Fintype (BankR t)]
      (slotL : ∀ t, Fin (familyL t).count ↪ BankL t)
      (slotR : ∀ t, Fin (familyR t).count ↪ BankR t),
    let Key := (Σ t, BankL t) ⊕ (Σ t, BankR t)
    let idx := twoScaleRetainedIndex familyL familyR slotL slotR
    let width := twoScaleKeyWidth par h (BankL := BankL) (BankR := BankR)
    let U := PhysicalBand.total familyL sL
    let P₀ := relabelToRight (PhysicalBand.total familyR sR)
    ∀ (owner : Key → L) (center point : Key → X) (active : Key → Set X)
      (pencil : Key → Cov → Matrix (Fin n) (Fin n) ℝ) (draw : Key → X → Cov),
    let zone := historyVisibleZone base.chart owner point active halo
    let chart := fun a => base.chart (owner a)
    let frozen := fun a b =>
      let cross := ((chart b) : M → X) ∘ ((chart a).symm : X → M)
      (draw b (cross (point a))).comp (fderiv ℝ cross (point a))
    (∀ a, closedBall (center a) (8 * (u : ℝ)) ⊆ active a) →
    (∀ a, closedBall (center a) (8 * (u : ℝ)) ⊆
      (chart a).target ∩ (chart a).symm ⁻¹' base.window (owner a)) →
    (∀ t j, (familyL t).wavelength j = (bandWidth par levelsL h (t.val + 1)) ^ 2) →
    (∀ t j, (familyR t).wavelength j = (bandWidth par levelsR h (t.val + 1)) ^ 2) →
    (∀ full : Key →₀ ℤ, 2 ≤ full.support.card → (∑ a ∈ full.support, |(full a : ℝ)|) ≤ 4 →
      (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) →
      ∃ a ∈ full.support,
        let coeff := fun b : Key => (full b : ℝ) * (ref / (width b) ^ 2)
        h ^ par.detLoss < |(pencil a (∑ b ∈ full.support, coeff b • frozen a b)).det|) →
    let srcL := fun j => owner (idx (Sum.inl j))
    let srcR := fun j => owner (idx (Sum.inr j))
    let letterL := fun j => draw (idx (Sum.inl j)) (point (idx (Sum.inl j)))
    let letterR := fun j => draw (idx (Sum.inr j)) (point (idx (Sum.inr j)))
    let offsetL := fun j => -(letterL j (point (idx (Sum.inl j))))
    let offsetR := fun j => -(letterR j (point (idx (Sum.inr j))))
    let φ := twoScalePad
      (fun j => (collar.affine base.center base.scale (srcL j) (letterL j) (offsetL j)).phase)
      (fun j => (collar.affine base.center base.scale (srcR j) (letterR j) (offsetR j)).phase) 0
    let tune := twoScalePad (PhysicalBand.wave familyL) (PhysicalBand.wave familyR) 1
    let site := base.withMaterialPhases φ tune
    ∀ (coverU : MixedPrimaryCover site U) (coverP : MixedPrimaryCover site P₀),
    (∀ j, let a := idx (Sum.inl j)
      point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
      (∀ x ∈ (site.chart (coverU.source j)).symm '' coverU.body j,
        x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ 2 * h ^ (e / 2 - aperture.β)) ∧
      ∀ p ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a p‖ ≤ value ∧
        ‖letterL j - draw a p‖ ≤ (fee / (u : ℝ)) * dist (point a) p) →
    (∀ j, let a := idx (Sum.inr j)
      point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
      (∀ x ∈ (site.chart (coverP.source j)).symm '' coverP.body j,
        x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ 2 * h ^ (e / 2 - aperture.β)) ∧
      ∀ p ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a p‖ ≤ value ∧
        ‖letterR j - draw a p‖ ≤ (fee / (u : ℝ)) * dist (point a) p) →
    ∀ {order Q : ℕ}, J ≤ order → J ≤ Q →
    ∀ (N : ∀ a, NormalMeanChart S k base.reference (chart a) base.σ)
      (metric : S ≃L[ℝ] StrongDual ℝ S) (domain : Key → Set X),
    (∀ a, (N a).stress = tensor ∧
      PurchasedNormalRowBounds (N a) metric order (domain a) (128 * (u : ℝ)) row inverse ∧
      closedBall (center a) (8 * (u : ℝ)) ⊆ domain a ∧ domain a ⊆ (N a).domain) →
    (∀ a : Key,
      ∃ old : ((N a).row (point a)).ker ≃ₗᵢ[ℝ] X, ∀ ξ : Cov,
        |(pencil a ξ).det| ≤ graph * |(materialGridCenterMatrix tensor dual basis
          ((N a).row (point a)) old ξ).det|) →
    (∀ o : L, let G := site.G ∘ ((site.chart o).symm : X → M)
      (∀ z ∈ site.obs o, ∀ w : X, α ^ 2 * ‖w‖ ^ 2 ≤ ‖fderiv ℝ G z w‖ ^ 2) ∧
      (∀ j ≤ Q, ∀ z ∈ site.obs o, (Real.sqrt ref) ^ j * ‖iteratedFDeriv ℝ (j + 1) G z‖ ≤ feeG)) →
    ∀ (origins : L → X) (mesh : Pos), (mesh : ℝ) ≤ h ^ (e / 2 - aperture.β) →
    ∀ (o : L) (cell : Fin n → ℤ),
    let z := nativeGridCenter (origins o) mesh cell
    let ball₀ := closedBall z (materialGridRadius n mesh)
    let mask := physicalGridSourceBody site.atlas site.center site.scale origins mesh o cell
    ball₀ ⊆ site.obs o →
    ∀ (l : Reg →₀ ℤ), 2 ≤ l.support.card → (∑ a ∈ l.support, |(l a : ℝ)|) ≤ 4 →
    (∃ y ∈ mask, ∀ j ∈ l.support,
      (∃ a, coverU.primary a = j ∧ (site.chart o).symm y ∈ (site.chart (coverU.source a)).symm '' coverU.body a) ∨
      (∃ a, coverP.primary a = j ∧ (site.chart o).symm y ∈ (site.chart (coverP.source a)).symm '' coverP.body a)) →
    Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis rates kernel J o l z
      (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det)) := by
  let levelsLR := levelsL * levelsR
  have posLR : 0 < levelsLR := Nat.mul_pos posL posR
  obtain ⟨B, bp, T, tp, observePre⟩ := twoScale_observed_letters_at_aperture (stage := stage)
    atlas win.window win.closed win.inside carried collar (value := value) big ep fnn
  let drift := historyDriftFee A B T (historyCenterSpan n A) fee value
  have cn : 0 ≤ value * B := mul_nonneg vn (zero_le_one.trans bp)
  have kn : 0 ≤ value * B * T := mul_nonneg cn (zero_le_one.trans tp)
  obtain ⟨request, quote, stable, det, one, realizePaid⟩ :=
    history_grid_carrier_paid_at_aperture (k := k) (stage := stage) (levels := levelsLR) tensor dual basis atlas win collar
      J jp graph (value * B) (value * B * T) value row inverse α feeG hg cn kn vn rn up ap
  refine ⟨request, quote, stable, det, one, ?_⟩
  intro rates kernel pay anglePay rowPay hessPay par aperture pitch sameFloor
  obtain ⟨limObs, observe⟩ := observePre aperture
  obtain ⟨limVis, visible⟩ := twoScale_retained_visibility_at_aperture (L := L) (M := M) par aperture ep big
  obtain ⟨limReal, realize⟩ := realizePaid rates kernel pay anglePay rowPay hessPay par aperture pitch sameFloor posLR A drift big
  refine ⟨⟨min limObs (min limVis limReal), lt_min limObs.property (lt_min limVis.property limReal.property)⟩, ?_⟩
  intro base same aligned entered compare h e halo ref u scale
    familyL familyR sL sR BankL BankR _ _ slotL slotR Key idx width U P₀
    owner center point active pencil draw zone chart frozen room fits schedL schedR tests
    srcL srcR letterL letterR offsetL offsetR φ tune site coverU coverP heldL heldR
    order Q high hj N metric domain rows frames mapPrice
    origins mesh wide o cell z ball₀ mask seen l many mass witness
  obtain ⟨y, hy, touch⟩ := witness
  obtain ⟨m, signed, mcard, mmass, touchL, touchR⟩ :
      ∃ m : (Fin (Fintype.card (PhysicalBand.Label familyL)) ⊕
             Fin (Fintype.card (PhysicalBand.Label familyR))) →₀ ℤ,
        m.embDomain (twoScaleRegister _ _) = l ∧ m.support.card = l.support.card ∧
        (∑ a ∈ m.support, |(m a : ℝ)|) ≤ 4 ∧
        (∀ i, Sum.inl i ∈ m.support →
          (site.chart o).symm y ∈ (site.chart (coverU.source i)).symm '' coverU.body i) ∧
        (∀ j, Sum.inr j ∈ m.support →
          (site.chart o).symm y ∈ (site.chart (coverP.source j)).symm '' coverP.body j) :=
    twoScale_restrict_word site U P₀ coverU coverP (fun _ => rfl) (fun _ => rfl) o y l mass touch
  obtain ⟨fullMany, fullMass, fullVis, _, _⟩ := visible site
    (entered.trans ((min_le_right _ _).trans (min_le_left _ _))) compare u scale posL posR
    familyL familyR slotL slotR owner center point active room ((site.chart o).symm y) m
    (many.trans_eq mcard.symm) mmass (by
      rintro (j₁ | j₂) hj
      · have hbody := touchL j₁ hj
        have hloc := (heldL j₁).2.2.1 _ hbody
        exact ⟨(heldL j₁).1, (heldL j₁).2.1, hloc.1, hloc.2⟩
      · have hbody := touchR j₂ hj
        have hloc := (heldR j₂).2.2.1 _ hbody
        exact ⟨(heldR j₂).1, (heldR j₂).2.1, hloc.1, hloc.2⟩)
  obtain ⟨anchor, hAnchor, hDet⟩ := twoScale_fine_pencil par h familyL familyR slotL slotR
    schedL schedR pencil frozen m l signed tune
    (fun i => twoScalePad_inl_read _ _ _ i)
    (fun j => twoScalePad_inr_read _ _ _ j)
    (tests _ fullMany fullMass fullVis)
  let gradeL : Fin (Fintype.card (PhysicalBand.Label familyL)) → ℕ :=
    fun j => ((PhysicalBand.read familyL j).1.val + 1) * levelsR
  let gradeR : Fin (Fintype.card (PhysicalBand.Label familyR)) → ℕ :=
    fun j => ((PhysicalBand.read familyR j).1.val + 1) * levelsL
  let level : Reg → ℕ := twoScalePad gradeL gradeR 0
  have hHighL (j) : gradeL j ≤ levelsLR :=
    Nat.mul_le_mul_right levelsR (PhysicalBand.read familyL j).1.isLt
  have hHighR (j) : gradeR j ≤ levelsLR :=
    (Nat.mul_le_mul_right levelsL (PhysicalBand.read familyR j).1.isLt).trans_eq (Nat.mul_comm _ _)
  have hWidthL (j) : width (idx (Sum.inl j)) = bandWidth par levelsLR h (gradeL j) :=
    (bandWidth_mul_right par posL posR h ((PhysicalBand.read familyL j).1.val + 1)).symm
  have hWidthR (j) : width (idx (Sum.inr j)) = bandWidth par levelsLR h (gradeR j) :=
    (bandWidth_mul_left par posL posR h ((PhysicalBand.read familyR j).1.val + 1)).symm
  obtain ⟨suppEq, _, _, _⟩ := twoScale_register_support m l signed
  have hWritten (j) (hj : j ∈ m.support) : twoScaleRegister _ _ j ∈ l.support :=
    (suppEq _).mpr ⟨j, hj, rfl⟩
  let ownerPad := twoScalePad srcL srcR o
  let pointPad := twoScalePad (fun j => point (idx (Sum.inl j))) (fun j => point (idx (Sum.inr j))) 0
  let centerPad := twoScalePad (fun j => center (idx (Sum.inl j))) (fun j => center (idx (Sum.inr j))) 0
  let letterPad := twoScalePad letterL letterR 0
  let offsetPad := twoScalePad offsetL offsetR 0
  let drawPad := twoScalePad (fun j => draw (idx (Sum.inl j))) (fun j => draw (idx (Sum.inr j))) 0
  have hscale : (u : ℝ) = 33 * base.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128 := scale
  obtain ⟨up, uShort, diam, readings⟩ := observe base same aligned
    (entered.trans (min_le_left _ _)) compare origins mesh wide o cell y hy seen
    l ownerPad pointPad centerPad letterPad offsetPad drawPad (by
      intro b hb
      obtain ⟨j, hj, rfl⟩ := (suppEq b).mp hb
      cases j with
      | inl j₁ =>
        simp only [ownerPad, pointPad, centerPad, letterPad, drawPad,
          twoScalePad_register, Sum.elim_inl]
        have hbody := touchL j₁ hj
        have hloc := (heldL j₁).2.2.1 _ hbody
        refine ⟨?_, ?_, hloc.1, ?_, ?_⟩
        · simpa only [← hscale] using fits (idx (Sum.inl j₁))
        · simpa only [← hscale] using (heldL j₁).2.1
        · rw [dist_eq_norm]; exact hloc.2
        · intro r hr
          simpa only [← hscale] using (heldL j₁).2.2.2 r (by simpa only [← hscale] using hr)
      | inr j₂ =>
        simp only [ownerPad, pointPad, centerPad, letterPad, drawPad,
          twoScalePad_register, Sum.elim_inr]
        have hbody := touchR j₂ hj
        have hloc := (heldR j₂).2.2.1 _ hbody
        refine ⟨?_, ?_, hloc.1, ?_, ?_⟩
        · simpa only [← hscale] using fits (idx (Sum.inr j₂))
        · simpa only [← hscale] using (heldR j₂).2.1
        · rw [dist_eq_norm]; exact hloc.2
        · intro r hr
          simpa only [← hscale] using (heldR j₂).2.2.2 r (by simpa only [← hscale] using hr))
  have uLeOne : (u : ℝ) ≤ 1 := by simpa only [← hscale] using uShort
  have hAnchorMem : twoScaleRegister _ _ anchor ∈ l.support := hWritten anchor hAnchor
  have hAnchorRead := readings (twoScaleRegister _ _ anchor) hAnchorMem
  let aKey := idx anchor
  have hOwnerAnchor : ownerPad (twoScaleRegister _ _ anchor) = owner aKey := by
    cases anchor <;> simp [ownerPad, aKey, srcL, srcR]
  have hPointAnchor : pointPad (twoScaleRegister _ _ anchor) = point aKey := by
    cases anchor <;> simp [pointPad, aKey]
  have hCenterAnchor : centerPad (twoScaleRegister _ _ anchor) = center aKey := by
    cases anchor <;> simp [centerPad, aKey]
  have hAffine : φ = fun b => (collar.affine base.center base.scale
      (ownerPad b) (letterPad b) (offsetPad b)).phase :=
    twoScale_affine_pad base collar srcL letterL offsetL srcR letterR offsetR o
  have hFastest : ref = (bandWidth par levelsLR h levelsLR) ^ 2 := by
    rw [(band_endpoints (h := h) par posLR).2, Real.sq_sqrt (Real.rpow_nonneg base.positive.le _)]
  have hValid := nativeGridPaletteWindow_spec site origins mesh o cell
  have hyBall : y ∈ ball₀ :=
    ball_subset_closedBall (nativeGridPaletteWindow_subset_receiver site origins mesh o cell (hValid.2.2 hy))
  have hLabels : ∀ b ∈ l.support, level b ≤ levelsLR ∧
      tune b = (bandWidth par levelsLR h (level b)) ^ 2 ∧ ref ≤ tune b ∧
      ‖letterPad b‖ ≤ value ∧ ∃ y' ∈ ball₀, (site.chart o).symm y' ∈ win.window (ownerPad b) := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := (suppEq b).mp hb
    cases j with
    | inl j₁ =>
      have hhi := hHighL j₁
      have hwave : tune (Sum.inl j₁.val) = (bandWidth par levelsLR h (gradeL j₁)) ^ 2 := by
        refine (twoScalePad_inl_read _ _ _ j₁).trans ?_
        exact (schedL (PhysicalBand.read familyL j₁).1 (PhysicalBand.read familyL j₁).2).trans
          (congrArg (· ^ 2) (hWidthL j₁))
      have htop := history_wave_ratio par posLR base.positive base.small hhi le_rfl
      have hrefLe : ref ≤ tune (Sum.inl j₁.val) :=
        hFastest.trans_le (((div_le_one htop.1).mp htop.2.2.2).trans_eq hwave.symm)
      have hpt : point (idx (Sum.inl j₁)) ∈ closedBall (center (idx (Sum.inl j₁))) (8 * (u : ℝ)) :=
        closedBall_subset_closedBall (by linarith only [u.property] : 4 * (u : ℝ) ≤ 8 * (u : ℝ))
          (heldL j₁).2.1
      have hlet : ‖letterL j₁‖ ≤ value := (heldL j₁).2.2.2 _ hpt |>.1
      have hvis : (site.chart o).symm y ∈ win.window (srcL j₁) := by
        rw [← aligned]
        exact ((heldL j₁).2.2.1 _ (touchL j₁ hj)).1
      simpa only [level, letterPad, ownerPad, twoScalePad_register, Sum.elim_inl] using
        ⟨hhi, hwave, hrefLe, hlet, y, hyBall, hvis⟩
    | inr j₂ =>
      have hhi := hHighR j₂
      have hwave : tune (Sum.inr j₂.val) = (bandWidth par levelsLR h (gradeR j₂)) ^ 2 := by
        refine (twoScalePad_inr_read _ _ _ j₂).trans ?_
        exact (schedR (PhysicalBand.read familyR j₂).1 (PhysicalBand.read familyR j₂).2).trans
          (congrArg (· ^ 2) (hWidthR j₂))
      have htop := history_wave_ratio par posLR base.positive base.small hhi le_rfl
      have hrefLe : ref ≤ tune (Sum.inr j₂.val) :=
        hFastest.trans_le (((div_le_one htop.1).mp htop.2.2.2).trans_eq hwave.symm)
      have hpt : point (idx (Sum.inr j₂)) ∈ closedBall (center (idx (Sum.inr j₂))) (8 * (u : ℝ)) :=
        closedBall_subset_closedBall (by linarith only [u.property] : 4 * (u : ℝ) ≤ 8 * (u : ℝ))
          (heldR j₂).2.1
      have hlet : ‖letterR j₂‖ ≤ value := (heldR j₂).2.2.2 _ hpt |>.1
      have hvis : (site.chart o).symm y ∈ win.window (srcR j₂) := by
        rw [← aligned]
        exact ((heldR j₂).2.2.1 _ (touchR j₂ hj)).1
      simpa only [level, letterPad, ownerPad, twoScalePad_register, Sum.elim_inr] using
        ⟨hhi, hwave, hrefLe, hlet, y, hyBall, hvis⟩
  have hVisits : ∀ x ∈ ball₀, (site.chart o).symm x ∈ site.window (owner aKey) ∧
      chart aKey ((site.chart o).symm x) ∈ closedBall (center aKey) (8 * (u : ℝ)) ∧
      dist (chart aKey ((site.chart o).symm x)) (point aKey) ≤
        historyCenterSpan n A * h ^ (e / 2 - aperture.β) := by
    intro x hx
    have hv := hAnchorRead.1 x hx
    dsimp only at hv
    rw [hOwnerAnchor, hCenterAnchor, hPointAnchor] at hv
    have hv1 := hv.2.2.1
    rw [← hscale] at hv1
    exact ⟨hv.2.1, hv1, hv.2.2.2⟩
  let frozenPad : Reg → Cov :=
    twoScalePad (fun j => frozen aKey (idx (Sum.inl j))) (fun j => frozen aKey (idx (Sum.inr j))) 0
  have hMeasured : ∀ b ∈ l.support,
      ‖frozenPad b‖ ≤ value * B ∧
      ‖(frozenPad b).comp (fderiv ℝ (((chart aKey) : M → X) ∘ ((site.chart o).symm : X → M)) z)‖ ≤
        value * B * T ∧
      dist (fderiv ℝ (site.phase o b) z)
        ((frozenPad b).comp (fderiv ℝ (((chart aKey) : M → X) ∘ ((site.chart o).symm : X → M)) z)) ≤
        drift * (h ^ (e / 2 - aperture.β) / (u : ℝ)) := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := (suppEq b).mp hb
    have hstep := hAnchorRead.2 (twoScaleRegister _ _ j) hb
    dsimp only at hstep
    have hOwnerJ : ownerPad (twoScaleRegister _ _ j) = owner (idx j) := by
      cases j <;> simp [ownerPad, srcL, srcR]
    have hDrawJ : drawPad (twoScaleRegister _ _ j) = draw (idx j) := by
      cases j <;> simp [drawPad]
    have hFrozenEq :
        (drawPad (twoScaleRegister _ _ j)
          (((base.chart (ownerPad (twoScaleRegister _ _ j)) : M → X) ∘
            ((base.chart (ownerPad (twoScaleRegister _ _ anchor))).symm : X → M))
            (pointPad (twoScaleRegister _ _ anchor)))).comp
          (fderiv ℝ (((base.chart (ownerPad (twoScaleRegister _ _ j)) : M → X) ∘
            ((base.chart (ownerPad (twoScaleRegister _ _ anchor))).symm : X → M)))
            (pointPad (twoScaleRegister _ _ anchor))) =
        frozenPad (twoScaleRegister _ _ j) := by
      rw [hOwnerAnchor, hPointAnchor, hOwnerJ, hDrawJ]
      cases j <;> simp [frozenPad, frozen, chart]
    have hPhaseEq :
        site.phase o (twoScaleRegister _ _ j) =
        (collar.affine base.center base.scale
          (ownerPad (twoScaleRegister _ _ j))
          (letterPad (twoScaleRegister _ _ j))
          (offsetPad (twoScaleRegister _ _ j))).phase ∘ ((base.chart o).symm : X → M) := by
      change (φ (twoScaleRegister _ _ j)) ∘ ((base.chart o).symm : X → M) = _
      rw [hAffine]
    rw [hFrozenEq, hOwnerAnchor, ← hscale] at hstep
    rw [hPhaseEq]
    exact hstep
  obtain ⟨old, charge⟩ := frames aKey
  have hDetAt : h ^ par.detLoss < |(pencil aKey (materialSignedReading l ref tune frozenPad)).det| := by
    refine hDet frozenPad ?_
    intro j _
    cases j <;> simp only [frozenPad, twoScalePad_register, Sum.elim_inl, Sum.elim_inr] <;> rfl
  have rad : 0 ≤ materialGridRadius n mesh := by
    unfold materialGridRadius
    have := mesh.property
    positivity
  exact realize base same aligned
    (entered.trans ((min_le_right _ _).trans (min_le_right _ _))) u scale uLeOne
    ownerPad letterPad offsetPad tune φ hAffine
    o (owner aKey) l level z (materialGridRadius n mesh) rad diam seen mass hLabels high hj
    (N aKey) metric (domain aKey) (center aKey) (point aKey)
    (rows aKey).1 (rows aKey).2.1 (rows aKey).2.2.1 (rows aKey).2.2.2
    (by cases anchor with
      | inl j₁ => exact (heldL j₁).2.1
      | inr j₂ => exact (heldR j₂).2.1)
    hVisits (mapPrice o).1 (mapPrice o).2 frozenPad hMeasured old _ hDetAt (charge _)

#print axioms twoScale_visible_carrier_paid_at_aperture

end TwoScaleVisibleCarrier

/-! ## Section 5: Two-Scale `roomPaletteBound` Bridge for Union Palettes `palU ∪ palP` -/

section TwoScaleRoomPaletteBound

variable {n : ℕ} {M L κ Cut : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype L] [DecidableEq L] [DecidableEq κ] [Fintype Cut] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n

/-- **Two-Scale `roomPaletteBound` Bridge**: if a `RegisteredGridSpectrum` (such as Cross-stage `R`
or Stage `2` `U₄`) uses palettes `G.palette t ⊆ palU t ∪ palP t` coming from `coverU` and `coverP`,
and at every `x : M` the combined visible modes across rooms meeting `x` satisfy the occupancy
bounds `(activeU x).card ≤ C_U * h^(-loss_U)` and `(activeP x).card ≤ C_P * h^(-loss_P)` with
`C_U + C_P ≤ cover.countRate` and `loss_U, loss_P ≤ cover.loss`, then `roomPaletteBound` holds! -/
theorem twoScale_roomPaletteBound_of_visible_rooms
    (site : MixedPhysicalSite κ L n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    {U V Z P₀ : MixedPhysicalWeight κ n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (cover coverU : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (coverP : MixedPrimaryCover (site.withMaterialPhases phase wave) P₀)
    (win : Cut → Set X)
    (hPal : ∀ t : Cut, G.palette t ⊆
      fourierCellPrimaryPalette (site.withMaterialPhases phase wave) U coverU (G.origin t) (win t) ∪
      fourierCellPrimaryPalette (site.withMaterialPhases phase wave) P₀ coverP (G.origin t) (win t))
    {C_U C_P loss_U loss_P : ℝ}
    (hCU : 0 ≤ C_U) (hCP : 0 ≤ C_P)
    (hCap : C_U + C_P ≤ (cover.countRate : ℝ))
    (hLossU : loss_U ≤ (cover.loss : ℝ)) (hLossP : loss_P ≤ (cover.loss : ℝ))
    (hCountU : ∀ x : M,
      ((Finset.univ.filter (fun a : Fin U.weight.count =>
        ∃ t : Cut, x ∈ tsupport (G.partition t) ∧
          ∃ z ∈ win t,
            ((site.withMaterialPhases phase wave).chart (G.origin t)).symm z ∈
              ((site.withMaterialPhases phase wave).chart (coverU.source a)).symm '' coverU.body a)).card : ℝ) ≤
        C_U * site.amplitude ^ (-loss_U))
    (hCountP : ∀ x : M,
      ((Finset.univ.filter (fun b : Fin P₀.weight.count =>
        ∃ t : Cut, x ∈ tsupport (G.partition t) ∧
          ∃ z ∈ win t,
            ((site.withMaterialPhases phase wave).chart (G.origin t)).symm z ∈
              ((site.withMaterialPhases phase wave).chart (coverP.source b)).symm '' coverP.body b)).card : ℝ) ≤
        C_P * site.amplitude ^ (-loss_P)) :
    RegisteredGridSpectrum.roomPaletteBound site phase wave G cover := by
  classical
  let live := site.withMaterialPhases phase wave
  intro x
  let actU := Finset.univ.filter (fun a : Fin U.weight.count =>
    ∃ t : Cut, x ∈ tsupport (G.partition t) ∧
      ∃ z ∈ win t, (live.chart (G.origin t)).symm z ∈ (live.chart (coverU.source a)).symm '' coverU.body a)
  let actP := Finset.univ.filter (fun b : Fin P₀.weight.count =>
    ∃ t : Cut, x ∈ tsupport (G.partition t) ∧
      ∃ z ∈ win t, (live.chart (G.origin t)).symm z ∈ (live.chart (coverP.source b)).symm '' coverP.body b)
  let P_U := actU.image coverU.primary
  let P_P := actP.image coverP.primary
  refine ⟨P_U ∪ P_P, ?_, ?_⟩
  · have hCard : ((P_U ∪ P_P).card : ℝ) ≤ (actU.card : ℝ) + (actP.card : ℝ) := by
      have h1 : (P_U ∪ P_P).card ≤ P_U.card + P_P.card := Finset.card_union_le P_U P_P
      have h2 : P_U.card ≤ actU.card := Finset.card_image_le
      have h3 : P_P.card ≤ actP.card := Finset.card_image_le
      exact_mod_cast h1.trans (Nat.add_le_add h2 h3)
    have hPowU : site.amplitude ^ (-loss_U) ≤ site.amplitude ^ (-(cover.loss : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_le_neg hLossU)
    have hPowP : site.amplitude ^ (-loss_P) ≤ site.amplitude ^ (-(cover.loss : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_le_neg hLossP)
    calc
      ((P_U ∪ P_P).card : ℝ) ≤ (actU.card : ℝ) + (actP.card : ℝ) := hCard
      _ ≤ C_U * site.amplitude ^ (-loss_U) + C_P * site.amplitude ^ (-loss_P) :=
            add_le_add (hCountU x) (hCountP x)
      _ ≤ C_U * site.amplitude ^ (-(cover.loss : ℝ)) + C_P * site.amplitude ^ (-(cover.loss : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hPowU hCU) (mul_le_mul_of_nonneg_left hPowP hCP)
      _ = (C_U + C_P) * site.amplitude ^ (-(cover.loss : ℝ)) := by ring
      _ ≤ (cover.countRate : ℝ) * site.amplitude ^ (-(cover.loss : ℝ)) :=
            mul_le_mul_of_nonneg_right hCap (Real.rpow_nonneg site.positive.le _)
  · intro t ht k hk
    rcases Finset.mem_union.mp (hPal t hk) with hkU | hkP
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hkU
      obtain ⟨_, z, hz, hbody⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_union_left P_P
        (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht, z, hz, hbody⟩, rfl⟩)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hkP
      obtain ⟨_, z, hz, hbody⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_union_right P_U
        (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht, z, hz, hbody⟩, rfl⟩)

/-- **Enlarged-Cover Corollary**: automatically enlarges `coverU` to `(max coverU.countRate (C_U + C_P),
max coverU.loss (max loss_U loss_P))` so `roomPaletteBound` holds without mutating `coverU`! -/
theorem twoScale_roomPaletteBound_of_enlarged_cover
    (site : MixedPhysicalSite κ L n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    {U V Z P₀ : MixedPhysicalWeight κ n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (coverU : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (coverP : MixedPrimaryCover (site.withMaterialPhases phase wave) P₀)
    (win : Cut → Set X)
    (hPal : ∀ t : Cut, G.palette t ⊆
      fourierCellPrimaryPalette (site.withMaterialPhases phase wave) U coverU (G.origin t) (win t) ∪
      fourierCellPrimaryPalette (site.withMaterialPhases phase wave) P₀ coverP (G.origin t) (win t))
    {C_U C_P loss_U loss_P : ℝ≥0}
    (hCountU : ∀ x : M,
      ((Finset.univ.filter (fun a : Fin U.weight.count =>
        ∃ t : Cut, x ∈ tsupport (G.partition t) ∧
          ∃ z ∈ win t,
            ((site.withMaterialPhases phase wave).chart (G.origin t)).symm z ∈
              ((site.withMaterialPhases phase wave).chart (coverU.source a)).symm '' coverU.body a)).card : ℝ) ≤
        (C_U : ℝ) * site.amplitude ^ (-(loss_U : ℝ)))
    (hCountP : ∀ x : M,
      ((Finset.univ.filter (fun b : Fin P₀.weight.count =>
        ∃ t : Cut, x ∈ tsupport (G.partition t) ∧
          ∃ z ∈ win t,
            ((site.withMaterialPhases phase wave).chart (G.origin t)).symm z ∈
              ((site.withMaterialPhases phase wave).chart (coverP.source b)).symm '' coverP.body b)).card : ℝ) ≤
        (C_P : ℝ) * site.amplitude ^ (-(loss_P : ℝ))) :
    let cover' := enlargePrimaryCover coverU
      (max coverU.countRate (C_U + C_P))
      (max coverU.loss (max loss_U loss_P))
      (le_max_left _ _) (le_max_left _ _)
    RegisteredGridSpectrum.roomPaletteBound site phase wave G cover' := by
  intro cover'
  refine twoScale_roomPaletteBound_of_visible_rooms site phase wave G cover' coverU coverP win hPal
    C_U.property C_P.property ?_ ?_ ?_ hCountU hCountP
  · exact_mod_cast (le_max_right coverU.countRate (C_U + C_P))
  · exact_mod_cast ((le_max_left loss_U loss_P).trans (le_max_right coverU.loss _))
  · exact_mod_cast ((le_max_right loss_U loss_P).trans (le_max_right coverU.loss _))

end TwoScaleRoomPaletteBound

#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.twoScalePad
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.twoScalePad_eq_mergeLeftRight
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.bandWidth_mul_right
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.bandWidth_mul_left
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.twoScaleRegister
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.twoScale_register_support
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.twoScale_register_frequency
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.twoScale_affine_pad
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.twoScale_phase_register
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.materialGridCarrierSource_lower_order
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.scaleMixedWeight_cover
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.enlargePrimaryCover
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.twoScale_common_primary_point_stage01
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.twoScale_common_primary_point_cross
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.twoScale_common_primary_point_crossR
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.twoScale_common_primary_point_stage2_general
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.twoScale_common_primary_point_stage2
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.twoScale_restrict_word
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.twoScaleKeyWidth
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.twoScale_observed_letters_prestate
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.twoScale_retained_visibility
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.twoScale_fine_pencil
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.twoScale_visible_carrier_paid_of_word
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.twoScale_visible_carrier_all_four_stages_paid
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.twoScale_visible_carrier_all_four_stages
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.twoScale_roomPaletteBound_of_visible_rooms
#print axioms CriticalEmbedding.Feedback.Neon2TwoScaleCarrier.twoScale_roomPaletteBound_of_enlarged_cover

end CriticalEmbedding.Feedback.Neon2TwoScaleCarrier
