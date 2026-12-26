import CriticalEmbedding.Feedback.Neon2TwoScaleFourthAssembly
import CriticalEmbedding.Feedback.HistoryFineReturnRead
import CriticalEmbedding.Convergence.PhysicalReturnedVelocityTables

/-!
# Chart-Invariant Pointwise Letter Attenuation (`Neon2LetterAttenuation`)

Shared ultra-lightweight module (ZERO `Coefficients/` imports) implementing the `c = c_pkt`
Schwartz-moment decay propagation across all stages (`U, Y_w, P, Z_w, R`) and both bands:

1. **`keyAttenWeight`**:
   Chart-invariant manifold weight `y : M ↦ ℝ` (`≥ 1` everywhere), equal to
   `1 + dist z (keyCenter key) / keyScale key` verbatim when observed in `o = keyOwner key`,
   and preserved with **zero chart distortion** across arbitrary chart overlaps `owner_a ↔ o`.
2. **`LetterAttenuatedVelocityWindow`** & combinators:
   Pointwise `(keyAttenWeight ... y) ^ P`-attenuated `FullVelocityJetTable` at `{z}` on all modes
   whose label support contains `key`, together with monotonicity (`lower_order`, `lower_moment`,
   `mono_width`, `mono_rate`, `mono_coeff`), left-register phase transport (`mergeLeftRight_left`),
   scaling (`scale`), and zero-mean append (`append`).
3. **Pigeonhole Folded-Source Seed Attenuation (`quarticSourcePrice_attenuated_le`,
   `quarticFoldedSourceRows_attenuated_seed`)**:
   Whenever `key ∈ m.support`, every binary pair summing to `±m` carries `key` on at least one
   factor, so `w * seed_z ≤ C_stage * rate.value` with ZERO analytic re-derivation.
4. **Local-Germ Elliptic Attenuation on Arbitrary Subsets (`exists_rawWord_native_velocity_price_of_germ_on_subset`)**:
   Replays `exists_integerReturn_geometry_budget` + `mixed_integer_carrier_physical_packet_weighted_position_velocity`
   on any subset `Z ⊆ D₀.samples` (in particular singleton `{z_a}`) without requiring
   `D₀.outerBody ⊆ Z`, yielding pointwise `(keyAttenWeight key y) ^ (-P)` decay for every
   multi-letter elliptic mode of `A₀`, `A₁`, and `A_R` (even when `d_key = d₁ ≪ d₀`!).
5. **`EnlargedBand0AttenuatedHarmonicReceipts`** & **`returned_velocity_attenuated_mode_window`**:
   Pointwise attenuated single-letter harmonic receipt predicate matching W3's `RegisteredProfileCosts`
   and pointwise mode-window transport directly into `LetterAttenuatedVelocityWindow`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

open Set Function Metric Manifold IsManifold Bundle Filter GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal Manifold

namespace CriticalEmbedding.Feedback.Neon2LetterAttenuation

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Phase1
open CriticalEmbedding.Feedback.Neon2TwoScale

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance laDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance laDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance laChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance laChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Chart-Invariant Manifold Weight & `LetterAttenuatedVelocityWindow` -/

section WeightAndWindow

variable {«ι» M : Type*} {n : ℕ} [Fintype «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- Chart-invariant manifold attenuation weight `≥ 1`: equals
`1 + dist (chart (keyOwner key) y) (keyCenter key) / keyScale key` on `(chart (keyOwner key)).source`,
and `1` outside. -/
def keyAttenWeight (L : MixedPhysicalSite Reg «ι» n M)
    (keyOwner : Reg → «ι») (keyCenter : Reg → E n) (keyScale : Reg → Pos)
    (key : Reg) (y : M) : ℝ :=
  if y ∈ (L.chart (keyOwner key)).source then
    1 + dist (L.chart (keyOwner key) y) (keyCenter key) / (keyScale key : ℝ)
  else 1

theorem one_le_keyAttenWeight (L : MixedPhysicalSite Reg «ι» n M)
    (keyOwner : Reg → «ι») (keyCenter : Reg → E n) (keyScale : Reg → Pos)
    (key : Reg) (y : M) :
    1 ≤ keyAttenWeight L keyOwner keyCenter keyScale key y := by
  unfold keyAttenWeight
  split_ifs
  · exact le_add_of_nonneg_right (div_nonneg dist_nonneg (keyScale key).property.le)
  · exact le_rfl

theorem keyAttenWeight_pos (L : MixedPhysicalSite Reg «ι» n M)
    (keyOwner : Reg → «ι») (keyCenter : Reg → E n) (keyScale : Reg → Pos)
    (key : Reg) (y : M) :
    0 < keyAttenWeight L keyOwner keyCenter keyScale key y :=
  zero_lt_one.trans_le (one_le_keyAttenWeight L keyOwner keyCenter keyScale key y)

theorem keyAttenWeight_self (L : MixedPhysicalSite Reg «ι» n M)
    (keyOwner : Reg → «ι») (keyCenter : Reg → E n) (keyScale : Reg → Pos)
    (key : Reg) {z : E n} (hz : z ∈ (L.chart (keyOwner key)).target) :
    keyAttenWeight L keyOwner keyCenter keyScale key ((L.chart (keyOwner key)).symm z) =
      1 + dist z (keyCenter key) / (keyScale key : ℝ) := by
  unfold keyAttenWeight
  rw [if_pos ((L.chart (keyOwner key)).map_target hz), (L.chart (keyOwner key)).right_inv hz]

theorem keyAttenWeight_pow_mono (L : MixedPhysicalSite Reg «ι» n M)
    (keyOwner : Reg → «ι») (keyCenter : Reg → E n) (keyScale : Reg → Pos)
    (key : Reg) (y : M) {P₁ P₂ : ℕ} (hP : P₁ ≤ P₂) :
    keyAttenWeight L keyOwner keyCenter keyScale key y ^ P₁ ≤
      keyAttenWeight L keyOwner keyCenter keyScale key y ^ P₂ :=
  pow_le_pow_right₀ (one_le_keyAttenWeight L keyOwner keyCenter keyScale key y) hP

/-- Pointwise `(keyAttenWeight L keyOwner keyCenter keyScale key ((L.chart o).symm z)) ^ (-P)`-attenuated
velocity window for weight `W` on all modes whose label support contains `key`. -/
def LetterAttenuatedVelocityWindow
    (L : MixedPhysicalSite Reg «ι» n M) (W : MixedPhysicalWeight Reg n M)
    (o : «ι») (N P : ℕ) (ell : Pos) (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ)
    (keyOwner : Reg → «ι») (keyCenter : Reg → E n) (keyScale : Reg → Pos)
    (key : Reg) (C_att : ℝ) (z : E n) : Prop :=
  ∃ (O : Set (E n)) (fees : Option (Fin W.weight.count) → ℝ),
    IsOpen O ∧ z ∈ O ∧ O ⊆ (L.chart o).target ∧
    FullVelocityJetTable
      (WeightCarrierTable.integer W.weight W.label (L.phase o) (L.wavelength o))
      (L.chart o) N ell O {z} fees ∧
    rate.Pays L.amplitude L.δ τ prior (∑ a, fees a) ∧
    (keyAttenWeight L keyOwner keyCenter keyScale key ((L.chart o).symm z)) ^ P *
      (∑ a ∈ Finset.univ.filter (fun a : Fin W.weight.count => key ∈ (W.label a).support),
        fees (some a)) ≤ C_att * rate.value L.amplitude L.δ τ prior

theorem LetterAttenuatedVelocityWindow.to_observedVelocityWindow
    {L : MixedPhysicalSite Reg «ι» n M} {W : MixedPhysicalWeight Reg n M}
    {o : «ι»} {N P : ℕ} {ell : Pos} {rate : ForcingSeedRate} {τ : ℝ} {prior : ℕ}
    {keyOwner : Reg → «ι»} {keyCenter : Reg → E n} {keyScale : Reg → Pos}
    {key : Reg} {C_att : ℝ} {z : E n}
    (h : LetterAttenuatedVelocityWindow L W o N P ell rate τ prior keyOwner keyCenter keyScale key C_att z) :
    L.observedVelocityWindow W o N ell rate τ prior z := by
  obtain ⟨O, fees, hO, hz, hsub, htab, hpays, _⟩ := h
  exact ⟨O, fees, hO, hz, hsub, htab, hpays⟩

theorem LetterAttenuatedVelocityWindow.lower_order
    {L : MixedPhysicalSite Reg «ι» n M} {W : MixedPhysicalWeight Reg n M}
    {o : «ι»} {N N' P : ℕ} {ell : Pos} {rate : ForcingSeedRate} {τ : ℝ} {prior : ℕ}
    {keyOwner : Reg → «ι»} {keyCenter : Reg → E n} {keyScale : Reg → Pos}
    {key : Reg} {C_att : ℝ} {z : E n} (hN : N' ≤ N)
    (h : LetterAttenuatedVelocityWindow L W o N P ell rate τ prior keyOwner keyCenter keyScale key C_att z) :
    LetterAttenuatedVelocityWindow L W o N' P ell rate τ prior keyOwner keyCenter keyScale key C_att z := by
  obtain ⟨O, fees, hO, hz, hsub, htab, hpays, hatt⟩ := h
  refine ⟨O, fees, hO, hz, hsub, fun a => ?_, hpays, hatt⟩
  have h1 := (htab a).1.change_width (v := ell) hN Subset.rfl Subset.rfl
  have h2 := (htab a).2.change_width (v := ell) hN Subset.rfl Subset.rfl
  simpa only [div_self ell.property.ne', max_self, one_pow, one_mul] using And.intro h1 h2

theorem LetterAttenuatedVelocityWindow.lower_moment
    {L : MixedPhysicalSite Reg «ι» n M} {W : MixedPhysicalWeight Reg n M}
    {o : «ι»} {N P P' : ℕ} {ell : Pos} {rate : ForcingSeedRate} {τ : ℝ} {prior : ℕ}
    {keyOwner : Reg → «ι»} {keyCenter : Reg → E n} {keyScale : Reg → Pos}
    {key : Reg} {C_att : ℝ} {z : E n} (hP : P' ≤ P)
    (h : LetterAttenuatedVelocityWindow L W o N P ell rate τ prior keyOwner keyCenter keyScale key C_att z) :
    LetterAttenuatedVelocityWindow L W o N P' ell rate τ prior keyOwner keyCenter keyScale key C_att z := by
  obtain ⟨O, fees, hO, hz, hsub, htab, hpays, hatt⟩ := h
  refine ⟨O, fees, hO, hz, hsub, htab, hpays, ?_⟩
  have hsumNN : 0 ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin W.weight.count => key ∈ (W.label a).support),
      fees (some a) := Finset.sum_nonneg fun a _ => (htab (some a)).1.budget.2.1
  exact (mul_le_mul_of_nonneg_right
    (keyAttenWeight_pow_mono L keyOwner keyCenter keyScale key ((L.chart o).symm z) hP) hsumNN).trans hatt

theorem LetterAttenuatedVelocityWindow.mono_width
    {L : MixedPhysicalSite Reg «ι» n M} {W : MixedPhysicalWeight Reg n M}
    {o : «ι»} {N P : ℕ} {ell v : Pos} {rate : ForcingSeedRate} {τ : ℝ} {prior : ℕ}
    {keyOwner : Reg → «ι»} {keyCenter : Reg → E n} {keyScale : Reg → Pos}
    {key : Reg} {C_att : ℝ} {z : E n} (hv : (v : ℝ) ≤ (ell : ℝ))
    (h : LetterAttenuatedVelocityWindow L W o N P ell rate τ prior keyOwner keyCenter keyScale key C_att z) :
    LetterAttenuatedVelocityWindow L W o N P v rate τ prior keyOwner keyCenter keyScale key C_att z := by
  obtain ⟨O, fees, hO, hz, hsub, htab, hpays, hatt⟩ := h
  have hdiv : (v : ℝ) / (ell : ℝ) ≤ 1 := (div_le_one ell.property).mpr hv
  refine ⟨O, fees, hO, hz, hsub, fun a => ?_, hpays, hatt⟩
  have h1 := (htab a).1.change_width (v := v) le_rfl Subset.rfl Subset.rfl
  have h2 := (htab a).2.change_width (v := v) le_rfl Subset.rfl Subset.rfl
  simpa only [max_eq_left hdiv, one_pow, one_mul] using And.intro h1 h2

theorem LetterAttenuatedVelocityWindow.mono_rate
    {L : MixedPhysicalSite Reg «ι» n M} {W : MixedPhysicalWeight Reg n M}
    {o : «ι»} {N P : ℕ} {ell : Pos} {rate₁ rate₂ : ForcingSeedRate} {τ : ℝ} {prior : ℕ}
    {keyOwner : Reg → «ι»} {keyCenter : Reg → E n} {keyScale : Reg → Pos}
    {key : Reg} {C_att : ℝ} {z : E n} (hCnn : 0 ≤ C_att) (hτ : 0 ≤ τ)
    (hcoeff : rate₁.coefficient ≤ rate₂.coefficient) (hloss : rate₁.loss ≤ rate₂.loss)
    (h : LetterAttenuatedVelocityWindow L W o N P ell rate₁ τ prior keyOwner keyCenter keyScale key C_att z) :
    LetterAttenuatedVelocityWindow L W o N P ell rate₂ τ prior keyOwner keyCenter keyScale key C_att z := by
  obtain ⟨O, fees, hO, hz, hsub, htab, hpays, hatt⟩ := h
  have hvalLe : rate₁.value L.amplitude L.δ τ prior ≤ rate₂.value L.amplitude L.δ τ prior := by
    unfold ForcingSeedRate.value
    have hpow : L.amplitude ^ (-(rate₁.loss : ℝ) * τ) ≤ L.amplitude ^ (-(rate₂.loss : ℝ) * τ) := by
      apply Real.rpow_le_rpow_of_exponent_ge L.positive L.small
      have hl : (rate₁.loss : ℝ) ≤ (rate₂.loss : ℝ) := hloss
      nlinarith only [hl, hτ]
    have hcoeffR : (rate₁.coefficient : ℝ) ≤ (rate₂.coefficient : ℝ) := hcoeff
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hcoeffR hpow (Real.rpow_nonneg L.positive.le _) (NNReal.coe_nonneg _))
      (Real.rpow_nonneg (Real.rpow_pos_of_pos L.positive _).le _)
  exact ⟨O, fees, hO, hz, hsub, htab, ⟨hpays.nonneg, hpays.bound.trans hvalLe⟩,
    hatt.trans (mul_le_mul_of_nonneg_left hvalLe hCnn)⟩

theorem LetterAttenuatedVelocityWindow.mono_coeff
    {L : MixedPhysicalSite Reg «ι» n M} {W : MixedPhysicalWeight Reg n M}
    {o : «ι»} {N P : ℕ} {ell : Pos} {rate : ForcingSeedRate} {τ : ℝ} {prior : ℕ}
    {keyOwner : Reg → «ι»} {keyCenter : Reg → E n} {keyScale : Reg → Pos}
    {key : Reg} {C₁ C₂ : ℝ} {z : E n} (hC : C₁ ≤ C₂)
    (h : LetterAttenuatedVelocityWindow L W o N P ell rate τ prior keyOwner keyCenter keyScale key C₁ z) :
    LetterAttenuatedVelocityWindow L W o N P ell rate τ prior keyOwner keyCenter keyScale key C₂ z := by
  obtain ⟨O, fees, hO, hz, hsub, htab, hpays, hatt⟩ := h
  have hvalNN : 0 ≤ rate.value L.amplitude L.δ τ prior :=
    rate.value_nonneg L.positive.le (Real.rpow_pos_of_pos L.positive _).le τ prior
  exact ⟨O, fees, hO, hz, hsub, htab, hpays, hatt.trans (mul_le_mul_of_nonneg_right hC hvalNN)⟩

private lemma atten_actualVelocity_zero (x : M) :
    actualVelocity (I := 𝓘(ℝ, E n)) (0 : M → E (criticalDim n)) x = 0 := by
  apply ContinuousLinearMap.ext
  intro w
  change (tangentSpaceCastModel (𝓡 (criticalDim n)) (0 : E (criticalDim n)))
    (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) (fun _ : M => (0 : E (criticalDim n))) x w) = 0
  rw [mfderiv_const]
  simp

private lemma atten_fullIntegerVelocityOperators_scale
    (W : MixedPhysicalWeight Reg n M)
    (hImag : ∀ j, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (W.weight.imagField j))
    (c : ℝ) (φ : Reg → E n → ℝ) (wave : Reg → ℝ) (e : OpenPartialHomeomorph M (E n)) (z : E n)
    (i : Option (Fin W.weight.count)) :
    (fullIntegerVelocityOperators
        (WeightCarrierTable.integer (scaleMixedWeight W c).weight (scaleMixedWeight W c).label φ wave) e z i).1 =
      c • (fullIntegerVelocityOperators
        (WeightCarrierTable.integer W.weight W.label φ wave) e z i).1 ∧
    (fullIntegerVelocityOperators
        (WeightCarrierTable.integer (scaleMixedWeight W c).weight (scaleMixedWeight W c).label φ wave) e z i).2 =
      c • (fullIntegerVelocityOperators
        (WeightCarrierTable.integer W.weight W.label φ wave) e z i).2 := by
  have hvelR : actualVelocity (I := 𝓘(ℝ, E n)) (weightRealSlot (scaleQuarticWeight W.weight c) i) (e.symm z) =
      c • actualVelocity (I := 𝓘(ℝ, E n)) (weightRealSlot W.weight i) (e.symm z) := by
    cases i with
    | none => exact ambientDerivative_const_rescale W.weight.mean W.weight.meanSmooth c (e.symm z)
    | some j => exact ambientDerivative_const_rescale (W.weight.realField j) (W.weight.realSmooth j) c (e.symm z)
  have hvelI : actualVelocity (I := 𝓘(ℝ, E n)) (weightImagSlot (scaleQuarticWeight W.weight c) i) (e.symm z) =
      c • actualVelocity (I := 𝓘(ℝ, E n)) (weightImagSlot W.weight i) (e.symm z) := by
    cases i with
    | none =>
      change actualVelocity (I := 𝓘(ℝ, E n)) (0 : M → E (criticalDim n)) (e.symm z) =
        c • actualVelocity (I := 𝓘(ℝ, E n)) (0 : M → E (criticalDim n)) (e.symm z)
      rw [atten_actualVelocity_zero]
      ext v
      simp
    | some j => exact ambientDerivative_const_rescale (W.weight.imagField j) (hImag j) c (e.symm z)
  unfold fullIntegerVelocityOperators
  dsimp only [scaleMixedWeight]
  rw [hvelR, hvelI]
  constructor <;>
    (ext u; simp only [WeightCarrierTable.integer, ContinuousLinearMap.coe_sub', Pi.sub_apply,
      ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.comp_apply,
      smul_sub, smul_comm _ c]; rfl)

/-- Scaling a `MixedPhysicalWeight` by `c ≥ 0` preserves `LetterAttenuatedVelocityWindow` with
any rate dominating `c * rate.value`. -/
theorem LetterAttenuatedVelocityWindow.scale
    {L : MixedPhysicalSite Reg «ι» n M} {W : MixedPhysicalWeight Reg n M}
    {o : «ι»} {N P : ℕ} {ell : Pos} {rate rateOut : ForcingSeedRate} {τ : ℝ} {prior : ℕ}
    {keyOwner : Reg → «ι»} {keyCenter : Reg → E n} {keyScale : Reg → Pos}
    {key : Reg} {c C_att : ℝ} {z : E n} (hc : 0 ≤ c) (hCnn : 0 ≤ C_att)
    (hImag : ∀ l, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (W.weight.imagField l))
    (hRate : c * rate.value L.amplitude L.δ τ prior ≤ rateOut.value L.amplitude L.δ τ prior)
    (h : LetterAttenuatedVelocityWindow L W o N P ell rate τ prior keyOwner keyCenter keyScale key C_att z) :
    LetterAttenuatedVelocityWindow L (scaleMixedWeight W c) o N P ell rateOut τ prior
      keyOwner keyCenter keyScale key C_att z := by
  obtain ⟨O, fees, hO, hz, hsub, htab, hpays, hatt⟩ := h
  let tabS := WeightCarrierTable.integer (scaleMixedWeight W c).weight (scaleMixedWeight W c).label
    (L.phase o) (L.wavelength o)
  have htabS : FullVelocityJetTable tabS (L.chart o) N ell O {z} (fun a => c * fees a) := by
    intro a
    have h1 := ForcingJet.scale hO (Set.singleton_subset_iff.mpr hz) c (htab a).1
    have h2 := ForcingJet.scale hO (Set.singleton_subset_iff.mpr hz) c (htab a).2
    rw [abs_of_nonneg hc] at h1 h2
    exact ⟨ForcingJet.congr hO (Set.singleton_subset_iff.mpr hz) h1
        (fun y _ => (atten_fullIntegerVelocityOperators_scale W hImag c (L.phase o) (L.wavelength o) (L.chart o) y a).1),
      ForcingJet.congr hO (Set.singleton_subset_iff.mpr hz) h2
        (fun y _ => (atten_fullIntegerVelocityOperators_scale W hImag c (L.phase o) (L.wavelength o) (L.chart o) y a).2)⟩
  refine ⟨O, fun a => c * fees a, hO, hz, hsub, htabS, ?_, ?_⟩
  · rw [← Finset.mul_sum]
    exact ⟨mul_nonneg hc hpays.nonneg, (mul_le_mul_of_nonneg_left hpays.bound hc).trans hRate⟩
  · rw [← Finset.mul_sum]
    calc
      keyAttenWeight L keyOwner keyCenter keyScale key ((L.chart o).symm z) ^ P *
          (c * ∑ a ∈ Finset.univ.filter (fun a : Fin W.weight.count => key ∈ (W.label a).support),
            fees (some a))
          = c * (keyAttenWeight L keyOwner keyCenter keyScale key ((L.chart o).symm z) ^ P *
              ∑ a ∈ Finset.univ.filter (fun a : Fin W.weight.count => key ∈ (W.label a).support),
                fees (some a)) := by ring
      _ ≤ c * (C_att * rate.value L.amplitude L.δ τ prior) := mul_le_mul_of_nonneg_left hatt hc
      _ = C_att * (c * rate.value L.amplitude L.δ τ prior) := by ring
      _ ≤ C_att * rateOut.value L.amplitude L.δ τ prior := mul_le_mul_of_nonneg_left hRate hCnn

/-- Appending two weights (with second weight having zero mean) preserves `LetterAttenuatedVelocityWindow`
at rate `rate₁.plus rate₂` with attenuation constant `max C₁ C₂`. -/
theorem LetterAttenuatedVelocityWindow.append
    {L : MixedPhysicalSite Reg «ι» n M} {W₁ W₂ : MixedPhysicalWeight Reg n M}
    (hmean₂ : W₂.weight.mean = 0)
    {o : «ι»} {N P : ℕ} {ell : Pos} {rate₁ rate₂ : ForcingSeedRate} {τ : ℝ} {prior : ℕ}
    (hτ : 0 ≤ τ)
    {keyOwner : Reg → «ι»} {keyCenter : Reg → E n} {keyScale : Reg → Pos}
    {key : Reg} {C₁ C₂ : ℝ} {z : E n} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h₁ : LetterAttenuatedVelocityWindow L W₁ o N P ell rate₁ τ prior keyOwner keyCenter keyScale key C₁ z)
    (h₂ : LetterAttenuatedVelocityWindow L W₂ o N P ell rate₂ τ prior keyOwner keyCenter keyScale key C₂ z) :
    LetterAttenuatedVelocityWindow L (appendMixedWeight W₁ W₂) o N P ell (rate₁.plus rate₂) τ prior
      keyOwner keyCenter keyScale key (max C₁ C₂) z := by
  classical
  obtain ⟨O₁, f₁, hO₁, hz₁, hsub₁, htab₁, hpays₁, hatt₁⟩ := h₁
  obtain ⟨O₂, f₂, hO₂, hz₂, hsub₂, htab₂, hpays₂, hatt₂⟩ := h₂
  let O := O₁ ∩ O₂
  have hO : IsOpen O := hO₁.inter hO₂
  have hz : z ∈ O := ⟨hz₁, hz₂⟩
  have hsub : O ⊆ (L.chart o).target := Set.inter_subset_left.trans hsub₁
  let fees : Option (Fin (W₁.weight.count + W₂.weight.count)) → ℝ
    | none => f₁ none
    | some j => Sum.elim (fun a => f₁ (some a)) (fun b => f₂ (some b)) (finSumFinEquiv.symm j)
  let tab₁ := WeightCarrierTable.integer W₁.weight W₁.label (L.phase o) (L.wavelength o)
  let tab₂ := WeightCarrierTable.integer W₂.weight W₂.label (L.phase o) (L.wavelength o)
  let tabA := WeightCarrierTable.integer (appendMixedWeight W₁ W₂).weight (appendMixedWeight W₁ W₂).label
    (L.phase o) (L.wavelength o)
  have htabA : FullVelocityJetTable tabA (L.chart o) N ell O {z} fees := by
    intro i
    cases i with
    | none =>
      have hMeanEq : (appendMixedWeight W₁ W₂).weight.mean = W₁.weight.mean := by
        change W₁.weight.mean + W₂.weight.mean = W₁.weight.mean
        rw [hmean₂, add_zero]
      have h1 := (htab₁ none).1.restrict_domain (Set.inter_subset_left (s := O₁) (t := O₂))
      have h2 := (htab₁ none).2.restrict_domain (Set.inter_subset_left (s := O₁) (t := O₂))
      have hEq (y : E n) :
          fullIntegerVelocityOperators tabA (L.chart o) y none =
            fullIntegerVelocityOperators tab₁ (L.chart o) y none := by
        simp only [fullIntegerVelocityOperators, tabA, tab₁, weightRealSlot, weightImagSlot,
          weightPhaseSlot, WeightCarrierTable.integer, hMeanEq]
      exact ⟨ForcingJet.congr hO (Set.singleton_subset_iff.mpr hz) h1 (fun y _ => congrArg Prod.fst (hEq y)),
        ForcingJet.congr hO (Set.singleton_subset_iff.mpr hz) h2 (fun y _ => congrArg Prod.snd (hEq y))⟩
    | some j =>
      cases hj : finSumFinEquiv.symm j with
      | inl a =>
        have hfeeEq : fees (some j) = f₁ (some a) := by simp [fees, hj]
        rw [hfeeEq]
        have h1 := (htab₁ (some a)).1.restrict_domain (Set.inter_subset_left (s := O₁) (t := O₂))
        have h2 := (htab₁ (some a)).2.restrict_domain (Set.inter_subset_left (s := O₁) (t := O₂))
        have hEq (y : E n) :
            fullIntegerVelocityOperators tabA (L.chart o) y (some j) =
              fullIntegerVelocityOperators tab₁ (L.chart o) y (some a) := by
          simp only [fullIntegerVelocityOperators, tabA, tab₁, weightRealSlot, weightImagSlot,
            weightPhaseSlot, WeightCarrierTable.integer, appendMixedWeight, appendQuarticWeight, hj, Sum.elim_inl]
        exact ⟨ForcingJet.congr hO (Set.singleton_subset_iff.mpr hz) h1 (fun y _ => congrArg Prod.fst (hEq y)),
          ForcingJet.congr hO (Set.singleton_subset_iff.mpr hz) h2 (fun y _ => congrArg Prod.snd (hEq y))⟩
      | inr b =>
        have hfeeEq : fees (some j) = f₂ (some b) := by simp [fees, hj]
        rw [hfeeEq]
        have h1 := (htab₂ (some b)).1.restrict_domain (Set.inter_subset_right (s := O₁) (t := O₂))
        have h2 := (htab₂ (some b)).2.restrict_domain (Set.inter_subset_right (s := O₁) (t := O₂))
        have hEq (y : E n) :
            fullIntegerVelocityOperators tabA (L.chart o) y (some j) =
              fullIntegerVelocityOperators tab₂ (L.chart o) y (some b) := by
          simp only [fullIntegerVelocityOperators, tabA, tab₂, weightRealSlot, weightImagSlot,
            weightPhaseSlot, WeightCarrierTable.integer, appendMixedWeight, appendQuarticWeight, hj, Sum.elim_inr]
        exact ⟨ForcingJet.congr hO (Set.singleton_subset_iff.mpr hz) h1 (fun y _ => congrArg Prod.fst (hEq y)),
          ForcingJet.congr hO (Set.singleton_subset_iff.mpr hz) h2 (fun y _ => congrArg Prod.snd (hEq y))⟩
  have hsumAll : ∑ i, fees i ≤ (∑ a, f₁ a) + (∑ b, f₂ b) := by
    rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option]
    have hsplit : ∑ j : Fin (W₁.weight.count + W₂.weight.count), fees (some j) =
        (∑ a : Fin W₁.weight.count, f₁ (some a)) + (∑ b : Fin W₂.weight.count, f₂ (some b)) := by
      have hre : ∑ j : Fin (W₁.weight.count + W₂.weight.count),
          Sum.elim (fun a => f₁ (some a)) (fun b => f₂ (some b)) (finSumFinEquiv.symm j) =
          ∑ x : Fin W₁.weight.count ⊕ Fin W₂.weight.count,
            Sum.elim (fun a => f₁ (some a)) (fun b => f₂ (some b)) x :=
        Equiv.sum_comp finSumFinEquiv.symm (Sum.elim (fun a => f₁ (some a)) (fun b => f₂ (some b)))
      rw [Fintype.sum_sum_type] at hre
      exact hre
    rw [hsplit]
    have hnone2 : 0 ≤ f₂ none := (htab₂ none).1.budget.2.1
    linarith only [hnone2]
  have hsumNN : 0 ≤ ∑ i, fees i := Finset.sum_nonneg fun i _ => (htabA i).1.budget.2.1
  have hδPos : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have hpaysAll : (rate₁.plus rate₂).Pays L.amplitude L.δ τ prior (∑ i, fees i) :=
    (hpays₁.add L.positive L.small hδPos hτ hpays₂).down hsumNN hsumAll
  have hsumAtt :
      (∑ j ∈ Finset.univ.filter (fun j : Fin (appendMixedWeight W₁ W₂).weight.count =>
          key ∈ ((appendMixedWeight W₁ W₂).label j).support), fees (some j)) =
      (∑ a ∈ Finset.univ.filter (fun a : Fin W₁.weight.count => key ∈ (W₁.label a).support), f₁ (some a)) +
      (∑ b ∈ Finset.univ.filter (fun b : Fin W₂.weight.count => key ∈ (W₂.label b).support), f₂ (some b)) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    have hre : ∑ j : Fin (W₁.weight.count + W₂.weight.count),
        Sum.elim
          (fun a : Fin W₁.weight.count => if key ∈ (W₁.label a).support then f₁ (some a) else 0)
          (fun b : Fin W₂.weight.count => if key ∈ (W₂.label b).support then f₂ (some b) else 0)
          (finSumFinEquiv.symm j) =
        ∑ x : Fin W₁.weight.count ⊕ Fin W₂.weight.count,
          Sum.elim
            (fun a : Fin W₁.weight.count => if key ∈ (W₁.label a).support then f₁ (some a) else 0)
            (fun b : Fin W₂.weight.count => if key ∈ (W₂.label b).support then f₂ (some b) else 0) x :=
      Equiv.sum_comp finSumFinEquiv.symm _
    rw [Fintype.sum_sum_type] at hre
    calc
      (∑ j : Fin (W₁.weight.count + W₂.weight.count),
          if key ∈ ((appendMixedWeight W₁ W₂).label j).support then fees (some j) else 0)
          = ∑ j : Fin (W₁.weight.count + W₂.weight.count),
              Sum.elim
                (fun a : Fin W₁.weight.count => if key ∈ (W₁.label a).support then f₁ (some a) else 0)
                (fun b : Fin W₂.weight.count => if key ∈ (W₂.label b).support then f₂ (some b) else 0)
                (finSumFinEquiv.symm j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            cases hj : finSumFinEquiv.symm j <;> simp [fees, appendMixedWeight, hj]
      _ = _ := hre
  have hplusVal :
      rate₁.value L.amplitude L.δ τ prior + rate₂.value L.amplitude L.δ τ prior ≤
        (rate₁.plus rate₂).value L.amplitude L.δ τ prior := by
    have h1 : rate₁.Pays L.amplitude L.δ τ prior (rate₁.value L.amplitude L.δ τ prior) :=
      ⟨rate₁.value_nonneg L.positive.le hδPos.le τ prior, le_rfl⟩
    have h2 : rate₂.Pays L.amplitude L.δ τ prior (rate₂.value L.amplitude L.δ τ prior) :=
      ⟨rate₂.value_nonneg L.positive.le hδPos.le τ prior, le_rfl⟩
    exact (h1.add L.positive L.small hδPos hτ h2).bound
  have hmaxNN : 0 ≤ max C₁ C₂ := hC₁.trans (le_max_left _ _)
  refine ⟨O, fees, hO, hz, hsub, htabA, hpaysAll, ?_⟩
  rw [hsumAtt, mul_add]
  have hval1NN := rate₁.value_nonneg L.positive.le hδPos.le τ prior
  have hval2NN := rate₂.value_nonneg L.positive.le hδPos.le τ prior
  calc
    keyAttenWeight L keyOwner keyCenter keyScale key ((L.chart o).symm z) ^ P *
        (∑ a ∈ Finset.univ.filter (fun a : Fin W₁.weight.count => key ∈ (W₁.label a).support), f₁ (some a)) +
      keyAttenWeight L keyOwner keyCenter keyScale key ((L.chart o).symm z) ^ P *
        (∑ b ∈ Finset.univ.filter (fun b : Fin W₂.weight.count => key ∈ (W₂.label b).support), f₂ (some b))
        ≤ C₁ * rate₁.value L.amplitude L.δ τ prior + C₂ * rate₂.value L.amplitude L.δ τ prior :=
          add_le_add hatt₁ hatt₂
    _ ≤ max C₁ C₂ * rate₁.value L.amplitude L.δ τ prior + max C₁ C₂ * rate₂.value L.amplitude L.δ τ prior :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hval1NN)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hval2NN)
    _ = max C₁ C₂ * (rate₁.value L.amplitude L.δ τ prior + rate₂.value L.amplitude L.δ τ prior) := by ring
    _ ≤ max C₁ C₂ * (rate₁.plus rate₂).value L.amplitude L.δ τ prior :=
          mul_le_mul_of_nonneg_left hplusVal hmaxNN

end WeightAndWindow

/-! ## Section 2: Pigeonhole Folded-Source Seed Attenuation -/

section PigeonholeFoldedSource

variable {κ M : Type*} {n : ℕ} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- **Pigeonhole Attenuation for `integerGramSourcePrice`**:
If `key ∈ m.support`, every resonant pair `k i ± k j = m` has `key ∈ (k i).support ∨ key ∈ (k j).support`,
so the resonant price is bounded by `(2 * 2^N) * ((∑_{key ∈ labA} p) * (∑ q) + (∑ p) * (∑_{key ∈ labB} q))`. -/
theorem integerGramSourcePrice_attenuated_le
    {A B : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
    (N : ℕ) (p : Option (Fin A.count) → ℝ) (q : Option (Fin B.count) → ℝ)
    (pp : ∀ i, 0 ≤ p i) (pq : ∀ j, 0 ≤ q j)
    {m : κ →₀ ℤ} {key : κ} (hkey : key ∈ m.support) :
    integerGramSourcePrice ka kb N p q m ≤
      (2 * (2 : ℝ) ^ N) *
        ((∑ i ∈ Finset.univ.filter (fun i => key ∈ (ka.slotLabel i).support), p i) * (∑ j, q j) +
         (∑ i, p i) * (∑ j ∈ Finset.univ.filter (fun j => key ∈ (kb.slotLabel j).support), q j)) := by
  let I := Option (Fin A.count) ⊕ Option (Fin B.count)
  let P : I → ℝ := Sum.elim p (fun _ => 0)
  let Q : I → ℝ := Sum.elim (fun _ => 0) q
  let label := jointVelocityLabels ka kb
  let Patt : I → ℝ := fun i => if key ∈ (label i).support then P i else 0
  let Qatt : I → ℝ := fun j => if key ∈ (label j).support then Q j else 0
  have p0 (i : I) : 0 ≤ P i := by cases i with | inl l => exact pp l | inr _ => exact le_rfl
  have q0 (j : I) : 0 ≤ Q j := by cases j with | inl _ => exact le_rfl | inr l => exact pq l
  have hPatt0 (i : I) : 0 ≤ Patt i := by dsimp only [Patt]; split_ifs <;> [exact p0 i; exact le_rfl]
  have hQatt0 (j : I) : 0 ≤ Qatt j := by dsimp only [Qatt]; split_ifs <;> [exact q0 j; exact le_rfl]
  have hpig (i j : I) (heq : label i - label j = m ∨ label i + label j = m) :
      key ∈ (label i).support ∨ key ∈ (label j).support := by
    by_contra h
    push_neg at h
    have hi0 : label i key = 0 := Finsupp.notMem_support_iff.mp h.1
    have hj0 : label j key = 0 := Finsupp.notMem_support_iff.mp h.2
    have hm0 : m key = 0 := by
      rcases heq with hsub | hadd
      · rw [← hsub, Finsupp.sub_apply, hi0, hj0, sub_zero]
      · rw [← hadd, Finsupp.add_apply, hi0, hj0, add_zero]
    exact Finsupp.mem_support_iff.mp hkey hm0
  have one (i j : I) :
      let t := (2 : ℝ) ^ N * P i * Q j
      (if label i - label j = m then t else 0) + (if label i + label j = m then t else 0) ≤
        (2 * (2 : ℝ) ^ N) * (Patt i * Q j + P i * Qatt j) := by
    intro t
    have hPQ : ∀ (h : label i - label j = m ∨ label i + label j = m),
        t ≤ (2 : ℝ) ^ N * (Patt i * Q j + P i * Qatt j) := by
      intro h
      have hterm : P i * Q j ≤ Patt i * Q j + P i * Qatt j := by
        rcases hpig i j h with hi | hj
        · simp only [Patt, if_pos hi]
          exact le_add_of_nonneg_right (mul_nonneg (p0 i) (hQatt0 j))
        · simp only [Qatt, if_pos hj]
          exact le_add_of_nonneg_left (mul_nonneg (hPatt0 i) (q0 j))
      calc
        t = (2 : ℝ) ^ N * (P i * Q j) := by dsimp only [t]; ring
        _ ≤ (2 : ℝ) ^ N * (Patt i * Q j + P i * Qatt j) := mul_le_mul_of_nonneg_left hterm (by positivity)
    have h1 : (if label i - label j = m then t else 0) ≤ (2 : ℝ) ^ N * (Patt i * Q j + P i * Qatt j) := by
      by_cases h : label i - label j = m
      · rw [if_pos h]; exact hPQ (Or.inl h)
      · rw [if_neg h]; exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (hPatt0 i) (q0 j)) (mul_nonneg (p0 i) (hQatt0 j)))
    have h2 : (if label i + label j = m then t else 0) ≤ (2 : ℝ) ^ N * (Patt i * Q j + P i * Qatt j) := by
      by_cases h : label i + label j = m
      · rw [if_pos h]; exact hPQ (Or.inr h)
      · rw [if_neg h]; exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (hPatt0 i) (q0 j)) (mul_nonneg (p0 i) (hQatt0 j)))
    linarith only [h1, h2]
  have lsum : ∑ i : I, P i = ∑ i, p i := by rw [Fintype.sum_sum_type]; simp [P]
  have rsum : ∑ j : I, Q j = ∑ j, q j := by rw [Fintype.sum_sum_type]; simp [Q]
  have lsumAtt : ∑ i : I, Patt i =
      ∑ i ∈ Finset.univ.filter (fun i => key ∈ (ka.slotLabel i).support), p i := by
    rw [Fintype.sum_sum_type]
    have hR : ∑ j : Option (Fin B.count), Patt (Sum.inr j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Patt, P]
    rw [hR, add_zero, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Patt, P, label, jointVelocityLabels]
  have rsumAtt : ∑ j : I, Qatt j =
      ∑ j ∈ Finset.univ.filter (fun j => key ∈ (kb.slotLabel j).support), q j := by
    rw [Fintype.sum_sum_type]
    have hL : ∑ i : Option (Fin A.count), Qatt (Sum.inl i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [Qatt, Q]
    rw [hL, zero_add, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Qatt, Q, label, jointVelocityLabels]
  unfold integerGramSourcePrice forcingResonancePrice
  calc
    ∑ i : I, ∑ j : I, ((if label i - label j = m then (2 : ℝ) ^ N * P i * Q j else 0) +
        (if label i + label j = m then (2 : ℝ) ^ N * P i * Q j else 0))
        ≤ ∑ i : I, ∑ j : I, (2 * (2 : ℝ) ^ N) * (Patt i * Q j + P i * Qatt j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => one i j
    _ = (2 * (2 : ℝ) ^ N) * ((∑ i : I, Patt i) * (∑ j : I, Q j) + (∑ i : I, P i) * (∑ j : I, Qatt j)) := by
          have hpull : ∑ i : I, ∑ j : I, (2 * (2 : ℝ) ^ N) * (Patt i * Q j + P i * Qatt j) =
              (2 * (2 : ℝ) ^ N) * ∑ i : I, ∑ j : I, (Patt i * Q j + P i * Qatt j) := by
            simp only [← Finset.mul_sum]
          rw [hpull]
          congr 1
          calc
            ∑ i : I, ∑ j : I, (Patt i * Q j + P i * Qatt j)
                = (∑ i : I, ∑ j : I, Patt i * Q j) + (∑ i : I, ∑ j : I, P i * Qatt j) := by
                  simp only [Finset.sum_add_distrib]
            _ = (∑ i : I, Patt i * ∑ j : I, Q j) + (∑ i : I, P i * ∑ j : I, Qatt j) := by
                  simp only [← Finset.mul_sum]
            _ = (∑ i : I, Patt i) * (∑ j : I, Q j) + (∑ i : I, P i) * (∑ j : I, Qatt j) := by
                  simp only [← Finset.sum_mul]
    _ = _ := by rw [lsum, rsum, lsumAtt, rsumAtt]

private lemma integerGramSourcePrice_attenuated_pays
    {A B : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
    (N : ℕ) {m : κ →₀ ℤ} {key : κ} (hkey : key ∈ m.support)
    (p : Option (Fin A.count) → ℝ) (q : Option (Fin B.count) → ℝ)
    (p0 : ∀ l, 0 ≤ p l) (q0 : ∀ l, 0 ≤ q l)
    {h δ τ w Cp Cq : ℝ} (hh : 0 < h) (hδ : 0 < δ) (hw : 0 ≤ w)
    {R T : ForcingSeedRate} {a b : ℕ}
    (u : R.Pays h δ τ a (∑ i, p i)) (v : T.Pays h δ τ b (∑ j, q j))
    (uAtt : w * (∑ i ∈ Finset.univ.filter (fun i => key ∈ (ka.slotLabel i).support), p i) ≤
      Cp * R.value h δ τ a)
    (vAtt : w * (∑ j ∈ Finset.univ.filter (fun j => key ∈ (kb.slotLabel j).support), q j) ≤
      Cq * T.value h δ τ b) :
    w * integerGramSourcePrice ka kb N p q m ≤
      (Cp + Cq) * (seedGramRate N R T).value h δ τ (a + b) := by
  have hraw := integerGramSourcePrice_attenuated_le ka kb N p q p0 q0 hkey
  have h1 := mul_le_mul_of_nonneg_left hraw hw
  have hRnn : 0 ≤ R.value h δ τ a := R.value_nonneg hh.le hδ.le τ a
  have hTnn : 0 ≤ T.value h δ τ b := T.value_nonneg hh.le hδ.le τ b
  have hSumP0 : 0 ≤ ∑ i, p i := Finset.sum_nonneg fun i _ => p0 i
  have hSumQ0 : 0 ≤ ∑ j, q j := Finset.sum_nonneg fun j _ => q0 j
  have hPattNN : 0 ≤ w * ∑ i ∈ Finset.univ.filter (fun i => key ∈ (ka.slotLabel i).support), p i :=
    mul_nonneg hw (Finset.sum_nonneg fun i _ => p0 i)
  have hQattNN : 0 ≤ w * ∑ j ∈ Finset.univ.filter (fun j => key ∈ (kb.slotLabel j).support), q j :=
    mul_nonneg hw (Finset.sum_nonneg fun j _ => q0 j)
  have hterm1 : (w * ∑ i ∈ Finset.univ.filter (fun i => key ∈ (ka.slotLabel i).support), p i) * (∑ j, q j) ≤
      (Cp * R.value h δ τ a) * T.value h δ τ b :=
    mul_le_mul uAtt v.bound hSumQ0 (hPattNN.trans uAtt)
  have hterm2 : (∑ i, p i) * (w * ∑ j ∈ Finset.univ.filter (fun j => key ∈ (kb.slotLabel j).support), q j) ≤
      R.value h δ τ a * (Cq * T.value h δ τ b) :=
    mul_le_mul u.bound vAtt hQattNN hRnn
  have hvalEq : (seedGramRate N R T).value h δ τ (a + b) =
      (2 * (2 : ℝ) ^ N) * (R.value h δ τ a * T.value h δ τ b) := by
    unfold seedGramRate
    rw [ForcingSeedRate.value_times _ T hh hδ τ a b,
      show a = 0 + a from (zero_add a).symm,
      ForcingSeedRate.value_times _ R hh hδ τ 0 a]
    simp [ForcingSeedRate.value, ForcingSeedRate.fixed]
    ring
  rw [hvalEq]
  calc
    w * integerGramSourcePrice ka kb N p q m
        ≤ w * ((2 * (2 : ℝ) ^ N) *
            ((∑ i ∈ Finset.univ.filter (fun i => key ∈ (ka.slotLabel i).support), p i) * (∑ j, q j) +
             (∑ i, p i) * (∑ j ∈ Finset.univ.filter (fun j => key ∈ (kb.slotLabel j).support), q j))) := h1
    _ = (2 * (2 : ℝ) ^ N) *
          ((w * ∑ i ∈ Finset.univ.filter (fun i => key ∈ (ka.slotLabel i).support), p i) * (∑ j, q j) +
           (∑ i, p i) * (w * ∑ j ∈ Finset.univ.filter (fun j => key ∈ (kb.slotLabel j).support), q j)) := by ring
    _ ≤ (2 * (2 : ℝ) ^ N) * ((Cp * R.value h δ τ a) * T.value h δ τ b + R.value h δ τ a * (Cq * T.value h δ τ b)) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
    _ = (Cp + Cq) * ((2 * (2 : ℝ) ^ N) * (R.value h δ τ a * T.value h δ τ b)) := by ring

/-- **Pigeonhole Attenuation for `quarticSourcePrice`** across all 3 stages `i : Fin 3`. -/
theorem quarticSourcePrice_attenuated_le
    {A B C : QuarticWeight n M} {pa : WeightCarrierTable A}
    {pb : WeightCarrierTable B} {pc : WeightCarrierTable C}
    (ka : LiftedWeightCarriers pa (κ →₀ ℤ))
    (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
    (kc : LiftedWeightCarriers pc (κ →₀ ℤ))
    (N : ℕ) (i : Fin 3) {m : κ →₀ ℤ} {key : κ} (hkey : key ∈ m.support)
    (a : Option (Fin A.count) → ℝ) (b : Option (Fin B.count) → ℝ) (c : Option (Fin C.count) → ℝ)
    {h δ τ w Ca Cb Cc : ℝ} (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ) (hw : 0 ≤ w)
    (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hCc : 0 ≤ Cc)
    {R₁ R₂ R₃ : ForcingSeedRate}
    (ua : (∀ l, 0 ≤ a l) ∧ R₁.Pays h δ τ 0 (∑ l, a l) ∧
      w * (∑ l ∈ Finset.univ.filter (fun l => key ∈ (ka.slotLabel l).support), a l) ≤ Ca * R₁.value h δ τ 0)
    (vb : 1 ≤ i.val → (∀ l, 0 ≤ b l) ∧ R₂.Pays h δ τ 1 (∑ l, b l) ∧
      w * (∑ l ∈ Finset.univ.filter (fun l => key ∈ (kb.slotLabel l).support), b l) ≤ Cb * R₂.value h δ τ 1)
    (wc : 2 ≤ i.val → (∀ l, 0 ≤ c l) ∧ R₃.Pays h δ τ 2 (∑ l, c l) ∧
      w * (∑ l ∈ Finset.univ.filter (fun l => key ∈ (kc.slotLabel l).support), c l) ≤ Cc * R₃.value h δ τ 2) :
    let Call := 2 * max Ca (max Cb Cc)
    w * quarticSourcePrice ka kb kc N a b c m i ≤
      Call * (quarticGramSeedRate N R₁ R₂ R₃ i).value h δ τ i.val := by
  intro Call
  have hCallNN : 0 ≤ Call := by dsimp only [Call]; positivity
  have hplus (X Y : ForcingSeedRate) (d : ℕ) :
      X.value h δ τ d + Y.value h δ τ d ≤ (X.plus Y).value h δ τ d := by
    have hx : X.Pays h δ τ d (X.value h δ τ d) := ⟨X.value_nonneg hh.le hδ.le τ d, le_rfl⟩
    have hy : Y.Pays h δ τ d (Y.value h δ τ d) := ⟨Y.value_nonneg hh.le hδ.le τ d, le_rfl⟩
    exact (hx.add hh small hδ hτ hy).bound
  fin_cases i
  · have h0 := integerGramSourcePrice_attenuated_pays ka ka N hkey a a ua.1 ua.1 hh hδ hw
      ua.2.1 ua.2.1 ua.2.2 ua.2.2
    have hC : Ca + Ca ≤ Call := by
      have : Ca ≤ max Ca (max Cb Cc) := le_max_left _ _
      dsimp only [Call]; linarith only [this]
    exact h0.trans (mul_le_mul_of_nonneg_right hC
      ((seedGramRate N R₁ R₁).value_nonneg hh.le hδ.le τ 0))
  · have b' := vb (by decide)
    have h1 := integerGramSourcePrice_attenuated_pays ka kb N hkey a b ua.1 b'.1 hh hδ hw
      ua.2.1 b'.2.1 ua.2.2 b'.2.2
    have h2 := integerGramSourcePrice_attenuated_pays kb ka N hkey b a b'.1 ua.1 hh hδ hw
      b'.2.1 ua.2.1 b'.2.2 ua.2.2
    have hC1 : Ca + Cb ≤ Call := by
      have h1' : Ca ≤ max Ca (max Cb Cc) := le_max_left _ _
      have h2' : Cb ≤ max Ca (max Cb Cc) := (le_max_left _ _).trans (le_max_right _ _)
      dsimp only [Call]; linarith only [h1', h2']
    have hC2 : Cb + Ca ≤ Call := by linarith only [hC1]
    change w * (integerGramSourcePrice ka kb N a b m + integerGramSourcePrice kb ka N b a m) ≤ _
    rw [mul_add]
    calc
      w * integerGramSourcePrice ka kb N a b m + w * integerGramSourcePrice kb ka N b a m
          ≤ Call * (seedGramRate N R₁ R₂).value h δ τ 1 + Call * (seedGramRate N R₂ R₁).value h δ τ 1 :=
            add_le_add (h1.trans (mul_le_mul_of_nonneg_right hC1 ((seedGramRate N R₁ R₂).value_nonneg hh.le hδ.le τ 1)))
              (h2.trans (mul_le_mul_of_nonneg_right hC2 ((seedGramRate N R₂ R₁).value_nonneg hh.le hδ.le τ 1)))
      _ = Call * ((seedGramRate N R₁ R₂).value h δ τ 1 + (seedGramRate N R₂ R₁).value h δ τ 1) := by ring
      _ ≤ Call * ((seedGramRate N R₁ R₂).plus (seedGramRate N R₂ R₁)).value h δ τ 1 :=
            mul_le_mul_of_nonneg_left (hplus _ _ 1) hCallNN
  · have b' := vb (by decide)
    have c' := wc (by decide)
    have h1 := integerGramSourcePrice_attenuated_pays ka kc N hkey a c ua.1 c'.1 hh hδ hw
      ua.2.1 c'.2.1 ua.2.2 c'.2.2
    have h2 := integerGramSourcePrice_attenuated_pays kc ka N hkey c a c'.1 ua.1 hh hδ hw
      c'.2.1 ua.2.1 c'.2.2 ua.2.2
    have h3 := integerGramSourcePrice_attenuated_pays kb kb N hkey b b b'.1 b'.1 hh hδ hw
      b'.2.1 b'.2.1 b'.2.2 b'.2.2
    have hCac : Ca + Cc ≤ Call := by
      have h1' : Ca ≤ max Ca (max Cb Cc) := le_max_left _ _
      have h2' : Cc ≤ max Ca (max Cb Cc) := (le_max_right _ _).trans (le_max_right _ _)
      dsimp only [Call]; linarith only [h1', h2']
    have hCca : Cc + Ca ≤ Call := by linarith only [hCac]
    have hCbb : Cb + Cb ≤ Call := by
      have h1' : Cb ≤ max Ca (max Cb Cc) := (le_max_left _ _).trans (le_max_right _ _)
      dsimp only [Call]; linarith only [h1']
    change w * (integerGramSourcePrice ka kc N a c m + integerGramSourcePrice kc ka N c a m +
      integerGramSourcePrice kb kb N b b m) ≤ _
    rw [mul_add, mul_add]
    have hac : w * integerGramSourcePrice ka kc N a c m + w * integerGramSourcePrice kc ka N c a m ≤
        Call * ((seedGramRate N R₁ R₃).plus (seedGramRate N R₃ R₁)).value h δ τ 2 := by
      calc
        _ ≤ Call * (seedGramRate N R₁ R₃).value h δ τ 2 + Call * (seedGramRate N R₃ R₁).value h δ τ 2 :=
              add_le_add (h1.trans (mul_le_mul_of_nonneg_right hCac ((seedGramRate N R₁ R₃).value_nonneg hh.le hδ.le τ 2)))
                (h2.trans (mul_le_mul_of_nonneg_right hCca ((seedGramRate N R₃ R₁).value_nonneg hh.le hδ.le τ 2)))
        _ = Call * ((seedGramRate N R₁ R₃).value h δ τ 2 + (seedGramRate N R₃ R₁).value h δ τ 2) := by ring
        _ ≤ Call * ((seedGramRate N R₁ R₃).plus (seedGramRate N R₃ R₁)).value h δ τ 2 :=
              mul_le_mul_of_nonneg_left (hplus _ _ 2) hCallNN
    have hbb : w * integerGramSourcePrice kb kb N b b m ≤ Call * (seedGramRate N R₂ R₂).value h δ τ 2 :=
      h3.trans (mul_le_mul_of_nonneg_right hCbb ((seedGramRate N R₂ R₂).value_nonneg hh.le hδ.le τ 2))
    calc
      _ ≤ Call * ((seedGramRate N R₁ R₃).plus (seedGramRate N R₃ R₁)).value h δ τ 2 +
          Call * (seedGramRate N R₂ R₂).value h δ τ 2 := add_le_add hac hbb
      _ = Call * (((seedGramRate N R₁ R₃).plus (seedGramRate N R₃ R₁)).value h δ τ 2 +
          (seedGramRate N R₂ R₂).value h δ τ 2) := by ring
      _ ≤ Call * (((seedGramRate N R₁ R₃).plus (seedGramRate N R₃ R₁)).plus (seedGramRate N R₂ R₂)).value h δ τ 2 :=
            mul_le_mul_of_nonneg_left (hplus _ _ 2) hCallNN

/-- Helper: filtering `Option (Fin W.weight.count)` by `key ∈ slotLabel` agrees with filtering
`Fin W.weight.count` by `key ∈ W.label` (since `slotLabel none = 0`). -/
theorem sum_filter_option_slotLabel_eq
    (W : MixedPhysicalWeight κ n M) (φ : κ → E n → ℝ) («λ₀» : κ → ℝ)
    (key : κ) (f : Option (Fin W.weight.count) → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Option (Fin W.weight.count) =>
        key ∈ ((W.carriers φ «λ₀»).slotLabel i).support), f i) =
    (∑ a ∈ Finset.univ.filter (fun a : Fin W.weight.count => key ∈ (W.label a).support), f (some a)) := by
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_option]
  have hnone : key ∉ ((W.carriers φ «λ₀»).slotLabel none).support := by
    simp [LiftedWeightCarriers.slotLabel]
  simp only [hnone, ↓reduceIte, zero_add]
  rfl

/-- **Attenuated Folded-Source Seed at Singleton `{z}`**:
Combines `quarticFoldedSourceRows_prepaid_seed` with `quarticSourcePrice_attenuated_le` (for both
`m` and `-m`, since `(-m).support = m.support`!) to yield `IntegerReturnInput Ω {z} K ell N seed`
with BOTH `rate.Pays h δ τ i.val seed` AND `w * seed ≤ (2 * max Ca (max Cb Cc)) * rate.value`! -/
theorem quarticFoldedSourceRows_attenuated_seed
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    {A B C : QuarticWeight n M} {pa : WeightCarrierTable A}
    {pb : WeightCarrierTable B} {pc : WeightCarrierTable C}
    (ka : LiftedWeightCarriers pa (κ →₀ ℤ))
    (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
    (kc : LiftedWeightCarriers pc (κ →₀ ℤ))
    (e ob : OpenPartialHomeomorph M (E n)) {m : κ →₀ ℤ} {key : κ} (hkey : key ∈ m.support)
    (i : Fin 3) (mask : E n → ℝ)
    (N : ℕ) (ell : Pos) (one : (ell : ℝ) ≤ 1) (U Ω Z K : Set (E n))
    (openU : IsOpen U) (openΩ : IsOpen Ω) (inside : Z ⊆ Ω)
    (a : Option (Fin A.count) → ℝ) (b : Option (Fin B.count) → ℝ) (c : Option (Fin C.count) → ℝ)
    (T : ℝ≥0) (P : ℝ) (cutoff : ForcingJet N ell Ω Z mask P) (off : ∀ y ∈ Ω, y ∉ K → mask y = 0)
    (cut R₁ R₂ R₃ : ForcingSeedRate)
    {h δ τ w Ca Cb Cc : ℝ} (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    (hw : 0 ≤ w) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hCc : 0 ≤ Cc)
    (maskPaid : cut.Pays h δ τ 0 P) :
    let R := (ob : M → E n) ∘ (e.symm : E n → M)
    let Q := quarticSourcePrice ka kb kc N a b c
    let seed := (2 : ℝ) ^ N * P * (‖integerFeedbackStressRead j‖ *
      (forcingTransitionPrice (T : ℝ) N * (Q m i + Q (-m) i)))
    let rate := foldedPhysicalSeedRate j N T cut R₁ R₂ R₃ i
    let Call := 2 * max Ca (max Cb Cc)
    ContDiffOn ℝ ∞ R Ω → MapsTo R Ω U →
    (∀ z ∈ Z, ∀ k, 1 ≤ k → k ≤ N + 1 → ‖iteratedFDeriv ℝ k R z‖ ≤ (T : ℝ) ^ k) →
    FullVelocityJetTable pa ob N ell U (R '' Z) a →
    R₁.Pays h δ τ 0 (∑ l, a l) →
    w * (∑ l ∈ Finset.univ.filter (fun l => key ∈ (ka.slotLabel l).support), a l) ≤ Ca * R₁.value h δ τ 0 →
    (1 ≤ i.val → FullVelocityJetTable pb ob N ell U (R '' Z) b ∧
      R₂.Pays h δ τ 1 (∑ l, b l) ∧
      w * (∑ l ∈ Finset.univ.filter (fun l => key ∈ (kb.slotLabel l).support), b l) ≤ Cb * R₂.value h δ τ 1) →
    (2 ≤ i.val → FullVelocityJetTable pc ob N ell U (R '' Z) c ∧
      R₃.Pays h δ τ 2 (∑ l, c l) ∧
      w * (∑ l ∈ Finset.univ.filter (fun l => key ∈ (kc.slotLabel l).support), c l) ≤ Cc * R₃.value h δ τ 2) →
    IntegerReturnInput Ω Z K ell N seed (quarticFoldedSourceRows j ka kb kc e ob m i mask) ∧
      rate.Pays h δ τ i.val seed ∧
      w * seed ≤ Call * rate.value h δ τ i.val := by
  intro R Q seed rate Call reg maps transition first aMass aAtt second third
  have hbase := quarticFoldedSourceRows_prepaid_seed j ka kb kc e ob m i mask N ell one U Ω Z K
    openU openΩ inside a b c T P cutoff off cut R₁ R₂ R₃ hh small hδ hτ maskPaid
    reg maps transition first aMass (fun hi => ⟨(second hi).1, (second hi).2.1⟩)
    (fun hi => ⟨(third hi).1, (third hi).2.1⟩)
  refine ⟨hbase.1, hbase.2, ?_⟩
  have hkeyNeg : key ∈ (-m).support := by simpa only [Finsupp.support_neg] using hkey
  have hQm := quarticSourcePrice_attenuated_le ka kb kc N i hkey a b c hh small hδ hτ hw hCa hCb hCc
    ⟨fun l => (first l).1.budget.2.1, aMass, aAtt⟩
    (fun hi => ⟨fun l => ((second hi).1 l).1.budget.2.1, (second hi).2.1, (second hi).2.2⟩)
    (fun hi => ⟨fun l => ((third hi).1 l).1.budget.2.1, (third hi).2.1, (third hi).2.2⟩)
  have hQneg := quarticSourcePrice_attenuated_le ka kb kc N i hkeyNeg a b c hh small hδ hτ hw hCa hCb hCc
    ⟨fun l => (first l).1.budget.2.1, aMass, aAtt⟩
    (fun hi => ⟨fun l => ((second hi).1 l).1.budget.2.1, (second hi).2.1, (second hi).2.2⟩)
    (fun hi => ⟨fun l => ((third hi).1 l).1.budget.2.1, (third hi).2.1, (third hi).2.2⟩)
  let Cst := (2 : ℝ) ^ N * ‖integerFeedbackStressRead j‖ * forcingTransitionPrice (T : ℝ) N
  have ht0 : 0 ≤ forcingTransitionPrice (T : ℝ) N := by unfold forcingTransitionPrice packetTransportPrice; positivity
  have hc0 : 0 ≤ Cst := mul_nonneg (mul_nonneg (by positivity) (ContinuousLinearMap.opNorm_nonneg _)) ht0
  have hfixed : (ForcingSeedRate.fixed Cst.toNNReal).value h δ τ 0 = Cst := by
    simp [ForcingSeedRate.value, ForcingSeedRate.fixed, Real.coe_toNNReal _ hc0]
  have hplusQ :
      (quarticGramSeedRate N R₁ R₂ R₃ i).value h δ τ i.val +
        (quarticGramSeedRate N R₁ R₂ R₃ i).value h δ τ i.val ≤
      ((quarticGramSeedRate N R₁ R₂ R₃ i).plus (quarticGramSeedRate N R₁ R₂ R₃ i)).value h δ τ i.val := by
    have hq : (quarticGramSeedRate N R₁ R₂ R₃ i).Pays h δ τ i.val
        ((quarticGramSeedRate N R₁ R₂ R₃ i).value h δ τ i.val) :=
      ⟨(quarticGramSeedRate N R₁ R₂ R₃ i).value_nonneg hh.le hδ.le τ i.val, le_rfl⟩
    exact (hq.add hh small hδ hτ hq).bound
  have hrateVal : rate.value h δ τ i.val =
      Cst * cut.value h δ τ 0 *
        ((quarticGramSeedRate N R₁ R₂ R₃ i).plus (quarticGramSeedRate N R₁ R₂ R₃ i)).value h δ τ i.val := by
    calc
      rate.value h δ τ i.val
          = ((ForcingSeedRate.fixed Cst.toNNReal).times cut).value h δ τ 0 *
              ((quarticGramSeedRate N R₁ R₂ R₃ i).plus (quarticGramSeedRate N R₁ R₂ R₃ i)).value h δ τ i.val := by
            dsimp only [rate, foldedPhysicalSeedRate]
            simpa only [zero_add] using
              ForcingSeedRate.value_times ((ForcingSeedRate.fixed Cst.toNNReal).times cut)
                ((quarticGramSeedRate N R₁ R₂ R₃ i).plus (quarticGramSeedRate N R₁ R₂ R₃ i))
                hh hδ τ 0 i.val
      _ = Cst * cut.value h δ τ 0 *
            ((quarticGramSeedRate N R₁ R₂ R₃ i).plus (quarticGramSeedRate N R₁ R₂ R₃ i)).value h δ τ i.val := by
            have htimes :
                ((ForcingSeedRate.fixed Cst.toNNReal).times cut).value h δ τ 0 =
                  (ForcingSeedRate.fixed Cst.toNNReal).value h δ τ 0 * cut.value h δ τ 0 := by
              simpa only [zero_add] using
                ForcingSeedRate.value_times (ForcingSeedRate.fixed Cst.toNNReal) cut hh hδ τ 0 0
            rw [htimes, hfixed]
  have hCallNN : 0 ≤ Call := by dsimp only [Call]; positivity
  have hcutNN : 0 ≤ cut.value h δ τ 0 := cut.value_nonneg hh.le hδ.le τ 0
  have hQsumNN : 0 ≤ w * Q m i + w * Q (-m) i :=
    add_nonneg (mul_nonneg hw (quarticSourcePrice_pays ka kb kc N i m a b c hh small hδ hτ
      ⟨fun l => (first l).1.budget.2.1, aMass⟩
      (fun hi => ⟨fun l => ((second hi).1 l).1.budget.2.1, (second hi).2.1⟩)
      (fun hi => ⟨fun l => ((third hi).1 l).1.budget.2.1, (third hi).2.1⟩)).nonneg)
      (mul_nonneg hw (quarticSourcePrice_pays ka kb kc N i (-m) a b c hh small hδ hτ
        ⟨fun l => (first l).1.budget.2.1, aMass⟩
        (fun hi => ⟨fun l => ((second hi).1 l).1.budget.2.1, (second hi).2.1⟩)
        (fun hi => ⟨fun l => ((third hi).1 l).1.budget.2.1, (third hi).2.1⟩)).nonneg)
  rw [hrateVal]
  calc
    w * seed = (Cst * P) * (w * Q m i + w * Q (-m) i) := by dsimp only [seed, Cst]; ring
    _ ≤ (Cst * cut.value h δ τ 0) * (Call *
          ((quarticGramSeedRate N R₁ R₂ R₃ i).plus (quarticGramSeedRate N R₁ R₂ R₃ i)).value h δ τ i.val) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left maskPaid.bound hc0) ?_ hQsumNN (mul_nonneg hc0 hcutNN)
          calc
            w * Q m i + w * Q (-m) i
                ≤ Call * (quarticGramSeedRate N R₁ R₂ R₃ i).value h δ τ i.val +
                  Call * (quarticGramSeedRate N R₁ R₂ R₃ i).value h δ τ i.val := add_le_add hQm hQneg
            _ = Call * ((quarticGramSeedRate N R₁ R₂ R₃ i).value h δ τ i.val +
                  (quarticGramSeedRate N R₁ R₂ R₃ i).value h δ τ i.val) := by ring
            _ ≤ Call * ((quarticGramSeedRate N R₁ R₂ R₃ i).plus (quarticGramSeedRate N R₁ R₂ R₃ i)).value h δ τ i.val :=
                  mul_le_mul_of_nonneg_left hplusQ hCallNN
    _ = Call * (Cst * cut.value h δ τ 0 *
          ((quarticGramSeedRate N R₁ R₂ R₃ i).plus (quarticGramSeedRate N R₁ R₂ R₃ i)).value h δ τ i.val) := by ring

end PigeonholeFoldedSource

/-! ## Section 3: Pointwise Local-Germ Elliptic Attenuation on Any Subset `Z ⊆ D₀.samples` -/

section SubsetGermVelocity

variable {κ «ι» J S V M : Type*} {n q : ℕ}
  [DecidableEq κ] [Fintype J] [DecidableEq J] [Fintype «ι»]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "Word" => MixedIntegerWord κ «ι» S V n q

/-- **Pointwise / Subset Local-Germ Native Velocity Price**:
Identical to `exists_rawWord_native_velocity_price_of_germ`, except the forcing input and output
`ForcingJet` are evaluated on ANY subset `Z ⊆ «D».samples` (in particular singleton `{z_a}`) with
ANY attenuated `seedZ ≥ 0`, WITHOUT requiring `«D».outerBody ⊆ Z`! -/
theorem exists_rawWord_native_velocity_price_of_germ_on_subset
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (basisX : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (R : MixedInverseRates) (m L : ℕ) (det : ℝ≥0) :
    ∃ gain : ℝ, ∃ slot : ForcingSeedRate, 1 ≤ gain ∧ slot.loss = (m + 2 : ℕ) ∧
      ∀ («D» : Word) (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
      (G : M → Y), ContMDiff IM 𝓘(ℝ, Y) ∞ G → ∀ (μ h δ : ℝ), |μ| ≤ 1 →
      ∀ (hh : 0 < h), 0 < δ →
      let w := h ^ «D».exponent
      δ ≤ w → w ≤ 1 → δ ^ (1 / 2 : ℝ) ≤ (det : ℝ) * «D».determinant →
      gain * (w / (Real.sqrt w * «D».determinant)) ≤ 1 →
      ∀ raw : R.words j basisX basis «D» e G μ h (m + 3 + L),
      let ell : Pos := ⟨Real.sqrt w, Real.sqrt_pos.2 (Real.rpow_pos_of_pos hh _)⟩
      let geo := «D».geometry j e G μ h
      let A := fun d : Fin (L + 1) => (geo.envelopes «D».forcing d.val).1
      let B := fun d : Fin (L + 1) => (geo.envelopes «D».forcing d.val).2
      ∀ (Z : Set X), Z ⊆ «D».samples →
      ∀ (seedZ : ℝ), 0 < seedZ →
      IntegerReturnInput «D».domain Z «D».outerBody ell (m + 3 + L) seedZ «D».forcing →
      ∃ fee : ℝ, 0 ≤ fee ∧ fee ≤ (slot.coefficient : ℝ) * δ ^ (-3 / 2 : ℝ) * seedZ ∧
        ∀ (W : QuarticWeight n M) (tab : WeightCarrierTable W) (i : Fin W.count),
        tab.phase i = materialIntegerPhase «D».label «D».phase «D».wavelength →
        (∀ y ∈ «D».domain, ∀ c : Fin (criticalDim n),
          (fun z => (W.realField i (e.symm z) c : ℂ) + Complex.I * (W.imagField i (e.symm z) c : ℂ))
            =ᶠ[𝓝 y] fun z => tab.phase i z * integerComplexEnvelope (∑ d, A d) (∑ d, B d) c z) →
        ForcingJet (m + 2) ell «D».domain Z (fun z => (fullIntegerVelocityOperators tab e z (some i)).1) fee ∧
        ForcingJet (m + 2) ell «D».domain Z (fun z => (fullIntegerVelocityOperators tab e z (some i)).2) fee := by
  classical
  obtain ⟨gain, hgain, ledger⟩ := exists_integerReturn_geometry_budget («ι» := κ) (k := q) j basisX basis m L
    R.phase R.phaseJet R.shapeJet R.kernel R.rightInverse R.frame R.strength R.immersion R.position
    R.phase.2 R.phaseJet.2 R.shapeJet.2 R.kernel.2 R.rightInverse.2 R.frame.2 R.strength.2 R.immersion.2 R.position.2
  obtain ⟨shape, _, select⟩ := mixed_integer_carrier_physical_packet_weighted_position_velocity
    («ι» := κ) (F := V) (J := J) (p := criticalDim n) (k := q) j
  obtain ⟨adj, _, _, book⟩ := select basisX basis (m + 2)
    R.phase R.phaseJet R.shapeJet R.kernel R.rightInverse 1 R.frame R.strength R.immersion R.position
    R.phase.2 R.phaseJet.2 R.shapeJet.2 R.kernel.2 R.rightInverse.2 zero_le_one
    R.frame.2 R.strength.2 R.immersion.2 R.position.2
  let N_env := m + 2 + 1
  let Kj := ‖contractionKernelCovectorOperator j.toLinearMap‖
  let K₀ := 4 * Kj * (R.phase : ℝ)
  let M₀ := 4 * Kj * (R.phaseJet : ℝ) + shape * (R.shapeJet : ℝ)
  let W_b := ∑ l, ‖basisX l‖
  let L_b := W_b * (Fintype.card J : ℝ) * adj * (R.kernel : ℝ)
  let b_b := max L_b ((R.rightInverse : ℝ) * (K₀ * L_b + 1))
  let tan := (2 : ℝ) ^ N_env * GlobalEmbedding.Continuation.slowInverseMajorant 1 (b_b * M₀) N_env * b_b * 1
  let nor := (2 : ℝ) ^ N_env * (R.frame : ℝ) * ((2 : ℝ) ^ N_env * (R.strength : ℝ) * tan)
  let gram := (2 : ℝ) ^ N_env * (R.position : ℝ) *
    GlobalEmbedding.Continuation.slowInverseMajorant (R.immersion : ℝ)⁻¹ ((2 : ℝ) ^ N_env * (R.position : ℝ) ^ 2) N_env
  let ct := (2 : ℝ) ^ N_env * gram * tan
  let Ct : ℝ≥0 := ⟨|ct|, abs_nonneg _⟩
  let Cn : ℝ≥0 := ⟨|nor|, abs_nonneg _⟩
  let P_ph : ℝ≥0 := max R.phase R.phaseJet
  refine ⟨gain, mixedVelocitySeedRate (m + 2) L P_ph Ct Cn det, hgain, rfl, ?_⟩
  intro «D» e he G smoothG μ h δ hμ hh hδ w dw w1 floor small raw ell geo A B Z hZ seedZ hseedZ hinputZ
  have hΔ : 0 < «D».determinant := by
    by_contra! bad
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos det.2 bad))
      ((Real.rpow_pos_of_pos hδ (1 / 2 : ℝ)).trans_le floor)
  have hw : 0 < w := hδ.trans_le dw
  have hsmallW : w ≤ (ell : ℝ) := by
    change w ≤ Real.sqrt w
    have sq := Real.sq_sqrt hw.le
    nlinarith [Real.sqrt_nonneg w, mul_nonneg hw.le (sub_nonneg.mpr w1)]
  have hZdom : Z ⊆ «D».domain := hZ.trans raw.sample
  have hreg : ContDiffOn ℝ ∞ geo.reference «D».domain :=
    ((smoothG.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono raw.inChart
  let ratio := gain * (w / ((ell : ℝ) * «D».determinant))
  let ep := (|μ| * w * (Ct : ℝ) + (Cn : ℝ)) / «D».determinant
  let p (d : Fin (L + 1)) := ratio ^ d.val * seedZ * ep
  let amp (d : Fin (L + 1)) := w⁻¹ * p d
  let der (d : Fin (L + 1)) := (ell : ℝ)⁻¹ * p d
  let N := m + 2
  have hphase (l : κ) (hl : l ∈ «D».label.support) : ForcingJet N ell «D».domain Z (fderiv ℝ («D».phase l)) P_ph := by
    apply ForcingJet.derivative raw.openDomain (raw.phaseSmooth l hl) P_ph.2
    intro k hk z hz
    cases k with
    | zero =>
      rw [pow_zero, one_mul, zero_add, norm_iteratedFDeriv_one]
      exact (raw.phaseValue z (hZ hz) l hl).trans (le_max_left _ _)
    | succ k =>
      have result := raw.phaseJet (k + 1) (by omega) (by dsimp [N] at hk; omega) z (hZ hz) l hl
      exact result.trans ((mul_le_of_le_one_right R.phaseJet.2 raw.determinant_le_one).trans (le_max_right _ _))
  have henv (d : Fin (L + 1)) : ForcingEnvelopePrices N ell «D».domain Z w (A d) (B d) (amp d) (der d) := by
    have hsource := ledger (ell : ℝ) «D».determinant ell.property hΔ raw.determinant_le_one
      «D».domain Z raw.openDomain hZdom «D».label «D».phase «D».wavelength w hw hsmallW
      raw.fastest raw.mass raw.phaseSmooth
      (fun y hy => raw.phaseValue y (hZ hy))
      (fun i hi1 hi2 y hy => raw.phaseJet i hi1 hi2 y (hZ hy))
      geo.reference μ «D».H «D».B «D».frame «D».strength hreg raw.immersion
      (fun y hy => raw.reserve y (hZ hy))
      (fun i hi y hy => raw.position i hi y (hZ hy))
      raw.positive raw.surj raw.shape raw.rowSmooth
      (fun k hk1 hk2 x hx => raw.rowJet k hk1 hk2 x (hZ hx))
      raw.frameSmooth raw.strengthSmooth «D».center «D».kernel raw.inKernel raw.det
      (fun x hx => raw.kernelValue x (hZ hx))
      (fun x hx => raw.inverseValue x (hZ hx))
      (fun i hi x hx => raw.frameJet i hi x (hZ hx))
      «D».outerBody raw.compact.isClosed «D».forcing seedZ hseedZ hinputZ
      d.val (Nat.le_of_lt_succ d.isLt)
    let s := ratio ^ d.val * seedZ
    have hs : 0 < s := mul_pos (pow_pos (mul_pos (zero_lt_one.trans_le hgain)
      (div_pos hw (mul_pos ell.property hΔ))) _) hseedZ
    have hincoming : IntegerReturnInput «D».domain Z «D».outerBody ell (m + 2 + 1) s (geo.rows «D».forcing d.val) :=
      ⟨hsource.1, hsource.2.1, hsource.2.2.1, fun k hk => hsource.2.2.2 k (by omega)⟩
    let T := geo.rows «D».forcing d.val
    let unitT := s⁻¹ • T
    let unitPQ := integerCarrierEnvelopes j («D».xi w) «D».H «D».B «D».frame «D».strength geo.reference μ w unitT
    have hnorm := hincoming.normalize raw.openDomain hZdom hs
    have hactual := book (ell : ℝ) «D».determinant ell.property hΔ raw.determinant_le_one
      «D».domain Z raw.openDomain hZdom «D».label «D».phase «D».wavelength w hw hsmallW
      raw.fastest raw.mass raw.phaseSmooth
      (fun y hy => raw.phaseValue y (hZ hy))
      (fun i hi1 hi2 y hy => raw.phaseJet i hi1 (hi2.trans (by omega)) y (hZ hy))
      geo.reference μ «D».H «D».B unitT.1 unitT.2 «D».frame «D».strength hreg raw.immersion
      (fun y hy => raw.reserve y (hZ hy))
      (fun i hi y hy => raw.position i (hi.trans (by omega)) y (hZ hy))
      raw.positive raw.surj raw.shape raw.rowSmooth
      (fun k hk1 hk2 x hx => raw.rowJet k hk1 (hk2.trans (by omega)) x (hZ hx))
      hnorm.1 hnorm.2.1 raw.frameSmooth raw.strengthSmooth «D».center «D».kernel raw.inKernel raw.det
      (fun x hx => raw.kernelValue x (hZ hx))
      (fun x hx => raw.inverseValue x (hZ hx))
      (fun k hk z hz => ⟨(hnorm.2.2.2 k hk z hz).1, (hnorm.2.2.2 k hk z hz).2,
        raw.frameJet k (hk.trans (by omega)) z (hZ hz)⟩)
    have hnegRow (u : StrongDual ℝ S) : (-1 : ℝ) • u = -u := by ext v; change (-1 : ℝ) * u v = -(u v); ring
    have hmkJet (P_f : X → Y) (hsmooth : ContDiffOn ℝ ∞ P_f «D».domain)
        (hjet : ∀ k ≤ N_env, ∀ z ∈ Z, (ell : ℝ) ^ k * ‖iteratedFDeriv ℝ k P_f z‖ ≤ (|μ| * w * ct + nor) / «D».determinant) :
        ForcingJet N_env ell «D».domain Z P_f ep := by
      have hep0 : 0 ≤ ep := div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hw.le) Ct.2) Cn.2) hΔ.le
      refine ⟨hsmooth, hsmooth.of_le (by simp), hep0, fun k hk z hz => ?_⟩
      exact (hjet k hk z hz).trans (div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left (le_abs_self ct) (mul_nonneg (abs_nonneg _) hw.le)) (le_abs_self nor)) hΔ.le)
    have hcore : ForcingJet N_env ell «D».domain Z unitPQ.1 ep ∧ ForcingJet N_env ell «D».domain Z unitPQ.2 ep := by
      constructor
      · apply hmkJet
        · simpa only [unitPQ, integerCarrierEnvelopes, integerCarrierEnvelopeAt, integerReturnCovectors,
            MixedIntegerWord.xi, LinearIsometryEquiv.apply_symm_apply, hnegRow, one_smul] using hactual.1
        · intro k hk z hz
          simpa only [unitPQ, integerCarrierEnvelopes, integerCarrierEnvelopeAt, integerReturnCovectors,
            MixedIntegerWord.xi, LinearIsometryEquiv.apply_symm_apply, hnegRow, one_smul] using
            (hactual.2.2.2.2.1 k hk z hz).1
      · apply hmkJet
        · simpa only [unitPQ, integerCarrierEnvelopes, integerCarrierEnvelopeAt, integerReturnCovectors,
            MixedIntegerWord.xi, LinearIsometryEquiv.apply_symm_apply, hnegRow, one_smul] using hactual.2.1
        · intro k hk z hz
          simpa only [unitPQ, integerCarrierEnvelopes, integerCarrierEnvelopeAt, integerReturnCovectors,
            MixedIntegerWord.xi, LinearIsometryEquiv.apply_symm_apply, hnegRow, one_smul] using
            (hactual.2.2.2.2.1 k hk z hz).2.1
    have hinvert (z : X) (hz : z ∈ «D».domain) : Function.Bijective (geo.mixed z) := by
      apply integerFeedback_bijective_of_reading basisX basis («D».kernel.fiberEquiv z (raw.inKernel hz)) (geo.mixed z)
      have hsame : (fun i l => geo.mixed z (basisX l) («D».kernel.fiberEquiv z (raw.inKernel hz) (basis i)) : Matrix J J ℝ) =
          fun i l => coordinatePencilOperator j («D».xi w z) (ContinuousLinearMap.id ℝ S) (basisX l)
            («D».kernel.inclusion z (basis i)) := by
        funext i l
        change mixedStressCovector j («D».xi w z) (basisX l) («D».kernel.fiberEquiv z (raw.inKernel hz) (basis i) : S) =
          mixedStressCovector j («D».xi w z) (basisX l) («D».kernel.inclusion z (basis i))
        rw [«D».kernel.inclusion_eq z (raw.inKernel hz) (basis i)]
      have hdetEq := congrArg (fun M_m : Matrix J J ℝ => M_m.det) hsame
      exact fun hzero => (abs_pos.mp (hΔ.trans_le (raw.det z hz))) (hdetEq.symm.trans hzero)
    have hrestore : s • unitT = T := by dsimp only [unitT]; rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    have hsame (z : X) (hz : z ∈ «D».domain) : (A d) z = s • unitPQ.1 z ∧ (B d) z = s • unitPQ.2 z := by
      have h1 := integerCarrierEnvelopes_source_smul j («D».xi w) «D».H «D».B «D».frame «D».strength geo.reference μ w
        unitT s (hinvert z hz)
      rw [hrestore] at h1
      exact h1
    have hre := ForcingJet.scale raw.openDomain hZdom s hcore.1
    have him := ForcingJet.scale raw.openDomain hZdom s hcore.2
    rw [abs_of_pos hs] at hre him
    exact ForcingEnvelopePrices.of_slow_jets raw.openDomain hZdom hw
      (ForcingJet.congr raw.openDomain hZdom hre (fun z hz => (hsame z hz).1))
      (ForcingJet.congr raw.openDomain hZdom him (fun z hz => (hsame z hz).2))
  let phaseSum := ∑ l ∈ «D».label.support, |(«D».label l : ℝ) * (w / «D».wavelength l)| * (P_ph : ℝ)
  let fee := (∑ d, der d) + (2 : ℝ) ^ N * phaseSum * (∑ d, amp d)
  have hzero : 0 ≤ phaseSum := Finset.sum_nonneg fun l _ => mul_nonneg (abs_nonneg _) P_ph.2
  have hpBound := forcingSeed_phase_sum «D».label «D».wavelength hw P_ph.2 raw.fastest raw.mass
  have hgain0 : 0 ≤ ratio := mul_nonneg (zero_le_one.trans hgain) (div_nonneg hw.le (mul_nonneg ell.property.le hΔ.le))
  have hsummed : ForcingEnvelopePrices N ell «D».domain Z w (∑ d, A d) (∑ d, B d) (∑ d, amp d) (∑ d, der d) :=
    ForcingEnvelopePrices.sum raw.openDomain hZdom w Finset.univ A B amp der (fun d _ => henv d)
  have hamp0 : 0 ≤ ∑ d, amp d := hsummed.amplitudeReal.budget.2.1
  have hfeeBound : fee ≤ ((mixedVelocitySeedRate N L P_ph Ct Cn det).coefficient : ℝ) * δ ^ (-3 / 2 : ℝ) * seedZ := by
    have hbase := forcingSeed_return_velocity_sum N L hδ dw w1 hΔ det.2 floor Ct.2 Cn.2 hμ hzero
      hseedZ.le ratio hgain0 small
    have hcoeff : (1 + (2 : ℝ) ^ N * phaseSum) * ((L + 1 : ℕ) : ℝ) * (((Ct : ℝ) + (Cn : ℝ)) * (det : ℝ)) ≤
        ((mixedVelocitySeedRate N L P_ph Ct Cn det).coefficient : ℝ) := by
      change _ ≤ (((1 + (2 : ℝ≥0) ^ N * (4 * P_ph)) * ((L + 1 : ℕ) : ℝ≥0) * ((Ct + Cn) * det) : ℝ≥0) : ℝ)
      push_cast
      gcongr <;> first | exact hpBound | positivity
    exact hbase.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hδ.le _)) hseedZ.le)
  refine ⟨fee, add_nonneg hsummed.derivative_nonneg (mul_nonneg (mul_nonneg (by positivity) hzero) hamp0), hfeeBound, ?_⟩
  intro W tab i same placed
  exact fullIntegerVelocityOperators_of_envelope_germ tab e he i «D».label «D».phase «D».wavelength w hw same
    raw.fastest N ell «D».domain Z raw.openDomain hZdom raw.inChart (∑ d, A d) (∑ d, B d)
    (fun _ => (P_ph : ℝ)) _ _ hsummed raw.phaseSmooth hphase placed

end SubsetGermVelocity

/-! ## Section 4: `EnlargedBand0AttenuatedHarmonicReceipts` & Pointwise Attenuated Mode Window -/

section AttenuatedReceiptsAndModeWindow

variable {«ι» Cut M : Type*} {S : Type} {n q : ℕ} [DecidableEq Cut] [Fintype Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- **Attenuated Single-Letter Band-0 Harmonic Receipts**:
Strengthens `EnlargedBand0HighOrderHarmonicReceipts` with pointwise `(keyAttenWeight ... y) ^ (-P_mom)`
velocity decay on every single-letter mode `a` (`(lab a).support.card ≤ 1`), matching W3's
`RegisteredProfileCosts J_out P_mom` output verbatim. -/
def EnlargedBand0AttenuatedHarmonicReceipts
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    {U V Z : Weight} {t : Fin 2}
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
    (origin : «ι» → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (R_harm : ℝ≥0)
    (keyOwner : Reg → «ι») (keyCenter : Reg → E n) (keyScale : Reg → Pos) (P_mom : ℕ)
    (J₂ : ℕ) (fixed growth : ℝ≥0) : Prop :=
  let live := site.withMaterialPhases phase wave
  let depthₛ := nativeGridFeedbackDepth n r
  let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
  let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
  let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
  let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
  let tauₛ := parsₛ.β + parsₛ.η
  let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ pricesₛ
    (nativeGridCountRate «ι» n)
  let sourceₛ := (bookₛ.1 t.castSucc).positiveRate
  ∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
    let c := mixedGridCell A.spectrum.labels a
    let o := A.spectrum.origin c
    ∃ (owner : «ι») (domain sample : Set X) (u : Pos) (f : ℝ),
      let e := site.chart owner
      let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase owner) (live.wavelength owner)
      IsOpen domain ∧ sample ⊆ domain ∧ domain ⊆ e.target ∧
      e.symm '' sample ⊆ site.window owner ∧
      (∀ y ∈ tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField,
        site.chart o y ∈ Metric.closedBall (nativeGridCenter (origin o) mesh (cellIdx c))
          ((R_harm : ℝ) * (mesh : ℝ) * site.amplitude ^ (-parsₛ.β))) ∧
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' sample ∧
      site.amplitude ^ blockExponent r ≤ 2 * (u : ℝ) ^ 2 ∧
      ForcingJet J₂ u domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f ∧
      ForcingJet J₂ u domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f ∧
      (∀ key ∈ (mixedGridLabel A.spectrum.labels a).support, ∀ z ∈ sample,
        let f_z : ℝ := f / keyAttenWeight site keyOwner keyCenter keyScale key (e.symm z) ^ P_mom
        ForcingJet J₂ u domain {z} (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f_z ∧
        ForcingJet J₂ u domain {z} (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f_z) ∧
      (u : ℝ) ^ 3 * f ≤ sourceₛ.value site.amplitude site.δ tauₛ t.val *
        site.amplitude ^ (-(growth : ℝ) * tauₛ) * (fixed : ℝ)

/-- **Pointwise Attenuated Mode Window Transport**:
Upgrades `MixedPhysicalWeight.returned_velocity_mode_window` to allow point-dependent native fees
`fee a` at `(b, z)` and propagate `w_att * ∑_{key ∈ W.label a} fee a ≤ C_att * modeRate.value`
straight through `returnedVelocity_at_observer` with **zero chart distortion**! -/
theorem returned_velocity_attenuated_mode_window
    (W : Weight) (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (N : ℕ) (v : Pos) (hv : (v : ℝ) ≤ 1)
    (source : Fin W.weight.count → «ι»)
    (domain samples body : Fin W.weight.count → Set X)
    (geometry : ∀ a, IsOpen (domain a) ∧ body a ⊆ samples a ∧ samples a ⊆ domain a ∧
      domain a ⊆ (site.chart (source a)).target ∧ (site.chart (source a)).symm '' body a ⊆ site.window (source a))
    (support : ∀ a, tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) ⊆
      (site.chart (source a)).symm '' body a)
    (chart : ℝ≥0)
    (chartBudget : returnedVelocityChartPrice
      (site.atlas.returnedVelocityTransition site.window site.closed site.inside N) N ≤ chart)
    (modeRate : ForcingSeedRate) (τ : ℝ) (degree : ℕ) (b : «ι») (z : X) (hz : z ∈ site.obs b)
    (key : Reg) {w_att C_att : ℝ}
    (fee : Fin W.weight.count → ℝ)
    (native : ∀ a ∈ activeIntegerPacketModes site.chart source body b z,
      let e := site.chart (source a)
      let tab := WeightCarrierTable.integer W.weight W.label ((site.withMaterialPhases phase wave).phase (source a))
        ((site.withMaterialPhases phase wave).wavelength (source a))
      ForcingJet N v (domain a) {e ((site.chart b).symm z)}
        (fun x => (fullIntegerVelocityOperators tab e x (some a)).1) (fee a) ∧
      ForcingJet N v (domain a) {e ((site.chart b).symm z)}
        (fun x => (fullIntegerVelocityOperators tab e x (some a)).2) (fee a))
    (spend : modeRate.Pays site.amplitude site.δ τ degree
      (∑ a ∈ activeIntegerPacketModes site.chart source body b z, fee a))
    (spendAtt : w_att * (∑ a ∈ (activeIntegerPacketModes site.chart source body b z).filter
        (fun a => key ∈ (W.label a).support), fee a) ≤
      C_att * modeRate.value site.amplitude site.δ τ degree) :
    let live := site.withMaterialPhases phase wave
    let tabB := WeightCarrierTable.integer W.weight W.label (live.phase b) (live.wavelength b)
    ∃ (O : Set X) (fees : Fin W.weight.count → ℝ),
      IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart b).target ∧
      (∀ a, ForcingJet N v O {z} (fun x => (fullIntegerVelocityOperators tabB (site.chart b) x (some a)).1) (fees a) ∧
        ForcingJet N v O {z} (fun x => (fullIntegerVelocityOperators tabB (site.chart b) x (some a)).2) (fees a)) ∧
      ((ForcingSeedRate.fixed chart).times modeRate).Pays site.amplitude site.δ τ degree (∑ a, fees a) ∧
      w_att * (∑ a ∈ Finset.univ.filter (fun a : Fin W.weight.count => key ∈ (W.label a).support), fees a) ≤
        C_att * ((ForcingSeedRate.fixed chart).times modeRate).value site.amplitude site.δ τ degree := by
  classical
  intro live tabB
  let active := activeIntegerPacketModes site.chart source body b z
  let price := fun a => (chart : ℝ) * fee a
  let list := fun a => if a ∈ active then price a else 0
  have target : z ∈ (site.chart b).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz
  have off (a) (outside : a ∉ active) :
      (site.chart b).symm z ∉ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) :=
    fun hit => outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _, support a hit⟩)
  have observed (a) (ha : a ∈ active) :
      ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
        ForcingJet N v O {z} (fun x => (fullIntegerVelocityOperators tabB (site.chart b) x (some a)).1) (price a) ∧
        ForcingJet N v O {z} (fun x => (fullIntegerVelocityOperators tabB (site.chart b) x (some a)).2) (price a) := by
    let e := site.chart (source a)
    obtain ⟨opened, marked, inDomain, inChart, carried⟩ := geometry a
    obtain ⟨p, hp, same⟩ := (Finset.mem_filter.mp ha).2
    have inSamples := marked hp
    have atSource := inDomain inSamples
    have nativeTarget := inChart atSource
    have hit : (site.chart b).symm z ∈ e.source := same ▸ e.map_target nativeTarget
    have atP : e ((site.chart b).symm z) = p := by rw [← same]; exact e.right_inv nativeTarget
    have transition := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N
    let A_tr := site.atlas.returnedVelocityTransition site.window site.closed site.inside N
    obtain ⟨O, oo, here, r, j_jet⟩ := returnedVelocity_at_observer W site phase wave (source a) b (some a)
      N v hv (domain a) {e ((site.chart b).symm z)} opened z target hit A_tr (by exact_mod_cast transition.1)
      (by change e ((site.chart b).symm z) ∈ domain a; rw [atP]; exact atSource)
      (Set.mem_singleton _)
      (fun t ht htN => transition.2 site.center site.scale site.smallScale _ _ z hz (carried ⟨p, hp, same⟩) t ht (by omega))
      (fee a) (native a ha)
    have bound : (returnedVelocityChartPrice A_tr N : ℝ) * fee a ≤ price a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast chartBudget) (native a ha).1.budget.2.1
    exact ⟨O, oo, here, r.increase bound, j_jet.increase bound⟩
  let modesOnly : QuarticWeight n M := { W.weight with mean := 0, meanSmooth := contMDiff_const }
  let T_m : WeightCarrierTable modesOnly := ⟨tabB.phase, tabB.unit⟩
  have zeroSlot := fullIntegerVelocityOperators_mean T_m (site.chart b)
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) _ _) N v (site.chart b).target {z}
    (site.chart b).open_target (Set.singleton_subset_iff.2 target) Subset.rfl 0 le_rfl (by
      intro k _ y _
      change (v : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) (fun _ : X => (0 : E (criticalDim n))) y‖ ≤ 0
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0 : E (criticalDim n)), Pi.zero_apply, norm_zero, mul_zero])
  obtain ⟨O, openO, hit, inside, paid⟩ := exists_singleton_fullVelocityJetTable T_m (site.chart b) z target
    N v (site.chart b).target (site.chart b).open_target target active price 0 off zeroSlot observed
  have hδPos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hfixedVal : (ForcingSeedRate.fixed chart).value site.amplitude site.δ τ 0 = (chart : ℝ) := by
    simp [ForcingSeedRate.value, ForcingSeedRate.fixed]
  have htimesVal :
      ((ForcingSeedRate.fixed chart).times modeRate).value site.amplitude site.δ τ degree =
        (chart : ℝ) * modeRate.value site.amplitude site.δ τ degree := by
    have h1 := ForcingSeedRate.value_times (ForcingSeedRate.fixed chart) modeRate site.positive hδPos τ 0 degree
    rw [zero_add, hfixedVal] at h1
    exact h1
  refine ⟨O, list, openO, hit, inside, fun a => paid (some a), ?_, ?_⟩
  · have hsupp : (∑ a, list a) = (chart : ℝ) * (∑ a ∈ active, fee a) := by
      have h1 : (∑ a, list a) = ∑ a ∈ active, price a :=
        calc
          ∑ a, list a = ∑ a ∈ active, list a :=
            (Finset.sum_subset (Finset.subset_univ active) (fun a _ ha => if_neg ha)).symm
          _ = ∑ a ∈ active, price a := Finset.sum_congr rfl fun a ha => if_pos ha
      rw [h1, ← Finset.mul_sum]
    rw [hsupp]
    have hchPays : (ForcingSeedRate.fixed chart).Pays site.amplitude site.δ τ 0 (chart : ℝ) :=
      ForcingSeedRate.fixed_pays (NNReal.coe_nonneg chart) le_rfl
    simpa only [Nat.zero_add] using hchPays.mul site.positive hδPos spend
  · have hsumKey :
        (∑ a ∈ Finset.univ.filter (fun a : Fin W.weight.count => key ∈ (W.label a).support), list a) =
        (chart : ℝ) * (∑ a ∈ active.filter (fun a => key ∈ (W.label a).support), fee a) := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum]
      have h1 :
          (∑ a : Fin W.weight.count, if key ∈ (W.label a).support then list a else 0) =
          (∑ a ∈ active, if key ∈ (W.label a).support then price a else 0) :=
        calc
          (∑ a : Fin W.weight.count, if key ∈ (W.label a).support then list a else 0)
              = ∑ a ∈ active, if key ∈ (W.label a).support then list a else 0 :=
                (Finset.sum_subset (Finset.subset_univ active) (fun a _ ha => by simp [list, ha])).symm
          _ = ∑ a ∈ active, if key ∈ (W.label a).support then price a else 0 :=
                Finset.sum_congr rfl fun a ha => by simp [list, ha]
      rw [h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hk : key ∈ (W.label a).support <;> simp [hk, price]
    rw [hsumKey, htimesVal]
    calc
      w_att * ((chart : ℝ) * ∑ a ∈ active.filter (fun a => key ∈ (W.label a).support), fee a)
          = (chart : ℝ) * (w_att * ∑ a ∈ active.filter (fun a => key ∈ (W.label a).support), fee a) := by ring
      _ ≤ (chart : ℝ) * (C_att * modeRate.value site.amplitude site.δ τ degree) :=
            mul_le_mul_of_nonneg_left spendAtt (NNReal.coe_nonneg chart)
      _ = C_att * ((chart : ℝ) * modeRate.value site.amplitude site.δ τ degree) := by ring

/-- Combine `returned_velocity_attenuated_mode_window` with a mean `ForcingJet` to produce
`LetterAttenuatedVelocityWindow` directly! -/
theorem letterAttenuatedVelocityWindow_of_mean_and_modes
    {W : Weight} {site : MixedPhysicalSite Reg «ι» n M} {phase : Reg → M → ℝ} {wave : Reg → ℝ}
    {N P : ℕ} {v : Pos} {meanRate modeRate : ForcingSeedRate} {τ : ℝ} (hτ : 0 ≤ τ)
    {degree : ℕ} {b : «ι»} {z : X}
    {keyOwner : Reg → «ι»} {keyCenter : Reg → E n} {keyScale : Reg → Pos}
    {key : Reg} {C_att : ℝ} (hCnn : 0 ≤ C_att)
    (meanFee : ℝ)
    (hmeanJet : ForcingJet N v (site.chart b).target {z}
      (fun x => (fullIntegerVelocityOperators
        (WeightCarrierTable.integer W.weight W.label ((site.withMaterialPhases phase wave).phase b)
          ((site.withMaterialPhases phase wave).wavelength b))
        (site.chart b) x none).1) meanFee ∧
      ForcingJet N v (site.chart b).target {z}
        (fun x => (fullIntegerVelocityOperators
          (WeightCarrierTable.integer W.weight W.label ((site.withMaterialPhases phase wave).phase b)
            ((site.withMaterialPhases phase wave).wavelength b))
          (site.chart b) x none).2) meanFee)
    (hmeanPays : meanRate.Pays site.amplitude site.δ τ degree meanFee)
    {O : Set X} {fees : Fin W.weight.count → ℝ}
    (hO : IsOpen O) (hz : z ∈ O) (hsub : O ⊆ (site.chart b).target)
    (hmodes : ∀ a,
      ForcingJet N v O {z} (fun x => (fullIntegerVelocityOperators
        (WeightCarrierTable.integer W.weight W.label ((site.withMaterialPhases phase wave).phase b)
          ((site.withMaterialPhases phase wave).wavelength b))
        (site.chart b) x (some a)).1) (fees a) ∧
      ForcingJet N v O {z} (fun x => (fullIntegerVelocityOperators
        (WeightCarrierTable.integer W.weight W.label ((site.withMaterialPhases phase wave).phase b)
          ((site.withMaterialPhases phase wave).wavelength b))
        (site.chart b) x (some a)).2) (fees a))
    (hmodesPays : modeRate.Pays site.amplitude site.δ τ degree (∑ a, fees a))
    (hmodesAtt : keyAttenWeight site keyOwner keyCenter keyScale key ((site.chart b).symm z) ^ P *
        (∑ a ∈ Finset.univ.filter (fun a : Fin W.weight.count => key ∈ (W.label a).support), fees a) ≤
      C_att * modeRate.value site.amplitude site.δ τ degree) :
    LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) W b N P v
      (meanRate.plus modeRate) τ degree keyOwner keyCenter keyScale key C_att z := by
  let allFees : Option (Fin W.weight.count) → ℝ := Option.elim' meanFee fees
  have hδPos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have htab : FullVelocityJetTable
      (WeightCarrierTable.integer W.weight W.label ((site.withMaterialPhases phase wave).phase b)
        ((site.withMaterialPhases phase wave).wavelength b))
      (site.chart b) N v O {z} allFees := by
    intro a
    cases a with
    | none => exact ⟨hmeanJet.1.restrict_domain hsub, hmeanJet.2.restrict_domain hsub⟩
    | some j => exact hmodes j
  have hsumAll : (∑ a, allFees a) = meanFee + ∑ a, fees a := by
    rw [Fintype.sum_option]; rfl
  have hpays : (meanRate.plus modeRate).Pays site.amplitude site.δ τ degree (∑ a, allFees a) := by
    rw [hsumAll]
    exact hmeanPays.add site.positive site.small hδPos hτ hmodesPays
  have hvalLe : modeRate.value site.amplitude site.δ τ degree ≤
      (meanRate.plus modeRate).value site.amplitude site.δ τ degree := by
    have h0 : meanRate.Pays site.amplitude site.δ τ degree 0 :=
      ⟨le_rfl, meanRate.value_nonneg site.positive.le hδPos.le τ degree⟩
    have hm : modeRate.Pays site.amplitude site.δ τ degree (modeRate.value site.amplitude site.δ τ degree) :=
      ⟨modeRate.value_nonneg site.positive.le hδPos.le τ degree, le_rfl⟩
    simpa only [zero_add] using (h0.add site.positive site.small hδPos hτ hm).bound
  exact ⟨O, allFees, hO, hz, hsub, htab, hpays, hmodesAtt.trans (mul_le_mul_of_nonneg_left hvalLe hCnn)⟩

end AttenuatedReceiptsAndModeWindow

#print axioms one_le_keyAttenWeight
#print axioms keyAttenWeight_self
#print axioms LetterAttenuatedVelocityWindow.to_observedVelocityWindow
#print axioms LetterAttenuatedVelocityWindow.lower_order
#print axioms LetterAttenuatedVelocityWindow.lower_moment
#print axioms LetterAttenuatedVelocityWindow.mono_width
#print axioms LetterAttenuatedVelocityWindow.mono_rate
#print axioms LetterAttenuatedVelocityWindow.scale
#print axioms LetterAttenuatedVelocityWindow.append
#print axioms integerGramSourcePrice_attenuated_le
#print axioms quarticSourcePrice_attenuated_le
#print axioms quarticFoldedSourceRows_attenuated_seed
#print axioms exists_rawWord_native_velocity_price_of_germ_on_subset
#print axioms returned_velocity_attenuated_mode_window
#print axioms letterAttenuatedVelocityWindow_of_mean_and_modes

end CriticalEmbedding.Feedback.Neon2LetterAttenuation
