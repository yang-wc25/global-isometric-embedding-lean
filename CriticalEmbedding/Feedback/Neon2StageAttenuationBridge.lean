import CriticalEmbedding.Feedback.Neon2LetterAttenuation
import CriticalEmbedding.Feedback.Neon2TwoBandSplitWithGerm

/-!
# Multi-Stage Pointwise Letter Attenuation Bridge (`Neon2StageAttenuationBridge`)

Ultra-lightweight module (ZERO `Coefficients/` imports) propagating `LetterAttenuatedVelocityWindow`
across all split stages (`A₀`, `A₁`, and Cross Stage `A_R`) with **ZERO change to any book rate,
`par`, `extra₀`, `extra₁`, or `A_tight`**:

1. **Section 1 — Clean Combinators**:
   - `ForcingJet.min_bound`: takes the pointwise minimum of two `ForcingJet` bounds.
   - `LetterAttenuatedVelocityWindow.congr_phases`: transports `LetterAttenuatedVelocityWindow`
     across any phase/wavelength re-labeling agreeing on every mode's label support (covers both
     left-register and right-register `mergeLeftRight` transport).
   - `subsetGermReturn` & `subsetGermReturn_spec_nonneg`: lifts
     `exists_rawWord_native_velocity_price_of_germ_on_subset` to arbitrary `0 ≤ seedZ` via `ε → 0`.
2. **Section 2 — Pointwise Attenuated Multi-Letter Velocity from Germ**:
   - `attenuated_multiLetter_velocity_of_germ`: for ANY stage `i : Fin 3` and EITHER band
     (`x = blockExponent r` or `x = blockExponent r + 2 * samp.β`), feeds `LetterAttenuatedVelocityWindow`
     of `(U, V, Z)` at singleton `{z_a}` into `quarticFoldedSourceRows_attenuated_seed` +
     `subsetGermReturn_spec_nonneg`, producing pointwise `(keyAttenWeight ... p) ^ (-P_mom)`-attenuated
     `ForcingJet (grade₀ + 2) ell` on mode `a`.
3. **Section 3 — Full Stage Attenuation Propagation (`A₀`, `A₁`, `A_R`)**:
   - Uses the **`min (fee_std a) (fee_att a)`** trick + black-box reuse of `history_fine_return_active`
     so ALL book rates stay 100% unmodified while producing `LetterAttenuatedVelocityWindow` with
     pure pre-state attenuation constant `C_stage`:
     * `stage_band0_attenuated_return_window`: Stage 0 (`A₀`, `Y_w`) & Stage 1 (`A₁`, `Z_w`) on Band 0 (`d₀`),
     * `stage_band0_zeroMean_stage1_attenuated_return_window`: unpadded zero-mean Stage 1 (`A₁` on `last₁`),
     * `stage_cross_attenuated_return_window`: Cross Stage (`A_R`, `R`) on Band 1 (`meshFine`).
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

open Set Function Metric Manifold IsManifold Bundle Filter GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal Manifold

namespace CriticalEmbedding.Feedback.Neon2StageAttenuationBridge

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Phase1
open CriticalEmbedding.Feedback.Neon2Band0HighOrderReturn
open CriticalEmbedding.Feedback.Neon2TwoBandSplitWithGerm
open CriticalEmbedding.Feedback.Neon2LetterAttenuation
open CriticalEmbedding.Feedback.Neon2TwoScale

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance sabDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance sabDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance sabChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance sabChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Clean Combinators (`min_bound`, `congr_phases`, `subsetGermReturn`) -/

section Combinators

theorem forcingJet_min_bound {n N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ell : Pos} {U Z : Set (E n)} {f : E n → V} {B₁ B₂ : ℝ}
    (h₁ : ForcingJet N ell U Z f B₁) (h₂ : ForcingJet N ell U Z f B₂) :
    ForcingJet N ell U Z f (min B₁ B₂) :=
  ⟨h₁.smooth, h₁.budget.1, le_min h₁.budget.2.1 h₂.budget.2.1,
    fun k hk z hz => le_min (h₁.budget.2.2 k hk z hz) (h₂.budget.2.2 k hk z hz)⟩

/-- Transport `LetterAttenuatedVelocityWindow` across any phase/wavelength tables agreeing on the
label support of every mode of `W` (e.g., left-register weights under `mergeLeftRight`). -/
theorem letterAttenuatedVelocityWindow_congr_phases
    {«ι» M : Type*} {n : ℕ} [Fintype «ι»]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (site : MixedPhysicalSite Reg «ι» n M)
    (φ₁ φ₂ : Reg → M → ℝ) (w₁ w₂ : Reg → ℝ)
    (W : MixedPhysicalWeight Reg n M)
    (hφ : ∀ a : Fin W.weight.count, ∀ k ∈ (W.label a).support, φ₁ k = φ₂ k)
    (hw : ∀ a : Fin W.weight.count, ∀ k ∈ (W.label a).support, w₁ k = w₂ k)
    (o : «ι») (N P : ℕ) (ell : Pos) (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ)
    (keyOwner : Reg → «ι») (keyCenter : Reg → E n) (keyScale : Reg → Pos)
    (key : Reg) (C_att : ℝ) (z : E n)
    (h : LetterAttenuatedVelocityWindow (site.withMaterialPhases φ₁ w₁) W o N P ell rate τ prior
      keyOwner keyCenter keyScale key C_att z) :
    LetterAttenuatedVelocityWindow (site.withMaterialPhases φ₂ w₂) W o N P ell rate τ prior
      keyOwner keyCenter keyScale key C_att z := by
  have htabEq :
      WeightCarrierTable.integer W.weight W.label
        ((site.withMaterialPhases φ₂ w₂).phase o) ((site.withMaterialPhases φ₂ w₂).wavelength o) =
      WeightCarrierTable.integer W.weight W.label
        ((site.withMaterialPhases φ₁ w₁).phase o) ((site.withMaterialPhases φ₁ w₁).wavelength o) := by
    unfold WeightCarrierTable.integer
    congr 1
    funext a x
    unfold materialIntegerPhase
    refine Finset.prod_congr rfl fun k hk => ?_
    dsimp only [MixedPhysicalSite.withMaterialPhases]
    rw [hφ a k hk, hw a k hk]
  obtain ⟨O, fees, hO, hz, hsub, htab, hpays, hatt⟩ := h
  refine ⟨O, fees, hO, hz, hsub, ?_, hpays, hatt⟩
  rw [htabEq]
  exact htab

/-- Deterministic pre-state `(gain, slot)` pair for `exists_rawWord_native_velocity_price_of_germ_on_subset`. -/
def subsetGermReturn {κ «ι» J S V M : Type*} {n q : ℕ}
    [DecidableEq κ] [Fintype J] [DecidableEq J] [Fintype «ι»]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (basisX : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ V) (R : MixedInverseRates) (m L : ℕ) (det : ℝ≥0) :
    ℝ × ForcingSeedRate :=
  let h := exists_rawWord_native_velocity_price_of_germ_on_subset
    (κ := κ) («ι» := «ι») (q := q) (M := M) j basisX basis R m L det
  (h.choose, h.choose_spec.choose)

theorem subsetGermReturn_bounds {κ «ι» J S V M : Type*} {n q : ℕ}
    [DecidableEq κ] [Fintype J] [DecidableEq J] [Fintype «ι»]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (basisX : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ V) (R : MixedInverseRates) (m L : ℕ) (det : ℝ≥0) :
    let ret := subsetGermReturn (κ := κ) («ι» := «ι») (q := q) (M := M) j basisX basis R m L det
    1 ≤ ret.1 ∧ ret.2.loss = (m + 2 : ℕ) := by
  let h := exists_rawWord_native_velocity_price_of_germ_on_subset
    (κ := κ) («ι» := «ι») (q := q) (M := M) j basisX basis R m L det
  exact ⟨h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.1⟩

/-- Nonnegative-seed (`0 ≤ seedZ`) local-germ velocity estimate on any subset `Z ⊆ «D».samples`,
obtained from `exists_rawWord_native_velocity_price_of_germ_on_subset` by letting `η → 0⁺`. -/
theorem subsetGermReturn_spec_nonneg {κ «ι» J S V M : Type*} {n q : ℕ}
    [DecidableEq κ] [Fintype J] [DecidableEq J] [Fintype «ι»]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (basisX : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ V) (R : MixedInverseRates) (m L : ℕ) (det : ℝ≥0)
    («D» : MixedIntegerWord κ «ι» S V n q)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (G : M → E (criticalDim n)) (hG : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ G)
    (μ h δ : ℝ) (hμ : |μ| ≤ 1) (hh : 0 < h) (hδ : 0 < δ)
    (dw : δ ≤ h ^ «D».exponent) (w1 : h ^ «D».exponent ≤ 1)
    (floor : δ ^ (1 / 2 : ℝ) ≤ (det : ℝ) * «D».determinant)
    (small : (subsetGermReturn (κ := κ) («ι» := «ι») (q := q) (M := M) j basisX basis R m L det).1 *
      (h ^ «D».exponent / (Real.sqrt (h ^ «D».exponent) * «D».determinant)) ≤ 1)
    (raw : R.words j basisX basis «D» e G μ h (m + 3 + L))
    (Z : Set (E n)) (hZ : Z ⊆ «D».samples)
    (seedZ : ℝ) (hseedZ : 0 ≤ seedZ)
    (hinputZ : IntegerReturnInput «D».domain Z «D».outerBody
      (⟨Real.sqrt (h ^ «D».exponent), Real.sqrt_pos.2 (Real.rpow_pos_of_pos hh _)⟩ : Pos)
      (m + 3 + L) seedZ «D».forcing)
    (W : QuarticWeight n M) (tab : WeightCarrierTable W) (i : Fin W.count)
    (hsame : tab.phase i = materialIntegerPhase «D».label «D».phase «D».wavelength)
    (hgerm : ∀ y ∈ «D».domain, ∀ c : Fin (criticalDim n),
      let geo := «D».geometry j e G μ h
      let A := fun d : Fin (L + 1) => (geo.envelopes «D».forcing d.val).1
      let B := fun d : Fin (L + 1) => (geo.envelopes «D».forcing d.val).2
      (fun z => (W.realField i (e.symm z) c : ℂ) + Complex.I * (W.imagField i (e.symm z) c : ℂ))
        =ᶠ[𝓝 y] fun z => tab.phase i z * integerComplexEnvelope (∑ d, A d) (∑ d, B d) c z) :
    let ell : Pos := ⟨Real.sqrt (h ^ «D».exponent), Real.sqrt_pos.2 (Real.rpow_pos_of_pos hh _)⟩
    let slot := (subsetGermReturn (κ := κ) («ι» := «ι») (q := q) (M := M) j basisX basis R m L det).2
    let fee := (slot.coefficient : ℝ) * δ ^ (-3 / 2 : ℝ) * seedZ
    ForcingJet (m + 2) ell «D».domain Z (fun z => (fullIntegerVelocityOperators tab e z (some i)).1) fee ∧
    ForcingJet (m + 2) ell «D».domain Z (fun z => (fullIntegerVelocityOperators tab e z (some i)).2) fee := by
  intro ell slot fee
  let hbuy := exists_rawWord_native_velocity_price_of_germ_on_subset
    (κ := κ) («ι» := «ι») (q := q) (M := M) j basisX basis R m L det
  let C : ℝ := (slot.coefficient : ℝ) * δ ^ (-3 / 2 : ℝ)
  have hCNN : 0 ≤ C := mul_nonneg slot.coefficient.2 (Real.rpow_nonneg hδ.le _)
  have hfeeNN : 0 ≤ fee := mul_nonneg hCNN hseedZ
  have hstep (η : ℝ) (hη : 0 < η) :
      ForcingJet (m + 2) ell «D».domain Z (fun z => (fullIntegerVelocityOperators tab e z (some i)).1)
        (C * (seedZ + η)) ∧
      ForcingJet (m + 2) ell «D».domain Z (fun z => (fullIntegerVelocityOperators tab e z (some i)).2)
        (C * (seedZ + η)) := by
    have hin : IntegerReturnInput «D».domain Z «D».outerBody ell (m + 3 + L) (seedZ + η) «D».forcing :=
      ⟨hinputZ.1, hinputZ.2.1, hinputZ.2.2.1, fun k hk z hz =>
        ⟨(hinputZ.2.2.2 k hk z hz).1.trans (by linarith),
         (hinputZ.2.2.2 k hk z hz).2.trans (by linarith)⟩⟩
    obtain ⟨fη, _, hfηLe, hread⟩ := hbuy.choose_spec.choose_spec.2.2 «D» e he G hG μ h δ hμ hh hδ
      dw w1 floor small raw Z hZ (seedZ + η) (by linarith) hin
    obtain ⟨h1, h2⟩ := hread W tab i hsame hgerm
    exact ⟨h1.increase hfηLe, h2.increase hfηLe⟩
  have h1 := hstep 1 one_pos
  have hlim (fn : E n → (E n →L[ℝ] E (criticalDim n)))
      (hfn : ∀ η > 0, ForcingJet (m + 2) ell «D».domain Z fn (C * (seedZ + η))) :
      ForcingJet (m + 2) ell «D».domain Z fn fee := by
    have base := hfn 1 one_pos
    refine ⟨base.smooth, base.budget.1, hfeeNN, fun k hk z hz => ?_⟩
    apply le_of_forall_pos_le_add
    intro ε hε
    let η : ℝ := ε / (C + 1)
    have hηPos : 0 < η := div_pos hε (by linarith)
    have hbound := (hfn η hηPos).budget.2.2 k hk z hz
    have hCfrac : C * η ≤ ε := by
      dsimp only [η]
      rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < C + 1)]
      nlinarith only [hε, hCNN]
    calc
      (ell : ℝ) ^ k * ‖iteratedFDeriv ℝ k fn z‖ ≤ C * (seedZ + η) := hbound
      _ = fee + C * η := by dsimp only [fee, C]; ring
      _ ≤ fee + ε := by linarith only [hCfrac]
  exact ⟨hlim _ (fun η hη => (hstep η hη).1), hlim _ (fun η hη => (hstep η hη).2)⟩

private lemma band0_highOrder_home_attenuated
    {n J₂ i : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {domain sample : Set (E n)} {re im : E n → V}
    {u : Pos} {h δ d₀Sq τ f w : ℝ}
    (hp : 0 < h) (dp : 0 < δ) (hd₀Sq : 0 < d₀Sq) (hδLe : δ ≤ d₀Sq)
    (width : d₀Sq ≤ 2 * (u : ℝ) ^ 2) (hw : 1 ≤ w)
    (source : ForcingSeedRate) (fixed growth : ℝ≥0)
    (a : ForcingJet J₂ u domain sample re (f / w))
    (b : ForcingJet J₂ u domain sample im (f / w))
    (hfNN : 0 ≤ f)
    (bound : (u : ℝ) ^ 3 * f ≤ source.value h δ τ i * h ^ (-(growth : ℝ) * τ) * (fixed : ℝ)) :
    let d₀ : Pos := ⟨Real.sqrt d₀Sq, Real.sqrt_pos.mpr hd₀Sq⟩
    ∃ fee_z : ℝ, 0 ≤ fee_z ∧
      ForcingJet J₂ d₀ domain sample re fee_z ∧
      ForcingJet J₂ d₀ domain sample im fee_z ∧
      (band0HighOrderSingleRate source J₂ fixed growth).Pays h δ τ (i + 1) (w * fee_z) ∧
      (band0HighOrderSingleRate source J₂ fixed growth).Pays h δ τ (i + 1) fee_z := by
  intro d₀
  have hwPos : 0 < w := zero_lt_one.trans_le hw
  have half : (d₀ : ℝ) ≤ 2 * (u : ℝ) := by
    change Real.sqrt d₀Sq ≤ 2 * (u : ℝ)
    nlinarith [Real.sq_sqrt hd₀Sq.le, u.property]
  have ratio : max 1 ((d₀ : ℝ) / (u : ℝ)) ≤ 2 :=
    max_le (by norm_num) ((div_le_iff₀ u.property).mpr half)
  have ratio0 : 0 ≤ max 1 ((d₀ : ℝ) / (u : ℝ)) := zero_le_one.trans (le_max_left _ _)
  have cube : (Real.sqrt d₀Sq) ^ 3 ≤ 8 * (u : ℝ) ^ 3 :=
    (pow_le_pow_left₀ d₀.property.le half 3).trans_eq (by ring)
  have hCubeU : (Real.sqrt δ) ^ 3 ≤ 8 * (u : ℝ) ^ 3 :=
    (pow_le_pow_left₀ (Real.sqrt_nonneg δ) (Real.sqrt_le_sqrt hδLe) 3).trans cube
  let seed := source.value h δ τ i
  have charge : f ≤ 8 * (seed * h ^ (-(growth : ℝ) * τ) * (fixed : ℝ)) * ((Real.sqrt δ) ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (Real.sqrt_pos.mpr dp) 3)]
    exact (mul_le_mul_of_nonneg_left hCubeU hfNN).trans (by unfold seed; nlinarith only [bound])
  let fee_z : ℝ := (max 1 ((d₀ : ℝ) / (u : ℝ))) ^ J₂ * (f / w)
  have hfeeNN : 0 ≤ fee_z := mul_nonneg (pow_nonneg ratio0 _) (div_nonneg hfNN hwPos.le)
  have hmulEq : w * fee_z = (max 1 ((d₀ : ℝ) / (u : ℝ))) ^ J₂ * f := by
    dsimp only [fee_z]
    field_simp [hwPos.ne']
  have paid : source.Pays h δ τ i seed := ⟨source.value_nonneg hp.le dp.le _ _, le_rfl⟩
  have hPaysW : (band0HighOrderSingleRate source J₂ fixed growth).Pays h δ τ (i + 1) (w * fee_z) := by
    rw [hmulEq]
    unfold band0HighOrderSingleRate
    apply paid.mul_slot hp dp (mul_nonneg (pow_nonneg ratio0 _) hfNN)
    have scale : (max 1 ((d₀ : ℝ) / (u : ℝ))) ^ J₂ ≤ (2 : ℝ) ^ J₂ :=
      pow_le_pow_left₀ ratio0 ratio J₂
    apply (mul_le_mul scale charge hfNN (by positivity)).trans_eq
    simp only [ForcingSeedRate.value, NNReal.coe_mul, NNReal.coe_ofNat,
      NNReal.coe_pow, Nat.cast_one, mul_one]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast dp.le, ← Real.rpow_neg dp.le]
    norm_num <;> ring
  have hfeeLe : fee_z ≤ w * fee_z := by nlinarith only [hw, hfeeNN]
  exact ⟨fee_z, hfeeNN, a.change_width (v := d₀) le_rfl Subset.rfl Subset.rfl,
    b.change_width (v := d₀) le_rfl Subset.rfl Subset.rfl, hPaysW, hPaysW.down hfeeNN hfeeLe⟩

end Combinators

/-! ## Section 2: Pointwise Attenuated Multi-Letter Velocity from Germ -/

section PointwiseMultiLetter

variable {«ι» Cut M : Type*} {S : Type} {n q : ℕ} [DecidableEq Cut] [Fintype Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

local notation "X" => E n
local notation "Word" => MixedIntegerWord Reg «ι» S (E n) n q
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- **Pointwise Attenuated Multi-Letter Velocity from Germ** (unified for ALL stages `i : Fin 3`
and BOTH bands `x = blockExponent r` and `x = blockExponent r + 2 * samp.β`):
At any active point `p ∈ (site.chart D₀.source).symm '' D₀.body` and any `key ∈ D₀.label.support`,
feeds `LetterAttenuatedVelocityWindow` of `(U, V, Z)` at `z_a := site.chart D₀.source p` into
`quarticFoldedSourceRows_attenuated_seed` + `subsetGermReturn_spec_nonneg`, yielding pointwise
`(keyAttenWeight ... p) ^ (-P_mom)`-attenuated `ForcingJet (grade₀ + 2) ell` on `A.modes a`. -/
theorem attenuated_multiLetter_velocity_of_germ
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (R : MixedInverseRates) (m₀ depthₛ : ℕ) (det : ℝ≥0)
    {U V Z : Weight} {i : Fin 3}
    (W_out : Weight) (a : Fin W_out.weight.count)
    (base : Word) (mask : X → ℝ)
    (cut R₁ R₂ R₃ : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    (hphase : (WeightCarrierTable.integer W_out.weight W_out.label
      ((site.withMaterialPhases phase wave).phase base.source)
      ((site.withMaterialPhases phase wave).wavelength base.source)).phase a =
      materialIntegerPhase base.label base.phase base.wavelength)
    (keyOwner : Reg → «ι») (keyCenter : Reg → E n) (keyScale : Reg → Pos)
    (key : Reg) (P_mom : ℕ) (hkey : key ∈ base.label.support)
    {C_U C_V C_Z : ℝ} (hCU : 0 ≤ C_U) (hCV : 0 ≤ C_V) (hCZ : 0 ≤ C_Z) :
    let live := site.withMaterialPhases phase wave
    let grade₀ := quarticFeedbackBase m₀ depthₛ i
    let orderₛ := quarticFeedbackSourceOrder m₀ depthₛ i
    let D₀ := base.prepaidMaterialCell j live U V Z i mask orderₛ cut R₁ R₂ R₃ τ
    let e := site.chart D₀.source
    let T := WeightCarrierTable.integer W_out.weight W_out.label (live.phase D₀.source) (live.wavelength D₀.source)
    let ell : Pos := ⟨Real.sqrt (site.amplitude ^ D₀.exponent),
      Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let ret := subsetGermReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis R grade₀ depthₛ det
    let rate := foldedPhysicalSeedRate j orderₛ 1 cut R₁ R₂ R₃ i
    site.δ ≤ site.amplitude ^ D₀.exponent →
    site.amplitude ^ D₀.exponent ≤ 1 →
    site.δ ^ (1 / 2 : ℝ) ≤ (det : ℝ) * D₀.determinant →
    ret.1 * (site.amplitude ^ D₀.exponent / (Real.sqrt (site.amplitude ^ D₀.exponent) * D₀.determinant)) ≤ 1 →
    R.words j β basis D₀ e site.G site.slope site.amplitude orderₛ →
    (∀ y ∈ D₀.domain, y ∉ D₀.outerBody → mask y = 0) →
    (∀ y ∈ D₀.domain, ∀ c : Fin (criticalDim n),
      let geo := D₀.geometry j e site.G site.slope site.amplitude
      let envA := fun d : Fin (depthₛ + 1) => (geo.envelopes D₀.forcing d.val).1
      let envB := fun d : Fin (depthₛ + 1) => (geo.envelopes D₀.forcing d.val).2
      (fun x => (W_out.weight.realField a (e.symm x) c : ℂ) +
        Complex.I * (W_out.weight.imagField a (e.symm x) c : ℂ)) =ᶠ[𝓝 y]
        fun x => T.phase a x * integerComplexEnvelope (∑ d, envA d) (∑ d, envB d) c x) →
    ∀ z_a : X, z_a ∈ D₀.samples →
    ∀ (maskFee : ℝ),
      ForcingJet orderₛ ell D₀.domain {z_a} mask maskFee →
      cut.Pays site.amplitude site.δ τ 0 maskFee →
      LetterAttenuatedVelocityWindow live U D₀.source orderₛ P_mom ell R₁ τ 0
        keyOwner keyCenter keyScale key C_U z_a →
      (1 ≤ i.val → LetterAttenuatedVelocityWindow live V D₀.source orderₛ P_mom ell R₂ τ 1
        keyOwner keyCenter keyScale key C_V z_a) →
      (2 ≤ i.val → LetterAttenuatedVelocityWindow live Z D₀.source orderₛ P_mom ell R₃ τ 2
        keyOwner keyCenter keyScale key C_Z z_a) →
      ∃ fee_z : ℝ, 0 ≤ fee_z ∧
        (keyAttenWeight site keyOwner keyCenter keyScale key (e.symm z_a)) ^ P_mom * fee_z ≤
          (2 * max C_U (max C_V C_Z)) * (ret.2.coefficient : ℝ) * site.δ ^ (-3 / 2 : ℝ) *
            rate.positiveRate.value site.amplitude site.δ τ i.val ∧
        ForcingJet (grade₀ + 2) ell D₀.domain {z_a} (fun x => (fullIntegerVelocityOperators T e x (some a)).1) fee_z ∧
        ForcingJet (grade₀ + 2) ell D₀.domain {z_a} (fun x => (fullIntegerVelocityOperators T e x (some a)).2) fee_z := by
  classical
  intro live grade₀ orderₛ D₀ e T ell ret rate hdw hw1 hdetFloor hgainSub hraw hoff hgerm
    z_a hz_a maskFee hMaskJet hMaskPays hU hV hZ
  have hdp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hellLe1 : (ell : ℝ) ≤ 1 := (Real.sqrt_le_sqrt hw1).trans_eq Real.sqrt_one
  let w_att : ℝ := (keyAttenWeight site keyOwner keyCenter keyScale key (e.symm z_a)) ^ P_mom
  have hwNN : 0 ≤ w_att := pow_nonneg (keyAttenWeight_pos site keyOwner keyCenter keyScale key _).le P_mom
  -- Unpack `U`, and conditionally unpack `V`, `Z` onto open neighborhoods of `z_a`
  obtain ⟨O_U, f_U, hOU, hzU, _, htabU, hpaysU, hattU⟩ := hU
  have hVpack : ∃ (O_V : Set X) (f_V : Option (Fin V.weight.count) → ℝ),
      IsOpen O_V ∧ z_a ∈ O_V ∧
      (1 ≤ i.val →
        FullVelocityJetTable (WeightCarrierTable.integer V.weight V.label (live.phase D₀.source) (live.wavelength D₀.source))
          e orderₛ ell O_V {z_a} f_V ∧
        R₂.Pays site.amplitude site.δ τ 1 (∑ l, f_V l) ∧
        w_att * (∑ l ∈ Finset.univ.filter (fun l => key ∈ (V.label l).support), f_V (some l)) ≤
          C_V * R₂.value site.amplitude site.δ τ 1) := by
    by_cases h1 : 1 ≤ i.val
    · obtain ⟨O_V, f_V, hOV, hzV, _, htabV, hpaysV, hattV⟩ := hV h1
      exact ⟨O_V, f_V, hOV, hzV, fun _ => ⟨htabV, hpaysV, hattV⟩⟩
    · exact ⟨Set.univ, fun _ => 0, isOpen_univ, mem_univ _, fun h => absurd h h1⟩
  have hZpack : ∃ (O_Z : Set X) (f_Z : Option (Fin Z.weight.count) → ℝ),
      IsOpen O_Z ∧ z_a ∈ O_Z ∧
      (2 ≤ i.val →
        FullVelocityJetTable (WeightCarrierTable.integer Z.weight Z.label (live.phase D₀.source) (live.wavelength D₀.source))
          e orderₛ ell O_Z {z_a} f_Z ∧
        R₃.Pays site.amplitude site.δ τ 2 (∑ l, f_Z l) ∧
        w_att * (∑ l ∈ Finset.univ.filter (fun l => key ∈ (Z.label l).support), f_Z (some l)) ≤
          C_Z * R₃.value site.amplitude site.δ τ 2) := by
    by_cases h2 : 2 ≤ i.val
    · obtain ⟨O_Z, f_Z, hOZ, hzZ, _, htabZ, hpaysZ, hattZ⟩ := hZ h2
      exact ⟨O_Z, f_Z, hOZ, hzZ, fun _ => ⟨htabZ, hpaysZ, hattZ⟩⟩
    · exact ⟨Set.univ, fun _ => 0, isOpen_univ, mem_univ _, fun h => absurd h h2⟩
  obtain ⟨O_V, f_V, hOV, hzV, hVspec⟩ := hVpack
  obtain ⟨O_Z, f_Z, hOZ, hzZ, hZspec⟩ := hZpack
  let O_all : Set X := D₀.domain ∩ (O_U ∩ (O_V ∩ O_Z))
  have hOall : IsOpen O_all := hraw.openDomain.inter (hOU.inter (hOV.inter hOZ))
  have hzAll : z_a ∈ O_all := ⟨hraw.sample hz_a, hzU, hzV, hzZ⟩
  have hsubDom : O_all ⊆ D₀.domain := Set.inter_subset_left
  have hsubU : O_all ⊆ O_U := Set.inter_subset_right.trans Set.inter_subset_left
  have hsubV : O_all ⊆ O_V := Set.inter_subset_right.trans (Set.inter_subset_right.trans Set.inter_subset_left)
  have hsubZ : O_all ⊆ O_Z := Set.inter_subset_right.trans (Set.inter_subset_right.trans Set.inter_subset_right)
  have hsing : ({z_a} : Set X) ⊆ O_all := Set.singleton_subset_iff.mpr hzAll
  -- Identity chart transition on `O_all ⊆ D₀.domain ⊆ e.target`
  have hself := sameChart_seed_transition e O_all (hsubDom.trans hraw.inChart)
  let R_id := (e : M → X) ∘ (e.symm : X → M)
  have him : R_id '' ({z_a} : Set X) = {z_a} := by
    dsimp only [R_id]
    rw [Set.image_singleton, (hself.2.2 z_a hzAll).1]
  let ku := U.carriers (live.phase D₀.source) (live.wavelength D₀.source)
  let kv := V.carriers (live.phase D₀.source) (live.wavelength D₀.source)
  let kz := Z.carriers (live.phase D₀.source) (live.wavelength D₀.source)
  -- Pigeonhole folded-source attenuated seed at singleton `{z_a}`
  have hfold := quarticFoldedSourceRows_attenuated_seed j ku kv kz e e hkey i mask orderₛ ell hellLe1
    O_all O_all {z_a} D₀.outerBody hOall hOall hsing f_U f_V f_Z 1 maskFee
    (hMaskJet.restrict_domain hsubDom) (fun y hy => hoff y (hsubDom hy)) cut R₁ R₂ R₃
    site.positive site.small hdp hτ hwNN hCU hCV hCZ hMaskPays
    hself.1 hself.2.1 (fun y hy k k1 _ => (hself.2.2 y (hsing hy)).2 k k1)
    (by
      change FullVelocityJetTable _ e orderₛ ell O_all (R_id '' {z_a}) f_U
      rw [him]
      exact fun l => ⟨(htabU l).1.restrict_domain hsubU, (htabU l).2.restrict_domain hsubU⟩)
    hpaysU
    (by rw [sum_filter_option_slotLabel_eq]; exact hattU)
    (fun h1 => ⟨by
      change FullVelocityJetTable _ e orderₛ ell O_all (R_id '' {z_a}) f_V
      rw [him]
      exact fun l => ⟨((hVspec h1).1 l).1.restrict_domain hsubV, ((hVspec h1).1 l).2.restrict_domain hsubV⟩,
      (hVspec h1).2.1,
      by rw [sum_filter_option_slotLabel_eq]; exact (hVspec h1).2.2⟩)
    (fun h2 => ⟨by
      change FullVelocityJetTable _ e orderₛ ell O_all (R_id '' {z_a}) f_Z
      rw [him]
      exact fun l => ⟨((hZspec h2).1 l).1.restrict_domain hsubZ, ((hZspec h2).1 l).2.restrict_domain hsubZ⟩,
      (hZspec h2).2.1,
      by rw [sum_filter_option_slotLabel_eq]; exact (hZspec h2).2.2⟩)
  let Q := quarticSourcePrice ku kv kz orderₛ f_U f_V f_Z
  let seedZ : ℝ := (2 : ℝ) ^ orderₛ * maskFee *
    (‖integerFeedbackStressRead j‖ * (forcingTransitionPrice (1 : ℝ) orderₛ * (Q D₀.label i + Q (-D₀.label) i)))
  have hseedNN : 0 ≤ seedZ := hfold.2.1.nonneg
  -- Lift `IntegerReturnInput O_all {z_a}` to `IntegerReturnInput D₀.domain {z_a}` using `hraw.input`!
  have hinputDom : IntegerReturnInput D₀.domain {z_a} D₀.outerBody ell orderₛ seedZ D₀.forcing :=
    ⟨hraw.input.1, hraw.input.2.1, hraw.input.2.2.1, hfold.1.2.2.2⟩
  -- Apply local-germ subset velocity estimate at `Z = {z_a}`
  have heMax := nativeChart_mem_maximalAtlas (site.atlas.smoothChart D₀.source) (site.center D₀.source) site.scale
  have hGsm := contMDiff_const_rescale site.reference site.smooth (site.scale : ℝ)⁻¹
  have hjets := subsetGermReturn_spec_nonneg (κ := Reg) («ι» := «ι») (q := q) (M := M)
    j β basis R grade₀ depthₛ det D₀ e heMax site.G hGsm site.slope site.amplitude site.δ
    site.slope_le site.positive hdp hdw hw1 hdetFloor hgainSub hraw
    {z_a} (Set.singleton_subset_iff.mpr hz_a) seedZ hseedNN hinputDom W_out.weight T a hphase hgerm
  let fee_z : ℝ := (ret.2.coefficient : ℝ) * site.δ ^ (-3 / 2 : ℝ) * seedZ
  have hCslotNN : 0 ≤ (ret.2.coefficient : ℝ) * site.δ ^ (-3 / 2 : ℝ) :=
    mul_nonneg ret.2.coefficient.2 (Real.rpow_nonneg hdp.le _)
  have hposLe := (rate.positiveRate_spec (τ := τ) site.positive hdp i.val).2
  have hCallNN : 0 ≤ 2 * max C_U (max C_V C_Z) := by
    have : 0 ≤ max C_U (max C_V C_Z) := hCU.trans (le_max_left _ _)
    linarith only [this]
  refine ⟨fee_z, mul_nonneg hCslotNN hseedNN, ?_, hjets.1, hjets.2⟩
  calc
    w_att * fee_z
        = ((ret.2.coefficient : ℝ) * site.δ ^ (-3 / 2 : ℝ)) * (w_att * seedZ) := by
          dsimp only [fee_z]; ring
    _ ≤ ((ret.2.coefficient : ℝ) * site.δ ^ (-3 / 2 : ℝ)) *
          ((2 * max C_U (max C_V C_Z)) * rate.value site.amplitude site.δ τ i.val) :=
          mul_le_mul_of_nonneg_left hfold.2.2 hCslotNN
    _ ≤ ((ret.2.coefficient : ℝ) * site.δ ^ (-3 / 2 : ℝ)) *
          ((2 * max C_U (max C_V C_Z)) * rate.positiveRate.value site.amplitude site.δ τ i.val) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hposLe hCallNN) hCslotNN
    _ = (2 * max C_U (max C_V C_Z)) * (ret.2.coefficient : ℝ) * site.δ ^ (-3 / 2 : ℝ) *
          rate.positiveRate.value site.amplitude site.δ τ i.val := by ring

end PointwiseMultiLetter

/-! ## Section 3: Stage-Wide `LetterAttenuatedVelocityWindow` Propagation (`A₀`, `A₁`, `A_R`) -/

section StageAttenuation

variable {«ι» Cut M : Type*} {S : Type} {n q : ℕ} [DecidableEq Cut] [Fintype Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

local notation "X" => E n
local notation "Word" => MixedIntegerWord Reg «ι» S (E n) n q
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- Forgetting pointwise attenuation from `EnlargedBand0AttenuatedHarmonicReceipts` recovers
`EnlargedBand0HighOrderHarmonicReceipts`. -/
theorem enlargedBand0AttenuatedHarmonicReceipts_to_highOrder
    {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)}
    {basis : Module.Basis (Fin n) ℝ X}
    {U V Z : Weight} {t : Fin 2}
    {site : MixedPhysicalSite Reg «ι» n M} {phase : Reg → M → ℝ} {wave : Reg → ℝ}
    {r m₀ : ℕ} {rawRates : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut}
    {origin : «ι» → X} {mesh : Pos} {cellIdx : Cut → Fin n → ℤ}
    {R_harm : ℝ≥0}
    {keyOwner : Reg → «ι»} {keyCenter : Reg → E n} {keyScale : Reg → Pos} {P_mom : ℕ}
    {J₂ : ℕ} {fixed growth : ℝ≥0}
    (h : EnlargedBand0AttenuatedHarmonicReceipts (q := q) j β basis site phase wave r m₀ rawRates cost
      A origin mesh cellIdx R_harm keyOwner keyCenter keyScale P_mom J₂ fixed growth) :
    EnlargedBand0HighOrderHarmonicReceipts (q := q) j β basis site phase wave r m₀ rawRates cost
      A origin mesh cellIdx R_harm J₂ fixed growth := by
  intro a ha
  obtain ⟨owner, domain, sample, u, f, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11⟩ := h a ha
  exact ⟨owner, domain, sample, u, f, h1, h2, h3, h4, h5, h6, h7, h8, h9, h11⟩

/-- Pre-state stage attenuation multiplier absorbing `2 * max C_U (max C_V C_Z)` and the
pre-state slot ratio `slot_sub.coefficient / offerₛ.2.coefficient` (`≥ 1`). -/
def stageAttenuationFactor (C_U C_V C_Z : ℝ) (slotCoeff offerCoeff : ℝ≥0) : ℝ :=
  max 1 ((2 * max C_U (max C_V C_Z)) * ((slotCoeff : ℝ) / (offerCoeff : ℝ)))

theorem one_le_stageAttenuationFactor (C_U C_V C_Z : ℝ) (slotCoeff offerCoeff : ℝ≥0) :
    1 ≤ stageAttenuationFactor C_U C_V C_Z slotCoeff offerCoeff :=
  le_max_left _ _

/-- Helper: given a multi-letter mode with BOTH standard fee `f_std` paid by `sourceₛ.times offerₛ.2`
and attenuated fee `f_att` bounded by `Call * slotCoeff * δ^(-3/2) * sourceₛ.value`, the minimum
`f_min := min f_std f_att` satisfies `(sourceₛ.times offerₛ.2).Pays ... ((w / C_stage) * f_min)`
WITHOUT needing positivity of `offerₛ.2.coefficient`! -/
private lemma min_fee_attenuated_pays
    {h δ τ w f_std f_att C_U C_V C_Z : ℝ}
    (hh : 0 < h) (h1 : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ) (hw : 0 ≤ w)
    (hCU : 0 ≤ C_U) (hCV : 0 ≤ C_V) (hCZ : 0 ≤ C_Z)
    (hf_std0 : 0 ≤ f_std) (hf_att0 : 0 ≤ f_att)
    (sourceₛ offer₂ : ForcingSeedRate) (slotCoeff : ℝ≥0) (deg : ℕ)
    (hstdPays : (sourceₛ.times offer₂).Pays h δ τ (deg + 1) f_std)
    (hattBound : w * f_att ≤
      (2 * max C_U (max C_V C_Z)) * (slotCoeff : ℝ) * δ ^ (-3 / 2 : ℝ) * sourceₛ.value h δ τ deg) :
    let C_stage := stageAttenuationFactor C_U C_V C_Z slotCoeff offer₂.coefficient
    (sourceₛ.times offer₂).Pays h δ τ (deg + 1) ((w / C_stage) * min f_std f_att) := by
  intro C_stage
  have hC1 : 1 ≤ C_stage := one_le_stageAttenuationFactor C_U C_V C_Z slotCoeff offer₂.coefficient
  have hCPos : 0 < C_stage := zero_lt_one.trans_le hC1
  have hmin0 : 0 ≤ min f_std f_att := le_min hf_std0 hf_att0
  have hscaled0 : 0 ≤ (w / C_stage) * min f_std f_att := mul_nonneg (div_nonneg hw hCPos.le) hmin0
  refine ⟨hscaled0, ?_⟩
  by_cases hoff0 : (offer₂.coefficient : ℝ) = 0
  · have hval0 : (sourceₛ.times offer₂).value h δ τ (deg + 1) = 0 := by
      rw [ForcingSeedRate.value_times sourceₛ offer₂ hh hδ τ deg 1]
      unfold ForcingSeedRate.value
      rw [hoff0]
      ring
    have hstd0 : f_std = 0 := le_antisymm (hstdPays.bound.trans_eq hval0) hf_std0
    have hminEq0 : min f_std f_att = 0 := by rw [hstd0, min_eq_left hf_att0]
    rw [hminEq0, mul_zero, hval0]
  · have hoffPos : 0 < (offer₂.coefficient : ℝ) := lt_of_le_of_ne offer₂.coefficient.2 (Ne.symm hoff0)
    have hpowGe1 : (1 : ℝ) ≤ h ^ (-(offer₂.loss : ℝ) * τ) := by
      rw [← Real.rpow_zero h]
      exact Real.rpow_le_rpow_of_exponent_ge hh h1 (by nlinarith only [offer₂.loss.2, hτ])
    have hoffVal : (offer₂.coefficient : ℝ) * δ ^ (-3 / 2 : ℝ) ≤ offer₂.value h δ τ 1 := by
      unfold ForcingSeedRate.value
      have h1' : (offer₂.coefficient : ℝ) * 1 ≤ (offer₂.coefficient : ℝ) * h ^ (-(offer₂.loss : ℝ) * τ) :=
        mul_le_mul_of_nonneg_left hpowGe1 offer₂.coefficient.2
      have h2' := mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hδ.le (-3 / 2 : ℝ))
      simpa only [Nat.cast_one, mul_one] using h2'
    have hsrc0 : 0 ≤ sourceₛ.value h δ τ deg := sourceₛ.value_nonneg hh.le hδ.le τ deg
    have hCallNN : 0 ≤ 2 * max C_U (max C_V C_Z) := by
      have : 0 ≤ max C_U (max C_V C_Z) := hCU.trans (le_max_left _ _)
      linarith only [this]
    have hratioNN : 0 ≤ (slotCoeff : ℝ) / (offer₂.coefficient : ℝ) := div_nonneg slotCoeff.2 hoffPos.le
    have hCge : (2 * max C_U (max C_V C_Z)) * ((slotCoeff : ℝ) / (offer₂.coefficient : ℝ)) ≤ C_stage :=
      le_max_right _ _
    have htimesEq : (sourceₛ.times offer₂).value h δ τ (deg + 1) =
        sourceₛ.value h δ τ deg * offer₂.value h δ τ 1 :=
      ForcingSeedRate.value_times sourceₛ offer₂ hh hδ τ deg 1
    have hwmin : w * min f_std f_att ≤ C_stage * (sourceₛ.times offer₂).value h δ τ (deg + 1) := by
      calc
        w * min f_std f_att ≤ w * f_att := mul_le_mul_of_nonneg_left (min_le_right _ _) hw
        _ ≤ (2 * max C_U (max C_V C_Z)) * (slotCoeff : ℝ) * δ ^ (-3 / 2 : ℝ) * sourceₛ.value h δ τ deg := hattBound
        _ = ((2 * max C_U (max C_V C_Z)) * ((slotCoeff : ℝ) / (offer₂.coefficient : ℝ))) *
              (sourceₛ.value h δ τ deg * ((offer₂.coefficient : ℝ) * δ ^ (-3 / 2 : ℝ))) := by
              field_simp [hoffPos.ne']
        _ ≤ ((2 * max C_U (max C_V C_Z)) * ((slotCoeff : ℝ) / (offer₂.coefficient : ℝ))) *
              (sourceₛ.value h δ τ deg * offer₂.value h δ τ 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hoffVal hsrc0)
                (mul_nonneg hCallNN hratioNN)
        _ = ((2 * max C_U (max C_V C_Z)) * ((slotCoeff : ℝ) / (offer₂.coefficient : ℝ))) *
              (sourceₛ.times offer₂).value h δ τ (deg + 1) := by rw [htimesEq]
        _ ≤ C_stage * (sourceₛ.times offer₂).value h δ τ (deg + 1) :=
              mul_le_mul_of_nonneg_right hCge ((sourceₛ.times offer₂).value_nonneg hh.le hδ.le τ (deg + 1))
    rw [div_mul_eq_mul_div, div_le_iff₀ hCPos]
    linarith only [hwmin]

/-- **Band-0 Stage (`t : Fin 2`, covering BOTH Stage 0 `A₀` and Stage 1 `A₁`) Attenuated Return Window**:
Preserves the EXACT unmodified book rate `fee` from `enlarged_band0_coarse_return_read`, while
producing `LetterAttenuatedVelocityWindow live A.output b N P_mom d₀ fee tauₛ (t.val + 1) ... C_stage z`! -/
theorem stage_band0_attenuated_return_window
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    {U V Z : Weight} {t : Fin 2}
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (hmeshLe1 : (mesh : ℝ) ≤ 1)
    (hfitsCoarse : Real.sqrt (site.amplitude ^ blockExponent r) ≤ (mesh : ℝ))
    (hbody : ∀ c, A.spectrum.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (A.spectrum.origin c) (idx c))
    (hmask : ∀ c, (A.spectrum.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (A.spectrum.origin c) (idx c))
    (actual :
      let live := site.withMaterialPhases phase wave
      let depthₛ := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depthₛ t.castSucc
      let orderₛ := quarticFeedbackSourceOrder m₀ depthₛ t.castSucc
      let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
      let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
      let tauₛ := parsₛ.β + parsₛ.η
      let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
        m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n)
      let offerₛ := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
        (ratesₛ t.castSucc) grade₀ depthₛ (pricesₛ.det t.castSucc)
      ((∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → Word,
        ∀ a : Fin A.spectrum.count, 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card →
          let base := mixedGridWord live A.spectrum.labels A.spectrum.origin geometry a
          let mask := fun y : X => A.spectrum.partition (mixedGridCell A.spectrum.labels a)
            ((site.chart base.source).symm y)
          ((ratesₛ t.castSucc).words j β basis ({base.blank with seed := 1} : Word)
              (site.chart base.source) site.G site.slope site.amplitude orderₛ ∧
            base.domain ∩ tsupport mask ⊆ base.outerBody ∧
            (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
            base.exponent = blockExponent r ∧
            site.amplitude ^ parsₛ.detLoss ≤ (pricesₛ.det t.castSucc : ℝ) * base.determinant ∧
            base.samples = A.spectrum.body (mixedGridCell A.spectrum.labels a)) ∧
          let D₀ := base.prepaidMaterialCell j live U V Z t.castSucc mask orderₛ
            (pricesₛ.mask t.castSucc) (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) tauₛ
          let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase D₀.source) (live.wavelength D₀.source)
          tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body ∧
          (∀ y ∈ D₀.domain, ∀ c : Fin (criticalDim n),
            let geo := D₀.geometry j (site.chart D₀.source) site.G site.slope site.amplitude
            let envA := fun d : Fin (depthₛ + 1) => (geo.envelopes D₀.forcing d.val).1
            let envB := fun d : Fin (depthₛ + 1) => (geo.envelopes D₀.forcing d.val).2
            (fun x => ((A.modes a).realField ((site.chart D₀.source).symm x) c : ℂ) +
              Complex.I * ((A.modes a).imagField ((site.chart D₀.source).symm x) c : ℂ)) =ᶠ[𝓝 y]
              fun x => materialIntegerPhase D₀.label D₀.phase D₀.wavelength x *
                integerComplexEnvelope (∑ d, envA d) (∑ d, envB d) c x) ∧
          ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed * offerₛ.2.value site.amplitude site.δ 0 1 ∧
            ∀ N ≤ grade₀ + 2, ∀ v : Pos,
              let fee := (max 1 ((v : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent))) ^ N * f
              let e := site.chart D₀.source
              ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e x (some a)).1) fee ∧
              ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e x (some a)).2) fee))
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave A.spectrum cover)
    (overlap : ∀ x, (A.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (charged : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) *
      ((pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β +
       (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).η))
    (unique : Injective (fun c => (A.spectrum.origin c, idx c)))
    (sourceBody : ∀ c, A.spectrum.body c =
      site.chart (A.spectrum.origin c) '' tsupport (A.spectrum.partition c))
    (width : site.exponent = blockExponent r +
      2 * (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β)
    (R_harm fixed growth : ℝ≥0)
    (keyOwner : Reg → «ι») (keyCenter : Reg → E n) (keyScale : Reg → Pos) (P_mom : ℕ)
    (one : EnlargedBand0AttenuatedHarmonicReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A
      origin mesh idx R_harm keyOwner keyCenter keyScale P_mom
      (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) t.castSucc + 2) fixed growth)
    {C_U C_V : ℝ} (hCU : 0 ≤ C_U) (hCV : 0 ≤ C_V) :
    let live := site.withMaterialPhases phase wave
    let depthₛ := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depthₛ t.castSucc
    let orderₛ := quarticFeedbackSourceOrder m₀ depthₛ t.castSucc
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
    let tauₛ := parsₛ.β + parsₛ.η
    let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n)
    let offerₛ := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ t.castSucc) grade₀ depthₛ (pricesₛ.det t.castSucc)
    let ret := subsetGermReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ t.castSucc) grade₀ depthₛ (pricesₛ.det t.castSucc)
    let sourceₛ := (bookₛ.1 t.castSucc).positiveRate
    let d₀ : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent r),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let cellCount := enlargedHistoryCellRate «ι» n R_harm pricesₛ.primaryCount
    let rate := historyFineSingleRate sourceₛ grade₀ fixed growth
    let manyₛ := mixedActiveSeedRate (t.val + 2) pricesₛ.primaryCount
      (ForcingSeedRate.fixed (nativeGridCountRate «ι» n)) (sourceₛ.times offerₛ.2)
    let combined := (cellCount.times rate).plus manyₛ
    let fee := (cost.mean t).plus ((ForcingSeedRate.fixed (pricesₛ.chart t)).times combined)
    let C_stage := stageAttenuationFactor C_U C_V 0 ret.2.coefficient offerₛ.2.coefficient
    ret.1 * ((pricesₛ.det t.castSucc : ℝ) * site.amplitude ^ (physicalFeedbackGain r)) ≤ 1 →
    (∀ key : Reg, ∀ o z, z ∈ site.obs o →
      LetterAttenuatedVelocityWindow live U o orderₛ P_mom d₀ (bookₛ.2 0) tauₛ 0
        keyOwner keyCenter keyScale key C_U z) →
    (1 ≤ t.val → ∀ key : Reg, ∀ o z, z ∈ site.obs o →
      LetterAttenuatedVelocityWindow live V o orderₛ P_mom d₀ (bookₛ.2 1) tauₛ 1
        keyOwner keyCenter keyScale key C_V z) →
    ∀ k : Fin 3, t.castSucc < k → ∀ meanRate : ForcingSeedRate, (meanRate = cost.mean t ∨ A.mean.count = 0) →
      ∀ key : Reg, ∀ b z, z ∈ site.obs b →
      LetterAttenuatedVelocityWindow live A.output b (quarticFeedbackSourceOrder m₀ depthₛ k)
        P_mom d₀ (meanRate.plus ((ForcingSeedRate.fixed (pricesₛ.chart t)).times combined)) tauₛ (t.val + 1)
        keyOwner keyCenter keyScale key C_stage z := by
  classical
  intro live depthₛ grade₀ orderₛ ratesₛ windowsₛ pricesₛ parsₛ tauₛ bookₛ offerₛ ret sourceₛ d₀
    cellCount rate manyₛ combined fee C_stage hgainSubCap hUatt hVatt k later meanRate hmeanChoice key b z hz
  let N := quarticFeedbackSourceOrder m₀ depthₛ k
  let p := (site.chart b).symm z
  let w_att : ℝ := (keyAttenWeight site keyOwner keyCenter keyScale key p) ^ P_mom
  have hw1 : 1 ≤ w_att := one_le_pow₀ (one_le_keyAttenWeight site keyOwner keyCenter keyScale key p)
  have hwPos : 0 < w_att := zero_lt_one.trans_le hw1
  have hC1 : 1 ≤ C_stage := one_le_stageAttenuationFactor C_U C_V 0 ret.2.coefficient offerₛ.2.coefficient
  have hCPos : 0 < C_stage := zero_lt_one.trans_le hC1
  have hbelow : N ≤ grade₀ + 2 := quarticFeedback_earlier_order m₀ depthₛ t.castSucc k later
  have hd₀SqPos : 0 < site.amplitude ^ blockExponent r := Real.rpow_pos_of_pos site.positive _
  have hδPos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have htauNN : 0 ≤ tauₛ := add_nonneg parsₛ.beta_pos.le parsₛ.eta_pos.le
  have hδLe : site.δ ≤ site.amplitude ^ blockExponent r := by
    change site.amplitude ^ site.exponent ≤ site.amplitude ^ blockExponent r
    rw [width]
    exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) parsₛ.beta_pos.le))
  have hd₀Le1 : (d₀ : ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small (blockExponent_pos r).le)).trans_eq
      Real.sqrt_one
  let rad := (R_harm : ℝ) * (mesh : ℝ) * site.amplitude ^ (-parsₛ.β)
  let cells := Finset.univ.filter (fun c : Cut =>
    (tsupport (A.spectrum.partition c)).Nonempty ∧
    site.chart (A.spectrum.origin c) p ∈ closedBall
      (nativeGridCenter (origin (A.spectrum.origin c)) mesh (idx c)) rad)
  have bill := enlarged_history_fine_return_cells (t := t) site phase wave cover rooms
    parsₛ.β tauₛ parsₛ.beta_pos.le (le_add_of_nonneg_right parsₛ.eta_pos.le) R_harm
    pricesₛ.primaryCount charged loss origin mesh idx unique p
  -- Per-mode data with BOTH standard and attenuated fees at `p`
  have per (a : Fin A.spectrum.count) :
      ∃ (o : «ι») (domain sample body : Set X) (f : ℝ),
        let e := site.chart o
        let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase o) (live.wavelength o)
        ((IsOpen domain ∧ body ⊆ sample ∧ sample ⊆ domain ∧
          domain ⊆ e.target ∧ e.symm '' body ⊆ site.window o) ∧
          tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' body) ∧
        (p ∈ e.symm '' body →
          ForcingJet N d₀ domain {e p} (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f ∧
          ForcingJet N d₀ domain {e p} (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f) ∧
        ((mixedGridLabel A.spectrum.labels a).support.card ≤ 1 → p ∈ e.symm '' body →
          mixedGridCell A.spectrum.labels a ∈ cells ∧
          rate.Pays site.amplitude site.δ tauₛ (t.val + 1) f ∧
          (key ∈ (A.output.label a).support →
            rate.Pays site.amplitude site.δ tauₛ (t.val + 1) ((w_att / C_stage) * f))) ∧
        (2 ≤ (mixedGridLabel A.spectrum.labels a).support.card → p ∈ e.symm '' body →
          p ∈ tsupport (A.spectrum.partition (mixedGridCell A.spectrum.labels a)) ∧
          (sourceₛ.times offerₛ.2).Pays site.amplitude site.δ tauₛ (t.val + 1) f ∧
          (key ∈ (A.output.label a).support →
            (sourceₛ.times offerₛ.2).Pays site.amplitude site.δ tauₛ (t.val + 1) ((w_att / C_stage) * f))) := by
    by_cases hs : (mixedGridLabel A.spectrum.labels a).support.card ≤ 1
    · let c := mixedGridCell A.spectrum.labels a
      have active : (tsupport (A.spectrum.partition c)).Nonempty := by
        have selected : mixedGridLabel A.spectrum.labels a ∈ A.spectrum.labels c :=
          (mixedGridIndex A.spectrum.labels a).2.property
        unfold RegisteredGridSpectrum.labels at selected
        obtain ⟨_, _, _, w, hw, _⟩ := selectedReturnWordSet_spec selected
        rw [sourceBody] at hw
        obtain ⟨x, hx, _⟩ := hw
        exact ⟨x, hx⟩
      obtain ⟨owner, D₀, B₀, u, f, op, inside, target, window, ball, carried, span, re, im, hattSingle, amount⟩ :=
        one a hs
      let e := site.chart owner
      let held := tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField
      let body := B₀ ∩ e.symm ⁻¹' held
      have supported : held ⊆ e.symm '' body := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := carried hy
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      have hgeom : (IsOpen D₀ ∧ body ⊆ B₀ ∧ B₀ ⊆ D₀ ∧ D₀ ⊆ e.target ∧ e.symm '' body ⊆ site.window owner) ∧
          held ⊆ e.symm '' body :=
        ⟨⟨op, inter_subset_left, inside, target, (Set.image_mono inter_subset_left).trans window⟩, supported⟩
      by_cases hhit : p ∈ e.symm '' body ∧ key ∈ (A.output.label a).support
      · obtain ⟨⟨x_p, hx_p, hx_eq⟩, hkeyIn⟩ := hhit
        have hxTarget : x_p ∈ e.target := target (inside hx_p.1)
        have hepEq : e p = x_p := by rw [← hx_eq]; exact e.right_inv hxTarget
        have hesymmEq : e.symm (e p) = p := by rw [hepEq, hx_eq]
        have hsingJet := hattSingle key hkeyIn (e p) (by rw [hepEq]; exact hx_p.1)
        rw [hesymmEq] at hsingJet
        obtain ⟨fee_z, hfeeNN, hreZ, himZ, hPaysW, hPaysZ⟩ :=
          band0_highOrder_home_attenuated site.positive hδPos hd₀SqPos hδLe span hw1
            sourceₛ fixed growth hsingJet.1 hsingJet.2 re.budget.2.1 amount
        have hreN : ForcingJet N d₀ D₀ {e p} (fun x => (fullIntegerVelocityOperators
            (WeightCarrierTable.integer A.output.weight A.output.label (live.phase owner) (live.wavelength owner))
            e x (some a)).1) fee_z := by
          have h1 := hreZ.change_width (v := d₀) hbelow Subset.rfl Subset.rfl
          rw [div_self d₀.property.ne', max_self, one_pow, one_mul] at h1
          exact h1
        have himN : ForcingJet N d₀ D₀ {e p} (fun x => (fullIntegerVelocityOperators
            (WeightCarrierTable.integer A.output.weight A.output.label (live.phase owner) (live.wavelength owner))
            e x (some a)).2) fee_z := by
          have h1 := himZ.change_width (v := d₀) hbelow Subset.rfl Subset.rfl
          rw [div_self d₀.property.ne', max_self, one_pow, one_mul] at h1
          exact h1
        have hPaysScaled : rate.Pays site.amplitude site.δ tauₛ (t.val + 1) ((w_att / C_stage) * fee_z) := by
          have hle : (w_att / C_stage) * fee_z ≤ w_att * fee_z := by
            rw [div_mul_eq_mul_div]
            exact div_le_self (mul_nonneg hwPos.le hfeeNN) hC1
          exact hPaysW.down (mul_nonneg (div_nonneg hwPos.le hCPos.le) hfeeNN) hle
        refine ⟨owner, D₀, B₀, body, fee_z, hgeom, fun _ => ⟨hreN, himN⟩, ?_,
          fun h => False.elim (Nat.not_succ_le_self 1 (h.trans hs))⟩
        intro _ touched
        obtain ⟨x, hx, eq⟩ := touched
        have present : p ∈ held := by rw [← eq]; exact hx.2
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, active, ball p present⟩, hPaysZ, fun _ => hPaysScaled⟩
      · obtain ⟨pay, first, second, spent⟩ :=
          band0_highOrder_home site.positive hδPos hd₀SqPos hδLe span sourceₛ fixed growth re im amount
        refine ⟨owner, D₀, B₀, body, pay, hgeom, ?_, ?_,
          fun h => False.elim (Nat.not_succ_le_self 1 (h.trans hs))⟩
        · intro touched
          obtain ⟨x_p, hx_p, hx_eq⟩ := touched
          have hepIn : e p ∈ B₀ := by
            rw [← hx_eq, e.right_inv (target (inside hx_p.1))]; exact hx_p.1
          have h1 := first.change_width (v := d₀) hbelow Subset.rfl (Set.singleton_subset_iff.mpr hepIn)
          have h2 := second.change_width (v := d₀) hbelow Subset.rfl (Set.singleton_subset_iff.mpr hepIn)
          rw [div_self d₀.property.ne', max_self, one_pow, one_mul] at h1 h2
          exact ⟨h1, h2⟩
        · intro _ touched
          obtain ⟨x, hx, eq⟩ := touched
          have present : p ∈ held := by rw [← eq]; exact hx.2
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, active, ball p present⟩, spent, fun hkeyIn => ?_⟩
          exact False.elim (hhit ⟨⟨x, hx, eq⟩, hkeyIn⟩)
    · have ha : 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card := Nat.lt_of_not_ge hs
      rcases actual with pure | ⟨geometry, rows⟩
      · exact False.elim (Nat.not_succ_le_self 1 (ha.trans (pure a)))
      let base := mixedGridWord live A.spectrum.labels A.spectrum.origin geometry a
      let c := mixedGridCell A.spectrum.labels a
      let e := site.chart base.source
      let mask := fun y : X => A.spectrum.partition c (e.symm y)
      let D₀ := base.prepaidMaterialCell j live U V Z t.castSucc mask orderₛ
        (pricesₛ.mask t.castSucc) (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) tauₛ
      let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase D₀.source) (live.wavelength D₀.source)
      obtain ⟨⟨hblank, houter, hinside, hexp, hfloor, hsamples⟩, hcarried, hgerm, f_std, hf0, hfLe, hreadStd⟩ := rows a ha
      have killed (y : X) (dead : mask y = 0) : D₀.forcing.1 y = 0 ∧ D₀.forcing.2 y = 0 := by
        simp only [D₀, MixedIntegerWord.prepaidMaterialCell, MixedIntegerWord.withFoldedSource,
          quarticFoldedSourceRows, dead, zero_smul, and_self]
      have placed : D₀.body ⊆ D₀.outerBody := by
        apply mixedWordBody_subset D₀.forcing hblank.compact.isClosed
        intro y hy outside
        exact killed y (notMem_tsupport_iff_eventuallyEq.mp (fun h => outside (houter ⟨hy, h⟩))).eq_of_nhds
      have hbodySample : D₀.body ⊆ D₀.samples := placed.trans hblank.sampledBody
      have htarget : D₀.body ⊆ e.target := hbodySample.trans (hblank.sample.trans hblank.inChart)
      have hgeom : (IsOpen D₀.domain ∧ D₀.body ⊆ D₀.samples ∧ D₀.samples ⊆ D₀.domain ∧
          D₀.domain ⊆ e.target ∧ e.symm '' D₀.body ⊆ site.window D₀.source) ∧
          tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' D₀.body :=
        ⟨⟨hblank.openDomain, hbodySample, hblank.sample, hblank.inChart,
          (Set.image_mono placed).trans hinside⟩, hcarried⟩
      have hmaskSupp : e.symm '' D₀.body ⊆ tsupport (A.spectrum.partition c) :=
        mixedWordBody_subset_material_support e D₀ (A.spectrum.partition c) htarget
          (fun y _ zero => killed y zero)
      -- Standard fee `f_std` is paid by `sourceₛ.times offerₛ.2`
      have hstdPays : (sourceₛ.times offerₛ.2).Pays site.amplitude site.δ tauₛ (t.val + 1) f_std := by
        have hsrcPaid : sourceₛ.Pays site.amplitude site.δ tauₛ t.val (sourceₛ.value site.amplitude site.δ tauₛ t.val) :=
          ⟨sourceₛ.value_nonneg site.positive.le hδPos.le _ _, le_rfl⟩
        have hprop : f_std ≤ sourceₛ.value site.amplitude site.δ tauₛ t.val *
            offerₛ.2.value site.amplitude site.δ 0 1 := by
          change f_std ≤ ((bookₛ.1 t.castSucc).positiveRate).value site.amplitude site.δ tauₛ t.val *
            offerₛ.2.value site.amplitude site.δ 0 1
          dsimp only [bookₛ]
          rw [prepaidGridBook_stage (κ := Reg) («ι» := «ι») (q := q) (M := M)
            j β basis m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n) t.castSucc]
          exact hfLe
        apply hsrcPaid.mul_slot site.positive hδPos hf0
        refine hprop.trans (mul_le_mul_of_nonneg_left ?_ hsrcPaid.nonneg)
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hδPos.le _)
        apply mul_le_mul_of_nonneg_left _ offerₛ.2.coefficient.2
        exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small
          (mul_le_mul_of_nonpos_left htauNN (neg_nonpos.mpr offerₛ.2.loss.2))
      have hratio1 : max 1 ((d₀ : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent)) = 1 := by
        have : D₀.exponent = blockExponent r := hexp
        rw [this]
        change max 1 ((d₀ : ℝ) / (d₀ : ℝ)) = 1
        rw [div_self d₀.property.ne', max_self]
      have hstdJets : ForcingJet N d₀ D₀.domain D₀.samples
            (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f_std ∧
          ForcingJet N d₀ D₀.domain D₀.samples
            (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f_std := by
        have hj := hreadStd N hbelow d₀
        dsimp only at hj
        rw [hratio1, one_pow, one_mul] at hj
        exact hj
      by_cases hhit : p ∈ e.symm '' D₀.body ∧ key ∈ (A.output.label a).support
      · obtain ⟨⟨z_a, hz_body, hz_eq⟩, hkeyIn⟩ := hhit
        have hz_samp : z_a ∈ D₀.samples := hbodySample hz_body
        have hz_dom : z_a ∈ D₀.domain := hblank.sample hz_samp
        have hz_targ : z_a ∈ e.target := hblank.inChart hz_dom
        have hepEq : e p = z_a := by rw [← hz_eq]; exact e.right_inv hz_targ
        -- Build `hraw : (ratesₛ t.castSucc).words ... D₀` via `prepaid_geometry_of_mask_samples`
        have hband := prepaid_nativeGrid_band parsₛ site.positive site.small
          (pricesₛ.determinant t.castSucc).property hfloor (Or.inl hexp)
        have hdelta : site.δ = site.amplitude ^ (blockExponent r + 2 * parsₛ.β) :=
          congrArg (fun x : ℝ => site.amplitude ^ x) width
        have hdw : site.δ ≤ site.amplitude ^ D₀.exponent := hdelta.trans_le hband.1
        have hdetFloor : site.δ ^ (1 / 2 : ℝ) ≤ (pricesₛ.det t.castSucc : ℝ) * D₀.determinant := by
          rw [hdelta]; exact hband.2.2.2.1
        have hgainSub : ret.1 * (site.amplitude ^ D₀.exponent /
            (Real.sqrt (site.amplitude ^ D₀.exponent) * D₀.determinant)) ≤ 1 :=
          (mul_le_mul_of_nonneg_left hband.2.2.2.2
            (zero_le_one.trans (subsetGermReturn_bounds (κ := Reg) («ι» := «ι») (q := q) (M := M)
              j β basis (ratesₛ t.castSucc) grade₀ depthₛ (pricesₛ.det t.castSucc)).1)).trans hgainSubCap
        have hpts : ∀ z' ∈ base.samples ∩ tsupport mask,
            Nonempty (MixedCellPointTables base live U V Z t.castSucc orderₛ mask
              (pricesₛ.mask t.castSucc) (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) tauₛ z') := by
          intro z' hz'
          have hsrc' : z' ∈ physicalGridSourceBody site.atlas site.center site.scale origin mesh
              (A.spectrum.origin c) (idx c) := by
            rw [← hbody c, ← hsamples]; exact hz'.1
          have hseen' := (physicalGridSourceBody_spec site.atlas site.center site.scale origin mesh
            (A.spectrum.origin c) (idx c) site.smallScale).2.1 hsrc'
          have hnative : mask = physicalGridMask site.atlas site.center site.scale origin mesh
              (A.spectrum.origin c) (idx c) ∘ (e.symm : X → M) := by
            funext y; exact congrFun (hmask c) (e.symm y)
          have hfit' : Real.sqrt (site.amplitude ^ base.exponent) ≤ (mesh : ℝ) := by
            rw [hexp]; exact hfitsCoarse
          have hd₀Eq : (⟨Real.sqrt (site.amplitude ^ base.exponent),
              Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos) = d₀ :=
            Subtype.ext (show Real.sqrt (site.amplitude ^ base.exponent) = Real.sqrt (site.amplitude ^ blockExponent r) by
              rw [hexp])
          rw [hnative]
          exact base.observedGridPointTable live origin mesh (idx c) orderₛ hmeshLe1 hfit'
            hblank.openDomain hblank.inChart z' (hblank.sample hz'.1) hsrc' U V Z t.castSucc
            (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) tauₛ
            (by
              change live.observedVelocityWindow U base.source orderₛ
                ⟨Real.sqrt (site.amplitude ^ base.exponent), _⟩ (bookₛ.2 0) tauₛ 0 z'
              rw [hd₀Eq]; exact (hUatt key _ z' hseen').to_observedVelocityWindow)
            (fun h1 => by
              change live.observedVelocityWindow V base.source orderₛ
                ⟨Real.sqrt (site.amplitude ^ base.exponent), _⟩ (bookₛ.2 1) tauₛ 1 z'
              rw [hd₀Eq]; exact (hVatt h1 key _ z' hseen').to_observedVelocityWindow)
            (fun h2 => absurd h2 (by omega))
        have hoffMask (y : X) (hy : y ∈ base.domain) (miss : y ∉ base.outerBody) : mask y = 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp (fun h => miss (houter ⟨hy, h⟩))).eq_of_nhds
        have hraw : (ratesₛ t.castSucc).words j β basis D₀ e site.G site.slope site.amplitude orderₛ :=
          base.prepaid_geometry_of_mask_samples j β basis live (ratesₛ t.castSucc) U V Z t.castSucc orderₛ
            mask (pricesₛ.mask t.castSucc) (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) tauₛ htauNN
            hblank hoffMask hband.2.1 (fun z' hz' => (hpts z' hz').some)
        -- Mask jet and `z_a ∈ site.obs D₀.source`
        have hsrcZ : z_a ∈ physicalGridSourceBody site.atlas site.center site.scale origin mesh
            (A.spectrum.origin c) (idx c) := by
          rw [← hbody c, ← hsamples]; exact hz_samp
        have hseenZ := (physicalGridSourceBody_spec site.atlas site.center site.scale origin mesh
          (A.spectrum.origin c) (idx c) site.smallScale).2.1 hsrcZ
        have hd₀Eq : (⟨Real.sqrt (site.amplitude ^ D₀.exponent),
            Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩ : Pos) = d₀ :=
          Subtype.ext (show Real.sqrt (site.amplitude ^ base.exponent) = Real.sqrt (site.amplitude ^ blockExponent r) by
            rw [hexp])
        have hMaskSpec := carrierObservationCutoffPrice_spec live orderₛ origin mesh hmeshLe1
          D₀.source (idx c) d₀ hfitsCoarse D₀.domain hblank.openDomain hblank.inChart z_a hz_dom hsrcZ tauₛ
        have hMaskNative : mask = physicalGridMask site.atlas site.center site.scale origin mesh
            D₀.source (idx c) ∘ (e.symm : X → M) := by
          funext y; exact congrFun (hmask c) (e.symm y)
        have hMaskJet : ForcingJet orderₛ d₀ D₀.domain {z_a} mask (carrierObservationCutoffPrice site.atlas orderₛ) := by
          rw [hMaskNative]; exact hMaskSpec.1
        have hcutEq : pricesₛ.mask t.castSucc = ForcingSeedRate.fixed (carrierObservationCutoffPrice site.atlas orderₛ) := rfl
        -- Invoke `attenuated_multiLetter_velocity_of_germ`!
        obtain ⟨f_att, hf_att0, hattBound, hreAtt, himAtt⟩ :=
          attenuated_multiLetter_velocity_of_germ (q := q) j β basis site phase wave
            (ratesₛ t.castSucc) m₀ depthₛ (pricesₛ.det t.castSucc) A.output a base mask
            (pricesₛ.mask t.castSucc) (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) tauₛ htauNN rfl
            keyOwner keyCenter keyScale key P_mom hkeyIn hCU hCV le_rfl
            hdw hband.2.1 hdetFloor hgainSub hraw hoffMask
            (fun y hy coord => hgerm y hy coord)
            z_a hz_samp (carrierObservationCutoffPrice site.atlas orderₛ)
            (by rw [hd₀Eq]; exact hMaskJet)
            (by rw [hcutEq]; exact hMaskSpec.2)
            (by rw [hd₀Eq]; exact hUatt key D₀.source z_a hseenZ)
            (fun h1 => by rw [hd₀Eq]; exact hVatt h1 key D₀.source z_a hseenZ)
            (fun h2 => absurd h2 (by omega))
        -- Lower order to `N ≤ grade₀ + 2` and take `f_min := min f_std f_att`!
        have hreAttN : ForcingJet N d₀ D₀.domain {z_a}
            (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f_att := by
          have h1 := (hd₀Eq ▸ hreAtt).change_width (v := d₀) hbelow Subset.rfl Subset.rfl
          rw [div_self d₀.property.ne', max_self, one_pow, one_mul] at h1
          exact h1
        have himAttN : ForcingJet N d₀ D₀.domain {z_a}
            (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f_att := by
          have h1 := (hd₀Eq ▸ himAtt).change_width (v := d₀) hbelow Subset.rfl Subset.rfl
          rw [div_self d₀.property.ne', max_self, one_pow, one_mul] at h1
          exact h1
        have hstdSing1 : ForcingJet N d₀ D₀.domain {z_a}
            (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f_std := by
          have h1 := hstdJets.1.change_width (v := d₀) le_rfl Subset.rfl (Set.singleton_subset_iff.mpr hz_samp)
          rw [div_self d₀.property.ne', max_self, one_pow, one_mul] at h1
          exact h1
        have hstdSing2 : ForcingJet N d₀ D₀.domain {z_a}
            (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f_std := by
          have h1 := hstdJets.2.change_width (v := d₀) le_rfl Subset.rfl (Set.singleton_subset_iff.mpr hz_samp)
          rw [div_self d₀.property.ne', max_self, one_pow, one_mul] at h1
          exact h1
        let f_min := min f_std f_att
        have hminPays : (sourceₛ.times offerₛ.2).Pays site.amplitude site.δ tauₛ (t.val + 1) f_min :=
          hstdPays.down (le_min hf0 hf_att0) (min_le_left _ _)
        have hsrcEq : (foldedPhysicalSeedRate j orderₛ 1 (pricesₛ.mask t.castSucc)
            (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) t.castSucc).positiveRate = sourceₛ := by
          dsimp only [sourceₛ]
          rw [prepaidGridBook_stage (κ := Reg) («ι» := «ι») (q := q) (M := M)
            j β basis m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n) t.castSucc]
        have hsymmEq : (site.chart D₀.source).symm z_a = p := hz_eq
        change (keyAttenWeight site keyOwner keyCenter keyScale key ((site.chart D₀.source).symm z_a)) ^ P_mom * f_att ≤ _ at hattBound
        rw [hsymmEq, hsrcEq] at hattBound
        have hminAttPays := min_fee_attenuated_pays site.positive site.small hδPos htauNN hwPos.le
          hCU hCV le_rfl hf0 hf_att0 sourceₛ offerₛ.2 ret.2.coefficient t.val hstdPays hattBound
        refine ⟨D₀.source, D₀.domain, D₀.samples, D₀.body, f_min, hgeom, ?_,
          fun h => False.elim (hs h), ?_⟩
        · intro _
          have hsubZ : {(site.chart D₀.source) p} ⊆ ({z_a} : Set X) := fun x hx =>
            Set.mem_singleton_iff.mpr ((Set.mem_singleton_iff.mp hx).trans hepEq)
          have h1 := (forcingJet_min_bound hstdSing1 hreAttN).change_width (v := d₀) le_rfl Subset.rfl hsubZ
          have h2 := (forcingJet_min_bound hstdSing2 himAttN).change_width (v := d₀) le_rfl Subset.rfl hsubZ
          rw [div_self d₀.property.ne', max_self, one_pow, one_mul] at h1 h2
          exact ⟨h1, h2⟩
        · intro _ touched
          exact ⟨hmaskSupp touched, hminPays, fun _ => hminAttPays⟩
      · refine ⟨D₀.source, D₀.domain, D₀.samples, D₀.body, f_std, hgeom, ?_,
          fun h => False.elim (hs h), ?_⟩
        · intro touched
          obtain ⟨z_a, hz_body, hz_eq⟩ := touched
          have hepIn : e p ∈ D₀.samples := by
            rw [← hz_eq]
            change e (e.symm z_a) ∈ D₀.samples
            rw [e.right_inv (htarget hz_body)]
            exact hbodySample hz_body
          have h1 := hstdJets.1.change_width (v := d₀) le_rfl Subset.rfl (Set.singleton_subset_iff.mpr hepIn)
          have h2 := hstdJets.2.change_width (v := d₀) le_rfl Subset.rfl (Set.singleton_subset_iff.mpr hepIn)
          rw [div_self d₀.property.ne', max_self, one_pow, one_mul] at h1 h2
          exact ⟨h1, h2⟩
        · intro _ touched
          exact ⟨hmaskSupp touched, hstdPays, fun hkeyIn => False.elim (hhit ⟨touched, hkeyIn⟩)⟩
  choose owner domain samples body feeA rows using per
  let active := activeIntegerPacketModes site.chart owner body b z
  have occupied (a) (ha : a ∈ active) : p ∈ (site.chart (owner a)).symm '' body a :=
    (Finset.mem_filter.mp ha).2
  -- Call `history_fine_return_active` TWICE: once on `active`, once on `active.filter (key ∈ lab)`!
  have spent : combined.Pays site.amplitude site.δ tauₛ (t.val + 1) (∑ a ∈ active, feeA a) :=
    history_fine_return_active site phase wave A.spectrum cover rooms overlap
      tauₛ htauNN pricesₛ.primaryCount cellCount rate (sourceₛ.times offerₛ.2) charged loss
      p active feeA cells bill
      (fun a ha h => ⟨((rows a).2.2.1 h (occupied a ha)).1, ((rows a).2.2.1 h (occupied a ha)).2.1⟩)
      (fun a ha h => ⟨((rows a).2.2.2 h (occupied a ha)).1, ((rows a).2.2.2 h (occupied a ha)).2.1⟩)
  let activeKey := active.filter (fun a => key ∈ (A.output.label a).support)
  have spentKey : combined.Pays site.amplitude site.δ tauₛ (t.val + 1)
      (∑ a ∈ activeKey, (w_att / C_stage) * feeA a) :=
    history_fine_return_active site phase wave A.spectrum cover rooms overlap
      tauₛ htauNN pricesₛ.primaryCount cellCount rate (sourceₛ.times offerₛ.2) charged loss
      p activeKey (fun a => (w_att / C_stage) * feeA a) cells bill
      (fun a ha h =>
        let hmem := Finset.mem_filter.mp ha
        ⟨((rows a).2.2.1 h (occupied a hmem.1)).1, ((rows a).2.2.1 h (occupied a hmem.1)).2.2 hmem.2⟩)
      (fun a ha h =>
        let hmem := Finset.mem_filter.mp ha
        ⟨((rows a).2.2.2 h (occupied a hmem.1)).1, ((rows a).2.2.2 h (occupied a hmem.1)).2.2 hmem.2⟩)
  have hAttSum : w_att * (∑ a ∈ activeKey, feeA a) ≤
      C_stage * combined.value site.amplitude site.δ tauₛ (t.val + 1) := by
    have hb := spentKey.bound
    rw [← Finset.mul_sum, div_mul_eq_mul_div, div_le_iff₀ hCPos] at hb
    linarith only [hb]
  have htrans := (cost.physicalAtlasPrices_spec live r m₀).2.2 t k
  obtain ⟨O, feesM, hO, hit, hsub, hmodes, hmodesPays, hmodesAtt⟩ :=
    returned_velocity_attenuated_mode_window A.output site phase wave N d₀ hd₀Le1
      owner domain samples body (fun a => (rows a).1.1) (fun a => (rows a).1.2)
      (pricesₛ.chart t) htrans combined tauₛ (t.val + 1) b z hz key feeA
      (fun a ha => (rows a).2.1 (occupied a ha)) spent hAttSum
  rcases hmeanChoice with rfl | hcnt0
  · obtain ⟨meanFee, paidMean, derivatives⟩ := A.mean.jets t rfl b z hz
    have hmeanObs := finiteNormalMean_observed_jet live A.mean.summands b z hz
    have hmeanJet :
        ForcingJet N d₀ (site.chart b).target {z} (fun x => (fullIntegerVelocityOperators
          (WeightCarrierTable.integer A.output.weight A.output.label (live.phase b) (live.wavelength b))
          (site.chart b) x none).1) (∑ u, meanFee u) ∧
        ForcingJet N d₀ (site.chart b).target {z} (fun x => (fullIntegerVelocityOperators
          (WeightCarrierTable.integer A.output.weight A.output.label (live.phase b) (live.wavelength b))
          (site.chart b) x none).2) (∑ u, meanFee u) := by
      let htabM := WeightCarrierTable.integer A.output.weight A.output.label (live.phase b) (live.wavelength b)
      exact fullIntegerVelocityOperators_mean htabM (site.chart b)
        (nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) _ _) N d₀ (site.chart b).target {z}
        (site.chart b).open_target
        (Set.singleton_subset_iff.mpr (nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz))
        Subset.rfl (∑ u, meanFee u) paidMean.nonneg
        (fun l hl y hy => by
          rw [Set.mem_singleton_iff.mp hy]
          exact hmeanObs l (d₀ : ℝ) (d₀ : ℝ) d₀.property.le le_rfl meanFee
            (fun u => derivatives u l (hl.trans hbelow)))
    exact letterAttenuatedVelocityWindow_of_mean_and_modes htauNN hCPos.le (∑ u, meanFee u)
      hmeanJet paidMean hO hit hsub hmodes hmodesPays hmodesAtt
  · have hmeanZero : A.output.weight.mean = 0 := by
      change (∑ i ∈ (Finset.univ : Finset (Fin A.mean.count)), (A.mean.summands i).field) = 0
      have hE : IsEmpty (Fin A.mean.count) := by rw [hcnt0]; infer_instance
      exact Finset.sum_eq_zero fun i _ => IsEmpty.elim hE i
    have hmeanJet :
        ForcingJet N d₀ (site.chart b).target {z} (fun x => (fullIntegerVelocityOperators
          (WeightCarrierTable.integer A.output.weight A.output.label (live.phase b) (live.wavelength b))
          (site.chart b) x none).1) 0 ∧
        ForcingJet N d₀ (site.chart b).target {z} (fun x => (fullIntegerVelocityOperators
          (WeightCarrierTable.integer A.output.weight A.output.label (live.phase b) (live.wavelength b))
          (site.chart b) x none).2) 0 := by
      let htabM := WeightCarrierTable.integer A.output.weight A.output.label (live.phase b) (live.wavelength b)
      exact fullIntegerVelocityOperators_mean htabM (site.chart b)
        (nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) _ _) N d₀ (site.chart b).target {z}
        (site.chart b).open_target
        (Set.singleton_subset_iff.mpr (nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz))
        Subset.rfl 0 le_rfl (fun l _ y _ => by
          change (d₀ : ℝ) ^ l * ‖iteratedFDeriv ℝ (l + 1) (A.output.weight.mean ∘ (site.chart b).symm) y‖ ≤ 0
          rw [hmeanZero]
          change (d₀ : ℝ) ^ l * ‖iteratedFDeriv ℝ (l + 1) (fun _ : X => (0 : E (criticalDim n))) y‖ ≤ 0
          rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l) (0 : E (criticalDim n)), Pi.zero_apply, norm_zero, mul_zero])
    have hmeanPays : meanRate.Pays site.amplitude site.δ tauₛ (t.val + 1) 0 :=
      ⟨le_rfl, meanRate.value_nonneg site.positive.le hδPos.le tauₛ (t.val + 1)⟩
    exact letterAttenuatedVelocityWindow_of_mean_and_modes htauNN hCPos.le 0
      hmeanJet hmeanPays hO hit hsub hmodes hmodesPays hmodesAtt

/-- **Cross-Stage (`A_R`, Band 1 `meshFine`, zero mean, all labels `2 ≤ card`) Attenuated Return Window**:
Consumes `LetterAttenuatedVelocityWindow` for `U` and `P` on `live_both` at `(order₁, P_mom, meshFine)`
and produces `LetterAttenuatedVelocityWindow live_both A_R.output b order₂ P_mom meshFine ((bookOf K₂).2 2) τ 2 ... C_R z`! -/
theorem stage_cross_attenuated_return_window
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    {U P : Weight}
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A_R : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U P U 1 Cut)
    (hcount : A_R.mean.count = 0)
    (hallGe2 : ∀ a : Fin A_R.spectrum.count, 2 ≤ (mixedGridLabel A_R.spectrum.labels a).support.card)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (hmeshLe1 : (mesh : ℝ) ≤ 1)
    (hfitsFine : Real.sqrt (site.amplitude ^ (blockExponent r + 2 *
      (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β)) ≤ (mesh : ℝ))
    (hbody : ∀ c, A_R.spectrum.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (A_R.spectrum.origin c) (idx c))
    (hmask : ∀ c, (A_R.spectrum.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (A_R.spectrum.origin c) (idx c))
    (actual :
      let live := site.withMaterialPhases phase wave
      let depthₛ := nativeGridFeedbackDepth n r
      let grade₁ := quarticFeedbackBase m₀ depthₛ 1
      let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
      let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
      let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
      let tauₛ := parsₛ.β + parsₛ.η
      let fine := blockExponent r + 2 * parsₛ.β
      let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
        m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n)
      let offer₁ := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
        (ratesₛ 1) grade₁ depthₛ (pricesₛ.det 1)
      ((∀ a : Fin A_R.spectrum.count, (mixedGridLabel A_R.spectrum.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → Word,
        ∀ a : Fin A_R.spectrum.count, 2 ≤ (mixedGridLabel A_R.spectrum.labels a).support.card →
          let base := mixedGridWord live A_R.spectrum.labels A_R.spectrum.origin geometry a
          let mask := fun y : X => A_R.spectrum.partition (mixedGridCell A_R.spectrum.labels a)
            ((site.chart base.source).symm y)
          ((ratesₛ 1).words j β basis ({base.blank with seed := 1} : Word)
              (site.chart base.source) site.G site.slope site.amplitude order₁ ∧
            base.domain ∩ tsupport mask ⊆ base.outerBody ∧
            (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
            base.exponent = fine ∧
            site.amplitude ^ parsₛ.detLoss ≤ (pricesₛ.det 1 : ℝ) * base.determinant ∧
            base.samples = A_R.spectrum.body (mixedGridCell A_R.spectrum.labels a)) ∧
          let D₀ := base.prepaidMaterialCell j live U P U 1 mask order₁
            (pricesₛ.mask 1) (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) tauₛ
          let T := WeightCarrierTable.integer A_R.output.weight A_R.output.label (live.phase D₀.source) (live.wavelength D₀.source)
          tsupport (A_R.modes a).realField ∪ tsupport (A_R.modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body ∧
          (∀ y ∈ D₀.domain, ∀ c : Fin (criticalDim n),
            let geo := D₀.geometry j (site.chart D₀.source) site.G site.slope site.amplitude
            let envA := fun d : Fin (depthₛ + 1) => (geo.envelopes D₀.forcing d.val).1
            let envB := fun d : Fin (depthₛ + 1) => (geo.envelopes D₀.forcing d.val).2
            (fun x => ((A_R.modes a).realField ((site.chart D₀.source).symm x) c : ℂ) +
              Complex.I * ((A_R.modes a).imagField ((site.chart D₀.source).symm x) c : ℂ)) =ᶠ[𝓝 y]
              fun x => materialIntegerPhase D₀.label D₀.phase D₀.wavelength x *
                integerComplexEnvelope (∑ d, envA d) (∑ d, envB d) c x) ∧
          ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed * offer₁.2.value site.amplitude site.δ 0 1 ∧
            ∀ N ≤ grade₁ + 2, ∀ v : Pos,
              let fee := (max 1 ((v : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent))) ^ N * f
              let e := site.chart D₀.source
              ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e x (some a)).1) fee ∧
              ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e x (some a)).2) fee))
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave A_R.spectrum cover)
    (overlap : ∀ x, (A_R.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (charged : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) *
      ((pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β +
       (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).η))
    (width : site.exponent = blockExponent r +
      2 * (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β)
    (keyOwner : Reg → «ι») (keyCenter : Reg → E n) (keyScale : Reg → Pos) (P_mom : ℕ)
    {C_U C_P : ℝ} (hCU : 0 ≤ C_U) (hCP : 0 ≤ C_P) :
    let live := site.withMaterialPhases phase wave
    let depthₛ := nativeGridFeedbackDepth n r
    let grade₁ := quarticFeedbackBase m₀ depthₛ 1
    let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
    let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
    let tauₛ := parsₛ.β + parsₛ.η
    let fine := blockExponent r + 2 * parsₛ.β
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n)
    let offer₁ := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ 1) grade₁ depthₛ (pricesₛ.det 1)
    let ret := subsetGermReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ 1) grade₁ depthₛ (pricesₛ.det 1)
    let C_R := stageAttenuationFactor C_U C_P 0 ret.2.coefficient offer₁.2.coefficient
    ret.1 * ((pricesₛ.det 1 : ℝ) * site.amplitude ^ (physicalFeedbackGain r)) ≤ 1 →
    (∀ key : Reg, ∀ o z, z ∈ site.obs o →
      LetterAttenuatedVelocityWindow live U o order₁ P_mom meshFine (bookₛ.2 0) tauₛ 0
        keyOwner keyCenter keyScale key C_U z) →
    (∀ key : Reg, ∀ o z, z ∈ site.obs o →
      LetterAttenuatedVelocityWindow live P o order₁ P_mom meshFine (bookₛ.2 1) tauₛ 1
        keyOwner keyCenter keyScale key C_P z) →
    ∀ key : Reg, ∀ b z, z ∈ site.obs b →
      LetterAttenuatedVelocityWindow live A_R.output b order₂ P_mom meshFine (bookₛ.2 2) tauₛ 2
        keyOwner keyCenter keyScale key C_R z := by
  classical
  intro live depthₛ grade₁ order₁ order₂ ratesₛ windowsₛ pricesₛ parsₛ tauₛ fine meshFine
    bookₛ offer₁ ret C_R hgainSubCap hUatt hPatt key b z hz
  let p := (site.chart b).symm z
  let w_att : ℝ := (keyAttenWeight site keyOwner keyCenter keyScale key p) ^ P_mom
  have hw1 : 1 ≤ w_att := one_le_pow₀ (one_le_keyAttenWeight site keyOwner keyCenter keyScale key p)
  have hwPos : 0 < w_att := zero_lt_one.trans_le hw1
  have hC1 : 1 ≤ C_R := one_le_stageAttenuationFactor C_U C_P 0 ret.2.coefficient offer₁.2.coefficient
  have hCPos : 0 < C_R := zero_lt_one.trans_le hC1
  have hbelow : order₂ ≤ grade₁ + 2 := quarticFeedback_earlier_order m₀ depthₛ 1 2 (by decide)
  have hδPos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have htauNN : 0 ≤ tauₛ := add_nonneg parsₛ.beta_pos.le parsₛ.eta_pos.le
  have hfineNN : 0 ≤ fine := add_nonneg (blockExponent_pos r).le (mul_nonneg (by norm_num) parsₛ.beta_pos.le)
  have hfineLe1 : (meshFine : ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small hfineNN)).trans_eq Real.sqrt_one
  let sourceₛ := (bookₛ.1 1).positiveRate
  let manyₛ := mixedActiveSeedRate 3 pricesₛ.primaryCount
    (ForcingSeedRate.fixed (nativeGridCountRate «ι» n)) (sourceₛ.times offer₁.2)
  let zeroRate : ForcingSeedRate := ⟨0, 0⟩
  have hcellZero : zeroRate.Pays site.amplitude site.δ tauₛ 0
      ((∑ c ∈ (∅ : Finset Cut), 8 * (A_R.spectrum.palette c).card : ℕ) : ℝ) := by
    simp only [Finset.sum_empty, Nat.cast_zero]
    exact ⟨le_rfl, zeroRate.value_nonneg site.positive.le hδPos.le tauₛ 0⟩
  -- Per-mode data for multi-letter `A_R`
  have per (a : Fin A_R.spectrum.count) :
      ∃ (o : «ι») (domain sample body : Set X) (f : ℝ),
        let e := site.chart o
        let T := WeightCarrierTable.integer A_R.output.weight A_R.output.label (live.phase o) (live.wavelength o)
        ((IsOpen domain ∧ body ⊆ sample ∧ sample ⊆ domain ∧
          domain ⊆ e.target ∧ e.symm '' body ⊆ site.window o) ∧
          tsupport (A_R.modes a).realField ∪ tsupport (A_R.modes a).imagField ⊆ e.symm '' body) ∧
        (p ∈ e.symm '' body →
          ForcingJet order₂ meshFine domain {e p} (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f ∧
          ForcingJet order₂ meshFine domain {e p} (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f) ∧
        (p ∈ e.symm '' body →
          p ∈ tsupport (A_R.spectrum.partition (mixedGridCell A_R.spectrum.labels a)) ∧
          (sourceₛ.times offer₁.2).Pays site.amplitude site.δ tauₛ 2 f ∧
          (key ∈ (A_R.output.label a).support →
            (sourceₛ.times offer₁.2).Pays site.amplitude site.δ tauₛ 2 ((w_att / C_R) * f))) := by
    have ha : 2 ≤ (mixedGridLabel A_R.spectrum.labels a).support.card := hallGe2 a
    rcases actual with pure | ⟨geometry, rows⟩
    · exact False.elim (Nat.not_succ_le_self 1 (ha.trans (pure a)))
    let base := mixedGridWord live A_R.spectrum.labels A_R.spectrum.origin geometry a
    let c := mixedGridCell A_R.spectrum.labels a
    let e := site.chart base.source
    let mask := fun y : X => A_R.spectrum.partition c (e.symm y)
    let D₀ := base.prepaidMaterialCell j live U P U 1 mask order₁
      (pricesₛ.mask 1) (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) tauₛ
    let T := WeightCarrierTable.integer A_R.output.weight A_R.output.label (live.phase D₀.source) (live.wavelength D₀.source)
    obtain ⟨⟨hblank, houter, hinside, hexp, hfloor, hsamples⟩, hcarried, hgerm, f_std, hf0, hfLe, hreadStd⟩ := rows a ha
    have killed (y : X) (dead : mask y = 0) : D₀.forcing.1 y = 0 ∧ D₀.forcing.2 y = 0 := by
      simp only [D₀, MixedIntegerWord.prepaidMaterialCell, MixedIntegerWord.withFoldedSource,
        quarticFoldedSourceRows, dead, zero_smul, and_self]
    have placed : D₀.body ⊆ D₀.outerBody := by
      apply mixedWordBody_subset D₀.forcing hblank.compact.isClosed
      intro y hy outside
      exact killed y (notMem_tsupport_iff_eventuallyEq.mp (fun h => outside (houter ⟨hy, h⟩))).eq_of_nhds
    have hbodySample : D₀.body ⊆ D₀.samples := placed.trans hblank.sampledBody
    have htarget : D₀.body ⊆ e.target := hbodySample.trans (hblank.sample.trans hblank.inChart)
    have hgeom : (IsOpen D₀.domain ∧ D₀.body ⊆ D₀.samples ∧ D₀.samples ⊆ D₀.domain ∧
        D₀.domain ⊆ e.target ∧ e.symm '' D₀.body ⊆ site.window D₀.source) ∧
        tsupport (A_R.modes a).realField ∪ tsupport (A_R.modes a).imagField ⊆ e.symm '' D₀.body :=
      ⟨⟨hblank.openDomain, hbodySample, hblank.sample, hblank.inChart,
        (Set.image_mono placed).trans hinside⟩, hcarried⟩
    have hmaskSupp : e.symm '' D₀.body ⊆ tsupport (A_R.spectrum.partition c) :=
      mixedWordBody_subset_material_support e D₀ (A_R.spectrum.partition c) htarget
        (fun y _ zero => killed y zero)
    have hstdPays : (sourceₛ.times offer₁.2).Pays site.amplitude site.δ tauₛ 2 f_std := by
      have hsrcPaid : sourceₛ.Pays site.amplitude site.δ tauₛ 1 (sourceₛ.value site.amplitude site.δ tauₛ 1) :=
        ⟨sourceₛ.value_nonneg site.positive.le hδPos.le _ _, le_rfl⟩
      have hprop : f_std ≤ sourceₛ.value site.amplitude site.δ tauₛ 1 *
          offer₁.2.value site.amplitude site.δ 0 1 := by
        change f_std ≤ ((bookₛ.1 1).positiveRate).value site.amplitude site.δ tauₛ 1 *
          offer₁.2.value site.amplitude site.δ 0 1
        dsimp only [bookₛ]
        rw [prepaidGridBook_stage (κ := Reg) («ι» := «ι») (q := q) (M := M)
          j β basis m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n) 1]
        exact hfLe
      apply hsrcPaid.mul_slot site.positive hδPos hf0
      refine hprop.trans (mul_le_mul_of_nonneg_left ?_ hsrcPaid.nonneg)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hδPos.le _)
      apply mul_le_mul_of_nonneg_left _ offer₁.2.coefficient.2
      exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small
        (mul_le_mul_of_nonpos_left htauNN (neg_nonpos.mpr offer₁.2.loss.2))
    have hratio1 : max 1 ((meshFine : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent)) = 1 := by
      have : D₀.exponent = fine := hexp
      rw [this]
      change max 1 ((meshFine : ℝ) / (meshFine : ℝ)) = 1
      rw [div_self meshFine.property.ne', max_self]
    have hstdJets : ForcingJet order₂ meshFine D₀.domain D₀.samples
          (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f_std ∧
        ForcingJet order₂ meshFine D₀.domain D₀.samples
          (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f_std := by
      have hj := hreadStd order₂ hbelow meshFine
      dsimp only at hj
      rw [hratio1, one_pow, one_mul] at hj
      exact hj
    by_cases hhit : p ∈ e.symm '' D₀.body ∧ key ∈ (A_R.output.label a).support
    · obtain ⟨⟨z_a, hz_body, hz_eq⟩, hkeyIn⟩ := hhit
      have hz_samp : z_a ∈ D₀.samples := hbodySample hz_body
      have hz_dom : z_a ∈ D₀.domain := hblank.sample hz_samp
      have hz_targ : z_a ∈ e.target := hblank.inChart hz_dom
      have hepEq : e p = z_a := by rw [← hz_eq]; exact e.right_inv hz_targ
      have hband := prepaid_nativeGrid_band parsₛ site.positive site.small
        (pricesₛ.determinant 1).property hfloor (Or.inr hexp)
      have hdelta : site.δ = site.amplitude ^ fine := congrArg (fun x : ℝ => site.amplitude ^ x) width
      have hdw : site.δ ≤ site.amplitude ^ D₀.exponent := hdelta.trans_le hband.1
      have hdetFloor : site.δ ^ (1 / 2 : ℝ) ≤ (pricesₛ.det 1 : ℝ) * D₀.determinant := by
        rw [hdelta]; exact hband.2.2.2.1
      have hgainSub : ret.1 * (site.amplitude ^ D₀.exponent /
          (Real.sqrt (site.amplitude ^ D₀.exponent) * D₀.determinant)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hband.2.2.2.2
          (zero_le_one.trans (subsetGermReturn_bounds (κ := Reg) («ι» := «ι») (q := q) (M := M)
            j β basis (ratesₛ 1) grade₁ depthₛ (pricesₛ.det 1)).1)).trans hgainSubCap
      have hpts : ∀ z' ∈ base.samples ∩ tsupport mask,
          Nonempty (MixedCellPointTables base live U P U 1 order₁ mask
            (pricesₛ.mask 1) (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) tauₛ z') := by
        intro z' hz'
        have hsrc' : z' ∈ physicalGridSourceBody site.atlas site.center site.scale origin mesh
            (A_R.spectrum.origin c) (idx c) := by
          rw [← hbody c, ← hsamples]; exact hz'.1
        have hseen' := (physicalGridSourceBody_spec site.atlas site.center site.scale origin mesh
          (A_R.spectrum.origin c) (idx c) site.smallScale).2.1 hsrc'
        have hnative : mask = physicalGridMask site.atlas site.center site.scale origin mesh
            (A_R.spectrum.origin c) (idx c) ∘ (e.symm : X → M) := by
          funext y; exact congrFun (hmask c) (e.symm y)
        have hfit' : Real.sqrt (site.amplitude ^ base.exponent) ≤ (mesh : ℝ) := by
          rw [hexp]; exact hfitsFine
        have hfineEq : (⟨Real.sqrt (site.amplitude ^ base.exponent),
            Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos) = meshFine :=
          Subtype.ext (show Real.sqrt (site.amplitude ^ base.exponent) = Real.sqrt (site.amplitude ^ fine) by
            rw [hexp])
        rw [hnative]
        exact base.observedGridPointTable live origin mesh (idx c) order₁ hmeshLe1 hfit'
          hblank.openDomain hblank.inChart z' (hblank.sample hz'.1) hsrc' U P U 1
          (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) tauₛ
          (by
            change live.observedVelocityWindow U base.source order₁
              ⟨Real.sqrt (site.amplitude ^ base.exponent), _⟩ (bookₛ.2 0) tauₛ 0 z'
            rw [hfineEq]; exact (hUatt key _ z' hseen').to_observedVelocityWindow)
          (fun _ => by
            change live.observedVelocityWindow P base.source order₁
              ⟨Real.sqrt (site.amplitude ^ base.exponent), _⟩ (bookₛ.2 1) tauₛ 1 z'
            rw [hfineEq]; exact (hPatt key _ z' hseen').to_observedVelocityWindow)
          (fun h2 => absurd h2 (by decide))
      have hoffMask (y : X) (hy : y ∈ base.domain) (miss : y ∉ base.outerBody) : mask y = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp (fun h => miss (houter ⟨hy, h⟩))).eq_of_nhds
      have hraw : (ratesₛ 1).words j β basis D₀ e site.G site.slope site.amplitude order₁ :=
        base.prepaid_geometry_of_mask_samples j β basis live (ratesₛ 1) U P U 1 order₁
          mask (pricesₛ.mask 1) (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) tauₛ htauNN
          hblank hoffMask hband.2.1 (fun z' hz' => (hpts z' hz').some)
      have hsrcZ : z_a ∈ physicalGridSourceBody site.atlas site.center site.scale origin mesh
          (A_R.spectrum.origin c) (idx c) := by
        rw [← hbody c, ← hsamples]; exact hz_samp
      have hseenZ := (physicalGridSourceBody_spec site.atlas site.center site.scale origin mesh
        (A_R.spectrum.origin c) (idx c) site.smallScale).2.1 hsrcZ
      have hfineEq : (⟨Real.sqrt (site.amplitude ^ D₀.exponent),
          Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩ : Pos) = meshFine :=
        Subtype.ext (show Real.sqrt (site.amplitude ^ base.exponent) = Real.sqrt (site.amplitude ^ fine) by
          rw [hexp])
      have hMaskSpec := carrierObservationCutoffPrice_spec live order₁ origin mesh hmeshLe1
        D₀.source (idx c) meshFine hfitsFine D₀.domain hblank.openDomain hblank.inChart z_a hz_dom hsrcZ tauₛ
      have hMaskNative : mask = physicalGridMask site.atlas site.center site.scale origin mesh
          D₀.source (idx c) ∘ (e.symm : X → M) := by
        funext y; exact congrFun (hmask c) (e.symm y)
      have hMaskJet : ForcingJet order₁ meshFine D₀.domain {z_a} mask (carrierObservationCutoffPrice site.atlas order₁) := by
        rw [hMaskNative]; exact hMaskSpec.1
      have hcutEq : pricesₛ.mask 1 = ForcingSeedRate.fixed (carrierObservationCutoffPrice site.atlas order₁) := rfl
      obtain ⟨f_att, hf_att0, hattBound, hreAtt, himAtt⟩ :=
        attenuated_multiLetter_velocity_of_germ (q := q) j β basis site phase wave
          (ratesₛ 1) m₀ depthₛ (pricesₛ.det 1) A_R.output a base mask
          (pricesₛ.mask 1) (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) tauₛ htauNN rfl
          keyOwner keyCenter keyScale key P_mom hkeyIn hCU hCP le_rfl
          hdw hband.2.1 hdetFloor hgainSub hraw hoffMask
          (fun y hy coord => hgerm y hy coord)
          z_a hz_samp (carrierObservationCutoffPrice site.atlas order₁)
          (by rw [hfineEq]; exact hMaskJet)
          (by rw [hcutEq]; exact hMaskSpec.2)
          (by rw [hfineEq]; exact hUatt key D₀.source z_a hseenZ)
          (fun _ => by rw [hfineEq]; exact hPatt key D₀.source z_a hseenZ)
          (fun h2 => absurd h2 (by decide))
      have hreAttN : ForcingJet order₂ meshFine D₀.domain {z_a}
          (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f_att := by
        have h1 := (hfineEq ▸ hreAtt).change_width (v := meshFine) hbelow Subset.rfl Subset.rfl
        rw [div_self meshFine.property.ne', max_self, one_pow, one_mul] at h1
        exact h1
      have himAttN : ForcingJet order₂ meshFine D₀.domain {z_a}
          (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f_att := by
        have h1 := (hfineEq ▸ himAtt).change_width (v := meshFine) hbelow Subset.rfl Subset.rfl
        rw [div_self meshFine.property.ne', max_self, one_pow, one_mul] at h1
        exact h1
      have hstdSing1 : ForcingJet order₂ meshFine D₀.domain {z_a}
          (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f_std := by
        have h1 := hstdJets.1.change_width (v := meshFine) le_rfl Subset.rfl (Set.singleton_subset_iff.mpr hz_samp)
        rw [div_self meshFine.property.ne', max_self, one_pow, one_mul] at h1
        exact h1
      have hstdSing2 : ForcingJet order₂ meshFine D₀.domain {z_a}
          (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f_std := by
        have h1 := hstdJets.2.change_width (v := meshFine) le_rfl Subset.rfl (Set.singleton_subset_iff.mpr hz_samp)
        rw [div_self meshFine.property.ne', max_self, one_pow, one_mul] at h1
        exact h1
      let f_min := min f_std f_att
      have hminPays : (sourceₛ.times offer₁.2).Pays site.amplitude site.δ tauₛ 2 f_min :=
        hstdPays.down (le_min hf0 hf_att0) (min_le_left _ _)
      have hsrcEq : (foldedPhysicalSeedRate j order₁ 1 (pricesₛ.mask 1)
          (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) 1).positiveRate = sourceₛ := by
        dsimp only [sourceₛ]
        rw [prepaidGridBook_stage (κ := Reg) («ι» := «ι») (q := q) (M := M)
          j β basis m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n) 1]
      have hsymmEq : (site.chart D₀.source).symm z_a = p := hz_eq
      change (keyAttenWeight site keyOwner keyCenter keyScale key ((site.chart D₀.source).symm z_a)) ^ P_mom * f_att ≤ _ at hattBound
      rw [hsymmEq, hsrcEq] at hattBound
      have hminAttPays := min_fee_attenuated_pays site.positive site.small hδPos htauNN hwPos.le
        hCU hCP le_rfl hf0 hf_att0 sourceₛ offer₁.2 ret.2.coefficient 1 hstdPays hattBound
      refine ⟨D₀.source, D₀.domain, D₀.samples, D₀.body, f_min, hgeom, ?_, ?_⟩
      · intro _
        have hsubZ : {(site.chart D₀.source) p} ⊆ ({z_a} : Set X) := fun x hx =>
          Set.mem_singleton_iff.mpr ((Set.mem_singleton_iff.mp hx).trans hepEq)
        have h1 := (forcingJet_min_bound hstdSing1 hreAttN).change_width (v := meshFine) le_rfl Subset.rfl hsubZ
        have h2 := (forcingJet_min_bound hstdSing2 himAttN).change_width (v := meshFine) le_rfl Subset.rfl hsubZ
        rw [div_self meshFine.property.ne', max_self, one_pow, one_mul] at h1 h2
        exact ⟨h1, h2⟩
      · intro touched
        exact ⟨hmaskSupp touched, hminPays, fun _ => hminAttPays⟩
    · refine ⟨D₀.source, D₀.domain, D₀.samples, D₀.body, f_std, hgeom, ?_, ?_⟩
      · intro touched
        obtain ⟨z_a, hz_body, hz_eq⟩ := touched
        have hepIn : e p ∈ D₀.samples := by
          rw [← hz_eq]
          change e (e.symm z_a) ∈ D₀.samples
          rw [e.right_inv (htarget hz_body)]
          exact hbodySample hz_body
        have h1 := hstdJets.1.change_width (v := meshFine) le_rfl Subset.rfl (Set.singleton_subset_iff.mpr hepIn)
        have h2 := hstdJets.2.change_width (v := meshFine) le_rfl Subset.rfl (Set.singleton_subset_iff.mpr hepIn)
        rw [div_self meshFine.property.ne', max_self, one_pow, one_mul] at h1 h2
        exact ⟨h1, h2⟩
      · intro touched
        exact ⟨hmaskSupp touched, hstdPays, fun hkeyIn => False.elim (hhit ⟨touched, hkeyIn⟩)⟩
  choose owner domain samples body feeA rows using per
  let active := activeIntegerPacketModes site.chart owner body b z
  have occupied (a) (ha : a ∈ active) : p ∈ (site.chart (owner a)).symm '' body a :=
    (Finset.mem_filter.mp ha).2
  have hcombEq : (zeroRate.times zeroRate).plus manyₛ = manyₛ := by
    have hzero : ∀ r : ForcingSeedRate, (zeroRate.times zeroRate).plus r = r := by
      intro r
      cases r with
      | mk c l =>
        change (⟨(0 : ℝ≥0) * 0 + c, max ((0 : ℝ≥0) + 0) l⟩ : ForcingSeedRate) = ⟨c, l⟩
        simp only [mul_zero, zero_add, max_eq_right (zero_le : (0 : ℝ≥0) ≤ l)]
    exact hzero manyₛ
  have spent : manyₛ.Pays site.amplitude site.δ tauₛ 2 (∑ a ∈ active, feeA a) := by
    rw [← hcombEq]
    exact history_fine_return_active (i := (1 : Fin 3)) site phase wave A_R.spectrum cover rooms overlap
      tauₛ htauNN pricesₛ.primaryCount zeroRate zeroRate (sourceₛ.times offer₁.2) charged loss
      p active feeA ∅ hcellZero
      (fun a _ h => False.elim (Nat.not_succ_le_self 1 ((hallGe2 a).trans h)))
      (fun a ha _ => ⟨((rows a).2.2 (occupied a ha)).1, ((rows a).2.2 (occupied a ha)).2.1⟩)
  let activeKey := active.filter (fun a => key ∈ (A_R.output.label a).support)
  have spentKey : manyₛ.Pays site.amplitude site.δ tauₛ 2 (∑ a ∈ activeKey, (w_att / C_R) * feeA a) := by
    rw [← hcombEq]
    exact history_fine_return_active (i := (1 : Fin 3)) site phase wave A_R.spectrum cover rooms overlap
      tauₛ htauNN pricesₛ.primaryCount zeroRate zeroRate (sourceₛ.times offer₁.2) charged loss
      p activeKey (fun a => (w_att / C_R) * feeA a) ∅ hcellZero
      (fun a _ h => False.elim (Nat.not_succ_le_self 1 ((hallGe2 a).trans h)))
      (fun a ha _ =>
        let hmem := Finset.mem_filter.mp ha
        ⟨((rows a).2.2 (occupied a hmem.1)).1, ((rows a).2.2 (occupied a hmem.1)).2.2 hmem.2⟩)
  have hAttSum : w_att * (∑ a ∈ activeKey, feeA a) ≤ C_R * manyₛ.value site.amplitude site.δ tauₛ 2 := by
    have hb := spentKey.bound
    rw [← Finset.mul_sum, div_mul_eq_mul_div, div_le_iff₀ hCPos] at hb
    linarith only [hb]
  have htrans := (cost.physicalAtlasPrices_spec live r m₀).2.2 1 2
  obtain ⟨O, feesM, hO, hit, hsub, hmodes, hmodesPays, hmodesAtt⟩ :=
    returned_velocity_attenuated_mode_window A_R.output site phase wave order₂ meshFine hfineLe1
      owner domain samples body (fun a => (rows a).1.1) (fun a => (rows a).1.2)
      (pricesₛ.chart 1) htrans manyₛ tauₛ 2 b z hz key feeA
      (fun a ha => (rows a).2.1 (occupied a ha)) spent hAttSum
  -- Zero-mean `A_R.mean.count = 0` gives `0` mean jet paid by `cost.mean 1`!
  have hmeanZero : A_R.output.weight.mean = 0 := by
    change (∑ i ∈ (Finset.univ : Finset (Fin A_R.mean.count)), (A_R.mean.summands i).field) = 0
    have hE : IsEmpty (Fin A_R.mean.count) := by rw [hcount]; infer_instance
    exact Finset.sum_eq_zero fun i _ => IsEmpty.elim hE i
  have hmeanJet :
      ForcingJet order₂ meshFine (site.chart b).target {z} (fun x => (fullIntegerVelocityOperators
        (WeightCarrierTable.integer A_R.output.weight A_R.output.label (live.phase b) (live.wavelength b))
        (site.chart b) x none).1) 0 ∧
      ForcingJet order₂ meshFine (site.chart b).target {z} (fun x => (fullIntegerVelocityOperators
        (WeightCarrierTable.integer A_R.output.weight A_R.output.label (live.phase b) (live.wavelength b))
        (site.chart b) x none).2) 0 := by
    let htabM := WeightCarrierTable.integer A_R.output.weight A_R.output.label (live.phase b) (live.wavelength b)
    exact fullIntegerVelocityOperators_mean htabM (site.chart b)
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) _ _) order₂ meshFine (site.chart b).target {z}
      (site.chart b).open_target
      (Set.singleton_subset_iff.mpr (nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz))
      Subset.rfl 0 le_rfl (fun l _ y _ => by
        change (meshFine : ℝ) ^ l * ‖iteratedFDeriv ℝ (l + 1) (A_R.output.weight.mean ∘ (site.chart b).symm) y‖ ≤ 0
        rw [hmeanZero]
        change (meshFine : ℝ) ^ l * ‖iteratedFDeriv ℝ (l + 1) (fun _ : X => (0 : E (criticalDim n))) y‖ ≤ 0
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l) (0 : E (criticalDim n)), Pi.zero_apply, norm_zero, mul_zero])
  have hmeanPays : (cost.mean 1).Pays site.amplitude site.δ tauₛ 2 0 :=
    ⟨le_rfl, (cost.mean 1).value_nonneg site.positive.le hδPos.le tauₛ 2⟩
  have hbookEq : (cost.mean 1).plus ((ForcingSeedRate.fixed (pricesₛ.chart 1)).times manyₛ) = bookₛ.2 2 := by
    have hcomm (c : ℝ≥0) (k : ℕ) (p cnt r : ForcingSeedRate) :
        (ForcingSeedRate.fixed c).times (mixedActiveSeedRate k p cnt r) =
          mixedActiveSeedRate k p cnt ((ForcingSeedRate.fixed c).times r) := by
      cases p; cases cnt; cases r
      dsimp only [ForcingSeedRate.fixed, ForcingSeedRate.times, mixedActiveSeedRate]
      congr 1 <;> ring
    change (cost.mean 1).plus ((ForcingSeedRate.fixed (pricesₛ.chart 1)).times
        (mixedActiveSeedRate 3 pricesₛ.primaryCount (ForcingSeedRate.fixed (nativeGridCountRate «ι» n))
          (sourceₛ.times offer₁.2))) =
      (cost.mean 1).plus (mixedActiveSeedRate 3 pricesₛ.primaryCount
        (ForcingSeedRate.fixed (nativeGridCountRate «ι» n))
        ((ForcingSeedRate.fixed (pricesₛ.chart 1)).times (sourceₛ.times offer₁.2)))
    rw [hcomm]
  rw [← hbookEq]
  exact letterAttenuatedVelocityWindow_of_mean_and_modes htauNN hCPos.le 0
    hmeanJet hmeanPays hO hit hsub hmodes hmodesPays hmodesAtt

end StageAttenuation

#print axioms forcingJet_min_bound
#print axioms letterAttenuatedVelocityWindow_congr_phases
#print axioms subsetGermReturn_bounds
#print axioms subsetGermReturn_spec_nonneg
#print axioms attenuated_multiLetter_velocity_of_germ
#print axioms stage_band0_attenuated_return_window
#print axioms stage_cross_attenuated_return_window

end CriticalEmbedding.Feedback.Neon2StageAttenuationBridge
