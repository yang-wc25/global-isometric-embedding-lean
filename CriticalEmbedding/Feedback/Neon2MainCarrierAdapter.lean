import CriticalEmbedding.Feedback.TaylorPaidGridCarrier
import CriticalEmbedding.Feedback.Neon2TwoScaleCarrierBridge

/-!
# Coarse & Fine Two-Band Carrier Adapter (`Neon2MainCarrierAdapter`)

Ultra-lightweight zero-`Coefficients/` connector bridging W2's Joint-LLL fine-reference determinant
lower bound (`h ^ par.detLoss < |det|`) and `TaylorPaidGridCarrier.history_grid_carrier_paid` to
ALL FOUR `MaterialGridCarrierSource` oracles required by
`Neon2AttenuatedDrivenClosure.physicalQuarticPacketSolve_of_twoBand_attenuated_driven`:

1. **Coarse-vs-Fine Determinant Scaling (`materialGridCenterMatrix_smul`, `band0_coarse_det_ge_fine_det`)**:
   For any pure Band-0 word (`∀ a ∈ word.support, wave a = h ^ e`), the fine-reference reading
   at `h ^ (e + 2 * par.β)` equals `h ^ (2 * par.β)` times the coarse-reference reading at `h ^ e`.
   Since `0 < h ^ (2 * par.β) ≤ 1`, the coarse determinant is strictly AT LEAST as large as the
   fine Joint-LLL determinant!
2. **Phase/Wave Congruence (`materialGridCarrierSource_of_phase_wave_congr`)**:
   Transfers `MaterialGridCarrierSource` between `live_both` and `live_L` whenever `phase` and
   `wavelength` agree on `word.support` (discharging Stages 0 and 1 on `live_L` from the shared
   two-band carrier construction).
3. **Simultaneous Coarse (`e`) + Fine (`e + 2 * par.β`) Paid Carrier Producer
   (`history_coarse_and_fine_grid_carrier_paid`)**:
   Produces ONE pre-state `(request, quote, stable, fee, one)` BEFORE `par`, yielding ONE `limit`
   AFTER `(rates, kernel, par)` that simultaneously supplies BOTH:
   - Coarse (`exp = blockExponent stage`) `MaterialGridCarrierSource` for pure Band-0 words, AND
   - Fine (`exp = blockExponent stage + 2 * par.β`) `MaterialGridCarrierSource` for arbitrary
     two-band words (`wave a = h ^ e` or `wave a = h ^ (e + 2 * par.β)`),
   at arbitrary requested order `J` (e.g. `Jmax = max (max order₀ N_in0) (max N_inR order₂)`).
4. **Arbitrary-Order, Arbitrary-Palette 4-Stage Dispatcher (`twoBand_four_stage_carriers_of_word_oracles`)**:
   Dispatches Stage 0 (`e`, `live_L`, order `J₀`), Stage 1 (`e`, `live_L`, order `J₁`), Cross
   (`e + 2 * par.β`, `live_both`, order `J_R`), and Stage 2 (`e + 2 * par.β`, `live_both`, order `J₂`)
   for arbitrary palettes (`G₀.palette`, `G₁.palette`, `palU ∪ palP`, `G₂.palette`) via
   `twoScale_common_primary_point_stage0/1/cross/stage2_general` and `materialGridCarrierSource_lower_order`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Metric Module Manifold IsManifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2MainCarrierAdapter

open CriticalEmbedding.Phase1
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Feedback
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Feedback.Neon2TwoScaleCarrier
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.NewBatch09

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Determinant Scaling & Phase/Wave Congruence -/

section ScalingAndCongruence

variable {n : ℕ} {S Q F J : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Fintype J] [DecidableEq J]

local notation "X" => CriticalEmbedding.E n
local notation "Cov" => StrongDual ℝ X

theorem materialGridCenterMatrix_smul (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ Cov) (u : Module.Basis J ℝ F) (B : S →L[ℝ] Q)
    (e : B.ker ≃ₗᵢ[ℝ] F) (c : ℝ) (ξ : Cov) :
    materialGridCenterMatrix j β u B e (c • ξ) = c • materialGridCenterMatrix j β u B e ξ := by
  ext k l
  rw [materialGridCenterMatrix_eq_intrinsic, materialGridCenterMatrix_eq_intrinsic]
  simp only [Matrix.smul_apply, smul_eq_mul, normedMixedStressPencil_apply, mixedStressCovector_apply,
    ContinuousLinearMap.smul_apply]

/-- For any pure Band-0 word (`∀ a ∈ word.support, wave a = h ^ e`), scaling the reference
wavelength from `h ^ (e + 2 * β)` up to `h ^ e` only INCREASES `|det|` (by `h ^ (-2 * n * β) ≥ 1`). -/
theorem band0_coarse_det_ge_fine_det {κ : Type*} [DecidableEq κ]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ Cov) (u : Module.Basis J ℝ F) (B : S →L[ℝ] Q)
    (e : B.ker ≃ₗᵢ[ℝ] F)
    {h e₀ b : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hb : 0 ≤ b)
    (word : κ →₀ ℤ) (wave : κ → ℝ) (frozen : κ → Cov) :
    |(materialGridCenterMatrix j β u B e
        (materialSignedReading word (h ^ (e₀ + 2 * b)) wave frozen)).det| ≤
      |(materialGridCenterMatrix j β u B e
        (materialSignedReading word (h ^ e₀) wave frozen)).det| := by
  have hpowPos : 0 < h ^ e₀ := Real.rpow_pos_of_pos hh e₀
  have hratio : h ^ (e₀ + 2 * b) / h ^ e₀ = h ^ (2 * b) := by
    rw [Real.rpow_add hh, mul_div_cancel_left₀ _ hpowPos.ne']
  have hread : materialSignedReading word (h ^ (e₀ + 2 * b)) wave frozen =
      h ^ (2 * b) • materialSignedReading word (h ^ e₀) wave frozen := by
    rw [materialSignedReading_change_units word hpowPos.ne' (h ^ (e₀ + 2 * b)) wave frozen, hratio]
  rw [hread, materialGridCenterMatrix_smul, Matrix.det_smul, abs_mul, abs_pow,
    abs_of_nonneg (Real.rpow_nonneg hh.le _)]
  have hle1 : (h ^ (2 * b)) ^ Fintype.card J ≤ 1 :=
    pow_le_one₀ (Real.rpow_nonneg hh.le _) (Real.rpow_le_one hh.le hh1 (by linarith only [hb]))
  exact mul_le_of_le_one_left (abs_nonneg _) hle1

/-- Congruence of `MaterialGridCarrierSource` under modifying `(phase, wavelength)` off `label.support`. -/
def materialGridCarrierSource_of_phase_wave_congr
    {κ «ι» M : Type*} {q N : ℕ}
    [DecidableEq κ] [Fintype «ι»]
    [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M]
    (site : MixedPhysicalSite κ «ι» n M)
    {φ₁ φ₂ : κ → M → ℝ} {w₁ w₂ : κ → ℝ}
    {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {β : Module.Basis J ℝ Cov} {u : Module.Basis J ℝ F}
    {R : MixedInverseRates} {C : MaterialGridKernelCosts}
    {i : «ι»} {label : κ →₀ ℤ} {center : X} {r exponent Δ : ℝ}
    (hφ : ∀ a ∈ label.support, φ₁ a = φ₂ a)
    (hw : ∀ a ∈ label.support, w₁ a = w₂ a)
    (src : MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ₁ w₁) j β u R C N
      i label center r exponent Δ) :
    MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ₂ w₂) j β u R C N
      i label center r exponent Δ := by
  have hphase (a : κ) (ha : a ∈ label.support) :
      (site.withMaterialPhases φ₂ w₂).phase i a = (site.withMaterialPhases φ₁ w₁).phase i a := by
    change φ₂ a ∘ ((site.chart i).symm : X → M) = φ₁ a ∘ ((site.chart i).symm : X → M)
    rw [hφ a ha]
  have hwave (a : κ) (ha : a ∈ label.support) :
      (site.withMaterialPhases φ₂ w₂).wavelength i a = (site.withMaterialPhases φ₁ w₁).wavelength i a := by
    change w₂ a = w₁ a
    exact (hw a ha).symm
  have hcar : materialGridCenterCarrier (site.withMaterialPhases φ₂ w₂) i label exponent center =
      materialGridCenterCarrier (site.withMaterialPhases φ₁ w₁) i label exponent center := by
    unfold materialGridCenterCarrier
    have hfun : (fun y : X => Complex.exp (Complex.I *
          ((∑ v ∈ label.support, (label v : ℝ) * (site.withMaterialPhases φ₂ w₂).phase i v y /
            (site.withMaterialPhases φ₂ w₂).wavelength i v : ℝ) : ℂ))) =
        (fun y : X => Complex.exp (Complex.I *
          ((∑ v ∈ label.support, (label v : ℝ) * (site.withMaterialPhases φ₁ w₁).phase i v y /
            (site.withMaterialPhases φ₁ w₁).wavelength i v : ℝ) : ℂ))) := by
      funext y
      congr 2
      exact_mod_cast Finset.sum_congr rfl fun v hv => by rw [hphase v hv, hwave v hv]
    rw [hfun]
  exact
    { domain := src.domain
      openDomain := src.openDomain
      readingDomain := src.readingDomain
      frame := src.frame
      strength := src.strength
      referenceBasis := src.referenceBasis
      nominal := src.nominal
      angleBound := src.angleBound
      centerCost := by rw [hcar]; exact src.centerCost
      spectrum := src.spectrum
      fastest := fun l hl => by rw [hwave l hl]; exact src.fastest l hl
      phaseSmooth := fun l hl => by rw [hphase l hl]; exact src.phaseSmooth l hl
      phaseFirst := fun z hz l hl => by rw [hphase l hl]; exact src.phaseFirst z hz l hl
      hessian := fun z hz l hl => by rw [hphase l hl]; exact src.hessian z hz l hl
      phaseJets := fun k hk1 hkN z hz l hl => by rw [hphase l hl]; exact src.phaseJets k hk1 hkN z hz l hl
      rowSlope := src.rowSlope
      material := src.material }

end ScalingAndCongruence

/-! ## Section 2: Coarse-Band (`exp = blockExponent stage`) Collared Carrier & Spectrum -/

section CoarseCarrier

variable {n k stage : ℕ} {M L : Type*}
  [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [T2Space M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Cov" => StrongDual ℝ X

private theorem coarse_complex_norm (ξ : Cov) :
    ‖Complex.ofRealCLM.comp ξ‖ ≤ ‖ξ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  simpa only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    Complex.norm_real, Real.norm_eq_abs] using ξ.le_opNorm z

private theorem coarse_complex_dist (a b : Cov) :
    dist (Complex.ofRealCLM.comp a) (Complex.ofRealCLM.comp b) ≤ dist a b := by
  simp only [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, ← Complex.ofReal_sub, Complex.norm_real] using (a - b).le_opNorm x

/-- Coarse-width (`ell = √(h ^ blockExponent stage)`) counterpart of `history_measured_width`:
follows from the EXACT SAME `bound` because `√(h ^ e) = h ^ (e / 2) ≤ h ^ (e / 2 - par.β)`! -/
private theorem history_coarse_measured_width (par : PhysicalFeedbackParameters n stage)
    {h : ℝ} (hp : 0 < h) (unit : h ≤ 1)
    {u : Pos} (short : (u : ℝ) ≤ 1)
    {δ fraction drift : ℝ} (fp : 0 < fraction) (upper : δ ≤ 1)
    (bound : max drift (fraction / 2) * (h ^ (blockExponent stage / 2 - par.β) / (u : ℝ)) ≤
      fraction * δ / 4) :
    let ell := Real.sqrt (h ^ blockExponent stage)
    0 < ell ∧ ell ≤ (u : ℝ) ∧ ell / (u : ℝ) ≤ δ / 2 ∧ ell ≤ δ ∧
      drift * (h ^ (blockExponent stage / 2 - par.β) / (u : ℝ)) ≤ fraction * δ / 4 := by
  intro ell
  have up := u.property
  have ep : 0 < ell := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have range : ell ≤ h ^ (blockExponent stage / 2 - par.β) := by
    unfold ell
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]
    apply Real.rpow_le_rpow_of_exponent_ge hp unit
    linarith only [par.beta_pos]
  have paid : ell / (u : ℝ) ≤ δ / 2 := by
    apply le_of_mul_le_mul_left _ (half_pos fp)
    calc
      fraction / 2 * (ell / (u : ℝ)) ≤
          max drift (fraction / 2) * (h ^ (blockExponent stage / 2 - par.β) / (u : ℝ)) :=
        mul_le_mul (le_max_right _ _) (div_le_div_of_nonneg_right range up.le)
          (div_nonneg ep.le up.le) ((half_pos fp).le.trans (le_max_right _ _))
      _ ≤ fraction * δ / 4 := bound
      _ = fraction / 2 * (δ / 2) := by ring
  have width := (div_le_iff₀ up).mp paid
  have nonneg : 0 ≤ δ / 2 := (div_nonneg ep.le up.le).trans paid
  refine ⟨ep, width.trans (mul_le_of_le_one_left up.le (by linarith only [upper])),
    paid, (width.trans (mul_le_of_le_one_right nonneg short)).trans (by linarith only [nonneg]), ?_⟩
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (div_nonneg (Real.rpow_nonneg hp.le _) up.le)).trans bound

/-- Coarse-band (`exp = blockExponent stage`) counterpart of `history_fine_collared_material_source`
for pure Band-0 words (`∀ a ∈ word.support, wave a = h ^ blockExponent stage`). -/
theorem history_coarse_collared_material_source
    {Key F : Type*} {q : ℕ} [DecidableEq Key]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (atlas : BufferedScalarAtlas L n M) (window : L → Set M)
    (collar : MaterialPhaseCollar atlas window) (N : ℕ) (order : 1 ≤ N) :
    ∃ T : ℝ, 1 ≤ T ∧
    ∀ (base : MixedPhysicalSite Key L n M), base.atlas = atlas → base.window = window →
    ∀ (src : Key → L) (letter : Key → Cov) (offset wave : Key → ℝ),
    let site := base.withMaterialPhases (fun a =>
      (collar.affine base.center base.scale (src a) (letter a) (offset a)).phase) wave
    ∀ (par : PhysicalFeedbackParameters n stage)
      (j : S ≃ₗ[ℝ] SymmetricSquare X)
      (basis : Module.Basis (Fin n) ℝ Cov)
      (u : Module.Basis (Fin n) ℝ F) (rates : MixedInverseRates) (kernel : MaterialGridKernelCosts),
    ∀ (i : L) (word : Key →₀ ℤ), (∑ a ∈ word.support, |(word a : ℝ)|) ≤ 4 →
    (∀ a ∈ word.support, wave a = base.amplitude ^ blockExponent stage) →
    ∀ (z : X) (radius fee : ℝ) (price : ℝ≥0),
      0 ≤ radius → 2 * radius ≤ collar.radius → 1 ≤ fee →
      (∀ a ∈ word.support, ‖letter a‖ ≤ price) →
      (price : ℝ) * T ≤ rates.phase → (price : ℝ) * T ^ 2 ≤ kernel.hessian →
      (price : ℝ) * T ^ (N + 1) ≤ rates.phaseJet →
    let reference := site.amplitude ^ blockExponent stage
    let delta := materialCenterReserve site.amplitude par.detLoss fee
    let fraction := (kernel.spectralFraction j basis u rates : ℝ)
    let Z := closedBall z radius
    Real.sqrt reference ≤ delta → Z ⊆ site.obs i →
      (∀ a ∈ word.support, ∃ y ∈ Z, (site.chart i).symm y ∈ window (src a)) →
    ∀ domain : Set X, IsOpen domain → Z ⊆ domain → domain ⊆ (site.chart i).target →
    ∀ (frame : X → E q →L[ℝ] E (criticalDim n)) (strength : X → E q →L[ℝ] E q)
      (frozen : Key → Cov) (K : ℝ),
      0 ≤ K → (∀ a ∈ word.support, ‖frozen a‖ ≤ K) → 4 * K + 1 ≤ kernel.angles →
    let nominal := materialSignedReading word reference wave frozen
    let row := physicalMaterialShapeRow j site.slope
      (site.G ∘ ((site.chart i).symm : X → M)) frame strength z
    (∀ a ∈ word.support, dist (fderiv ℝ (site.phase i a) z) (frozen a) ≤ fraction * delta / 4) →
    ∀ e : row.ker ≃ₗᵢ[ℝ] F,
      site.amplitude ^ par.detLoss ≤ fee *
        |(Matrix.det (fun a b => normedMixedStressPencil j row nominal (basis b) (e.symm (u a))))| →
    (∀ y ∈ Z, (∑ a : Fin q, ‖iteratedFDeriv ℝ 1
      (normalizedNormalShapeRow site.slope
        (site.G ∘ ((site.chart i).symm : X → M))
        (physicalShapeColumns frame strength a)) y‖) ≤ kernel.rowSlope) →
    PhysicalSourceRowGeometry j site.slope
      (site.G ∘ ((site.chart i).symm : X → M)) frame strength domain Z
      (Real.sqrt reference) (delta / 2)
      N rates.immersion rates.position (2 * (rates.shapeJet : ℝ))
      rates.rightInverse rates.frame rates.strength →
    Nonempty (MaterialGridCarrierSource (q := q) site j basis u rates kernel N i word z radius
      (blockExponent stage) delta) := by
  obtain ⟨T, one, table⟩ := collar.exists_word_phase_tables (κ := Key) N order
  refine ⟨T, one, ?_⟩
  intro base atlasEq windowEq
  subst atlas
  subst window
  intro src letter offset wave site par j basis u rates kernel
    i word mass same z radius fee price rad diameter paidFee letterPaid first hessian higher
    reference delta fraction Z fits seen witnesses domain op inside inChart frame strength frozen K
    kn bound angles nominal row accuracy e spectrum rowSlope geometry
  have loss : 0 ≤ par.detLoss :=
    add_nonneg par.eta_pos.le (mul_nonneg (by positivity) par.beta_pos.le)
  have reserve := materialCenterReserve_spec site.positive site.small loss paidFee
  have small : Real.sqrt reference ≤ 1 := fits.trans reserve.2.1
  have atCenter : z ∈ Z := mem_closedBall_self rad
  have phases := table base.center base.scale base.smallScale i word z radius diameter seen
    src letter offset price letterPaid (fun a ha => by
      obtain ⟨y, hy, hit⟩ := witnesses a ha
      exact ⟨y, hy, seen hy, hit⟩)
    (Real.sqrt reference) delta (Real.sqrt_nonneg _) small fits
  have smooth (a : Key) : ContDiffOn ℝ ∞ (site.phase i a) domain :=
    ((collar.affine base.center base.scale (src a) (letter a) (offset a)).smooth.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas
        (nativeChart_mem_maximalAtlas (base.atlas.smoothChart i) _ _))).contDiffOn.mono inChart
  have fp : 0 < fraction := (kernel.spectralFraction j basis u rates).property
  have en : 0 ≤ fraction * delta / 4 := div_nonneg (mul_nonneg fp.le reserve.1.le) (by norm_num)
  have hrefPos : 0 < reference := Real.rpow_pos_of_pos site.positive _
  have fastest : ∀ a ∈ word.support, reference ≤ site.wavelength i a :=
    fun a ha => le_of_eq (same a ha).symm
  have hNomNorm : ‖Complex.ofRealCLM.comp nominal‖ ≤ 4 * K :=
    (coarse_complex_norm nominal).trans
      (materialSignedReading_norm word reference hrefPos wave frozen kn bound fastest mass)
  have hNomDist : dist (materialSignedReading word reference wave
      (fun a => fderiv ℝ (site.phase i a) z)) nominal ≤ 4 * (fraction * delta / 4) :=
    materialSignedReading_dist word reference hrefPos wave _ frozen en accuracy fastest mass
  have carrier := materialGridCenterCarrier_eq site i word (blockExponent stage) z
    fastest (fun a _ => ((smooth a).contDiffAt (op.mem_nhds (inside atCenter))).of_le (by simp))
  have gap : 2 * delta ≤ |(Matrix.det
      (fun a b => normedMixedStressPencil j row nominal (basis b) (e.symm (u a))))| := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le paidFee)
    calc
      fee * (2 * delta) = site.amplitude ^ par.detLoss := by rw [reserve.2.2.1]; ring
      _ ≤ _ := spectrum
  refine ⟨⟨domain, op, inside, frame, strength, e, nominal,
    (add_le_add hNomNorm (le_refl (1 : ℝ))).trans angles, ?_, ?_, fastest,
    fun a _ => smooth a,
    fun y hy a ha => (phases y hy a ha).2.1.trans first,
    fun y hy a ha => (phases y hy a ha).2.2.1.trans hessian, ?_,
    rowSlope, geometry⟩⟩
  · rw [carrier]
    change dist (Complex.ofRealCLM.comp (materialSignedReading word reference wave
      (fun a => fderiv ℝ (site.phase i a) z))) (Complex.ofRealCLM.comp nominal) ≤ fraction * delta
    exact (coarse_complex_dist _ _).trans (hNomDist.trans_eq (by ring))
  · rw [materialGridCenterMatrix_eq_intrinsic]
    exact gap
  · intro k' hk1 hkN y hy a ha
    exact ((phases y hy a ha).2.2.2 k' hk1 hkN).trans
      (mul_le_mul_of_nonneg_right higher reserve.1.le)

/-- Coarse-band (`exp = blockExponent stage`) counterpart of `history_grid_spectrum`, using the
exact same `fee` and proving the coarse measured-width bounds from the exact same `history_center_entry`. -/
theorem history_coarse_grid_spectrum
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Basis (Fin n) ℝ Cov) (basis : Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (window : L → Set M)
    (closed : ∀ i, IsClosed (window i)) (inside : ∀ i, window i ⊆ (atlas.chart i).source)
    {graph cap : ℝ} (hg : 1 ≤ graph) (cn : 0 ≤ cap) :
    ∃ fee : ℝ, 1 ≤ fee ∧
    ∀ (par : PhysicalFeedbackParameters n stage) {A row inverse fraction drift : ℝ},
    1 ≤ A → 0 ≤ row → 0 ≤ inverse → 0 < fraction →
    let span := historyCenterSpan n A
    ∃ limit : Pos, ∀ site : MixedPhysicalSite Reg L n M,
      site.atlas = atlas → site.window = window → site.amplitude ≤ (limit : ℝ) →
    let h := site.amplitude
    let reach := h ^ (blockExponent stage / 2 - par.β)
    let δ := materialCenterReserve h par.detLoss fee
    let reference := h ^ blockExponent stage
    ∀ u : Pos, (u : ℝ) = 33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128 →
      (u : ℝ) ≤ 1 →
    0 < δ ∧ Real.sqrt reference ≤ (u : ℝ) ∧ Real.sqrt reference / (u : ℝ) ≤ δ / 2 ∧
    Real.sqrt reference ≤ δ ∧ drift * (reach / (u : ℝ)) ≤ fraction * δ / 4 ∧
    ∀ (i o : L) {k' order : ℕ}
      (N : NormalMeanChart S k' site.reference (site.chart i) site.σ)
      (metric : S ≃L[ℝ] StrongDual ℝ S) (room : Set X) (c y z : X),
    let ob := site.chart o
    let own := site.chart i
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let J := fderiv ℝ back z
    PurchasedNormalRowBounds N metric order room (128 * (u : ℝ)) row inverse →
    closedBall c (8 * (u : ℝ)) ⊆ room → room ⊆ N.domain →
    y ∈ closedBall c (4 * (u : ℝ)) → z ∈ site.obs o → ob.symm z ∈ site.window i →
    back z ∈ closedBall c (8 * (u : ℝ)) → dist (back z) y ≤ span * reach →
    ∀ grid : S →L[ℝ] CriticalEmbedding.E k',
    grid = (N.row (back z)).comp (historyStress tensor J) → Surjective grid →
    ∀ (word : Reg →₀ ℤ) (frozen : Reg → Cov),
    (∀ a ∈ word.support, reference ≤ site.wavelength o a) →
    (∑ a ∈ word.support, |(word a : ℝ)|) ≤ 4 → (∀ a ∈ word.support, ‖frozen a‖ ≤ cap) →
    let ξ := materialSignedReading word reference (site.wavelength o) frozen
    let freq := fun a => (frozen a).comp J
    let nominal := materialSignedReading word reference (site.wavelength o) freq
    ∀ (old : (N.row y).ker ≃ₗᵢ[ℝ] X) (tested : ℝ), h ^ par.detLoss < tested →
    tested ≤ graph * |(materialGridCenterMatrix tensor dual basis (N.row y) old ξ).det| →
    ∃ e : grid.ker ≃ₗᵢ[ℝ] X,
      h ^ par.detLoss ≤ fee * |Matrix.det (fun l j =>
        normedMixedStressPencil tensor grid nominal (dual j) (e.symm (basis l)))| := by
  obtain ⟨T, _, observe⟩ := history_observer_reading (Key := Reg) atlas window closed inside
  obtain ⟨C, hC, P, hP, transfer⟩ := history_row_motion (M := M) tensor dual basis T (4 * cap)
  let fee := graph * P * (C + 1)
  have one : 1 ≤ fee := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hg hP) (by linarith only [hC])
  refine ⟨fee, one, ?_⟩
  intro par A row inverse fraction drift big rn kn fp span
  have pn : 0 ≤ span := by
    have ap := zero_lt_one.trans_le big
    unfold span historyCenterSpan
    positivity
  have dn : 0 ≤ max drift (fraction / 2) := (half_pos fp).le.trans (le_max_right _ _)
  obtain ⟨_, limit, lp, _, charged⟩ := history_center_entry par hg hP hC fp dn
    (mul_nonneg kn (mul_nonneg rn pn))
  refine ⟨⟨limit, lp⟩, ?_⟩
  intro site same aligned small h reach δ reference u width short
  obtain ⟨dp, ds, _, accuracy, cover⟩ := charged h site.positive small
  rw [← width] at accuracy
  obtain ⟨_, narrow, ratio, fits, err⟩ :=
    history_coarse_measured_width par site.positive site.small short fp ds accuracy
  refine ⟨dp, narrow, ratio, fits, err, ?_⟩
  intro i o k' order N metric room c y z ob own back J prices within domain lattice seen
    visit placed moved grid equal onto word frozen fastest mass bound ξ freq nominal old tested gap paid
  obtain ⟨target, src, forward, reverse, pricesAt⟩ := observe site same aligned o i z seen visit
  obtain ⟨norm, _, reading⟩ := pricesAt word reference frozen cap cn
    (Real.rpow_pos_of_pos site.positive _) fastest mass bound
  have up := u.property
  have y₀ : y ∈ closedBall c (8 * (u : ℝ)) :=
    closedBall_subset_closedBall (by linarith only [up] : 4 * (u : ℝ) ≤ 8 * (u : ℝ)) lattice
  have cancel := (history_chart_differentials ob own
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) _ _)
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) _ _) z target src).1
  have motion : inverse * (row * ‖back z - y‖) ≤ inverse * (row * span) * reach := by
    rw [← dist_eq_norm]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left moved rn) kn).trans_eq ?_
    ring
  obtain ⟨fit, amount⟩ := cover _ motion
  obtain ⟨e, actual⟩ := transfer N metric room (128 * (u : ℝ)) row inverse (by positivity)
    prices c (8 * (u : ℝ)) within domain y y₀ (back z) placed J _ cancel forward reverse grid equal
    onto fit old ξ norm δ (amount tested _ gap paid)
  refine ⟨e, ?_⟩
  have measured : 2 * δ ≤ |(materialGridCenterMatrix tensor dual basis grid e nominal).det| := by
    rw [show nominal = ξ.comp J from reading.symm]
    exact actual
  rw [materialGridCenterMatrix_eq_intrinsic] at measured
  have loss : 0 ≤ par.detLoss := add_nonneg par.eta_pos.le
    (mul_nonneg (by positivity) par.beta_pos.le)
  have exactFee := (materialCenterReserve_spec site.positive site.small loss one).2.2.1
  refine exactFee.trans_le ?_
  rw [mul_comm (2 : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left measured (zero_le_one.trans one)

end CoarseCarrier

/-! ## Section 3: Simultaneous Coarse (`e`) + Fine (`e + 2 * par.β`) Paid Carrier Producer -/

section SimultaneousCoarseAndFine

variable {n k stage : ℕ} {M L : Type*}
  [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [T2Space M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Cov" => StrongDual ℝ X

private theorem bandWidth_one_zero (par : PhysicalFeedbackParameters n stage)
    {h : ℝ} (hh : 0 < h) :
    (bandWidth par 1 h 0) ^ 2 = h ^ blockExponent stage := by
  unfold bandWidth stepExponent
  simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
  exact Real.sq_sqrt (Real.rpow_nonneg hh.le _)

private theorem bandWidth_one_one (par : PhysicalFeedbackParameters n stage)
    {h : ℝ} (hh : 0 < h) :
    (bandWidth par 1 h 1) ^ 2 = h ^ (blockExponent stage + 2 * par.β) := by
  unfold bandWidth stepExponent
  simp only [Nat.cast_one, div_one, one_mul]
  exact Real.sq_sqrt (Real.rpow_nonneg hh.le _)

/-- **Simultaneous Coarse + Fine Two-Band Paid Carrier Producer**:
Chooses ONE pre-state `(request, quote, stable, fee, one)` BEFORE `par`, and AFTER
`(rates, kernel, par)` yields ONE `limit : Pos` simultaneously supplying:
1. **Fine (`e + 2 * par.β`) `MaterialGridCarrierSource`** for ANY two-band word
   (`wave a = h ^ e ∨ wave a = h ^ (e + 2 * par.β)`), AND
2. **Coarse (`e`) `MaterialGridCarrierSource`** for ANY pure Band-0 word (`wave a = h ^ e`),
BOTH consuming the **exact same** fine-reference Joint-LLL determinant lower bound and coarse `G` jets! -/
theorem history_coarse_and_fine_grid_carrier_paid
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Basis (Fin n) ℝ Cov) (basis : Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (collar : MaterialPhaseCollar atlas win.window)
    (J : ℕ) (jp : 1 ≤ J) (graph cap K price row inverse α value : ℝ)
    (hg : 1 ≤ graph) (cn : 0 ≤ cap) (kn : 0 ≤ K) (pn : 0 ≤ price)
    (rn : 0 ≤ row) (up : 0 ≤ inverse) (ap : 0 < α) :
    ∃ request : MixedInverseRates, ∃ quote : MaterialGridKernelCosts,
    MaterialGridKernelCosts.rates basis request = request ∧
    ∃ fee : ℝ, 1 ≤ fee ∧
    ∀ (rates : MixedInverseRates) (kernel : MaterialGridKernelCosts),
    request.PaidBy rates → quote.angles ≤ kernel.angles →
    quote.rowSlope ≤ kernel.rowSlope → quote.hessian ≤ kernel.hessian →
    ∀ (par : PhysicalFeedbackParameters n stage) (A drift : ℝ), 1 ≤ A →
    let span := historyCenterSpan n A
    ∃ limit : Pos, ∀ base : MixedPhysicalSite Reg L n M,
      base.atlas = atlas → base.window = win.window → base.amplitude ≤ (limit : ℝ) →
    let h := base.amplitude
    let e := blockExponent stage
    let ref := h ^ (e + 2 * par.β)
    let ell₀ := Real.sqrt (h ^ e)
    let reach := h ^ (e / 2 - par.β)
    let δ := materialCenterReserve h par.detLoss fee
    ∀ (u : Pos), (u : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 → (u : ℝ) ≤ 1 →
    ∀ (src : Reg → L) (letter : Reg → Cov) (offset wave : Reg → ℝ),
    ∀ φ : Reg → M → ℝ, φ = (fun a =>
      (collar.affine base.center base.scale (src a) (letter a) (offset a)).phase) →
    let site := base.withMaterialPhases φ wave
    ∀ (o i : L) (word : Reg →₀ ℤ) (z : X) (radius : ℝ),
    0 ≤ radius → 2 * radius ≤ collar.radius →
    let Z := closedBall z radius
    let ob := site.chart o
    let own := site.chart i
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let G := site.G ∘ (ob.symm : X → M)
    Z ⊆ site.obs o → (∑ a ∈ word.support, |(word a : ℝ)|) ≤ 4 →
    (∀ a ∈ word.support, (wave a = h ^ e ∨ wave a = ref) ∧
      ‖letter a‖ ≤ price ∧ ∃ y ∈ Z, ob.symm y ∈ win.window (src a)) →
    ∀ {order Q : ℕ}, J ≤ order → J ≤ Q →
    ∀ (N : NormalMeanChart S k site.reference own site.σ)
      (metric : S ≃L[ℝ] StrongDual ℝ S) (room : Set X) (c y : X),
    N.stress = tensor → PurchasedNormalRowBounds N metric order room (128 * (u : ℝ)) row inverse →
    closedBall c (8 * (u : ℝ)) ⊆ room → room ⊆ N.domain → y ∈ closedBall c (4 * (u : ℝ)) →
    (∀ x ∈ Z, ob.symm x ∈ site.window i ∧ back x ∈ closedBall c (8 * (u : ℝ)) ∧
      dist (back x) y ≤ span * reach) →
    (∀ x ∈ site.obs o, ∀ v : X, α ^ 2 * ‖v‖ ^ 2 ≤ ‖fderiv ℝ G x v‖ ^ 2) →
    (∀ j ≤ Q, ∀ x ∈ site.obs o, ell₀ ^ j * ‖iteratedFDeriv ℝ (j + 1) G x‖ ≤ value) →
    ∀ frozen : Reg → Cov,
    let freq := fun a => (frozen a).comp (fderiv ℝ back z)
    let ξ_fine := materialSignedReading word ref wave frozen
    (∀ a ∈ word.support, ‖frozen a‖ ≤ cap ∧ ‖freq a‖ ≤ K ∧
      dist (fderiv ℝ (site.phase o a) z) (freq a) ≤ drift * (reach / (u : ℝ))) →
    ∀ (old : (N.row y).ker ≃ₗᵢ[ℝ] X) (tested : ℝ), h ^ par.detLoss < tested →
    tested ≤ graph * |(materialGridCenterMatrix tensor dual basis (N.row y) old ξ_fine).det| →
    Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis rates kernel J o word z radius
      (e + 2 * par.β) δ) ∧
    ((∀ a ∈ word.support, wave a = h ^ e) →
      Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis rates kernel J o word z radius
        e δ)) := by
  obtain ⟨T_fine, hTf1, assembleFine⟩ := history_fine_collared_material_source
    (Key := Reg) (S := S) (F := X) (q := k) (stage := stage) (levels := 1) atlas win.window collar J jp
  obtain ⟨T_coarse, hTc1, assembleCoarse⟩ := history_coarse_collared_material_source
    (Key := Reg) (S := S) (F := X) (q := k) (stage := stage) atlas win.window collar J jp
  let T : ℝ := max T_fine T_coarse
  have hT1 : 1 ≤ T := hTf1.trans (le_max_left _ _)
  obtain ⟨B, _, P, _, realize⟩ := history_grid_row tensor atlas win.window win.closed win.inside J
  let cost := fun j => ∑ l : Fin k,
    materialTensorPullbackPrice j B * (‖physicalNormalColumnRead tensor l‖ * row)
  let paid : ℝ≥0 := ⟨price, pn⟩
  obtain ⟨request, quote, stable, first₀, hess₀, higher₀, angles₀, slope₀, record⟩ :=
    history_observer_budget (q := k) (S := S) basis J α ap T K value (1 + P * inverse)
      (((J.factorial : ℝ) * B ^ J) * 2) paid cost
  obtain ⟨feeF, oneF, checkFine⟩ := history_grid_spectrum (stage := stage) tensor dual basis
    atlas win.window win.closed win.inside hg cn
  obtain ⟨feeC, oneC, checkCoarse⟩ := history_coarse_grid_spectrum (stage := stage) tensor dual basis
    atlas win.window win.closed win.inside hg cn
  have hfeeEq : feeF = feeC := rfl
  let fee : ℝ := feeF
  refine ⟨request, quote, stable, fee, oneF, ?_⟩
  intro rates kernel pay anglePay rowPay hessPay par A drift big span
  have hTfLe : T_fine ≤ T := le_max_left _ _
  have hTcLe : T_coarse ≤ T := le_max_right _ _
  have hTnn : 0 ≤ T := zero_le_one.trans hT1
  have hTfNN : 0 ≤ T_fine := zero_le_one.trans hTf1
  have hTcNN : 0 ≤ T_coarse := zero_le_one.trans hTc1
  have first : (paid : ℝ) * T ≤ rates.phase :=
    first₀.trans (show (request.phase : ℝ) ≤ rates.phase from pay.phase)
  have hess : (paid : ℝ) * T ^ 2 ≤ kernel.hessian :=
    hess₀.trans (show (quote.hessian : ℝ) ≤ kernel.hessian from hessPay)
  have higher : (paid : ℝ) * T ^ (J + 1) ≤ rates.phaseJet :=
    higher₀.trans (show (request.phaseJet : ℝ) ≤ rates.phaseJet from pay.phaseJet)
  have firstF : (paid : ℝ) * T_fine ≤ rates.phase :=
    (mul_le_mul_of_nonneg_left hTfLe pn).trans first
  have hessF : (paid : ℝ) * T_fine ^ 2 ≤ kernel.hessian :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTfNN hTfLe 2) pn).trans hess
  have higherF : (paid : ℝ) * T_fine ^ (J + 1) ≤ rates.phaseJet :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTfNN hTfLe (J + 1)) pn).trans higher
  have firstC : (paid : ℝ) * T_coarse ≤ rates.phase :=
    (mul_le_mul_of_nonneg_left hTcLe pn).trans first
  have hessC : (paid : ℝ) * T_coarse ^ 2 ≤ kernel.hessian :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTcNN hTcLe 2) pn).trans hess
  have higherC : (paid : ℝ) * T_coarse ^ (J + 1) ≤ rates.phaseJet :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTcNN hTcLe (J + 1)) pn).trans higher
  have angles := angles₀.trans (show (quote.angles : ℝ) ≤ kernel.angles from anglePay)
  have slope := slope₀.trans (show (quote.rowSlope : ℝ) ≤ kernel.rowSlope from rowPay)
  obtain ⟨limF, coveredF⟩ := checkFine par (drift := drift) big rn up
    (kernel.spectralFraction tensor dual basis rates).property
  obtain ⟨limC, coveredC⟩ := checkCoarse par (drift := drift) big rn up
    (kernel.spectralFraction tensor dual basis rates).property
  refine ⟨⟨min (limF : ℝ) (limC : ℝ), lt_min limF.property limC.property⟩, ?_⟩
  intro base same aligned small h e ref ell₀ reach δ u width short
    src letter offset wave φ affine
  subst φ
  intro site o i word z radius rad diameter Z ob own back G seen mass labels
    order Q high highQ N metric room c y nt priceAt holds domain lattice visits
    gram jetsCoarse frozen freq ξ_fine measured old tested gap paidAt
  have hsmallF : base.amplitude ≤ (limF : ℝ) := small.trans (min_le_left _ _)
  have hsmallC : base.amplitude ≤ (limC : ℝ) := small.trans (min_le_right _ _)
  have position : MapsTo back Z room := fun x hx => holds (visits x hx).2.1
  have upos := u.property
  have center : z ∈ Z := mem_closedBall_self rad
  have live := visits z center
  let frame := N.frame ∘ back
  let strength := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
  let grid := physicalMaterialShapeRow tensor site.slope G frame strength z
  have hRefLeCoarse : ref ≤ h ^ e :=
    Real.rpow_le_rpow_of_exponent_ge base.positive base.small (by linarith only [par.beta_pos])
  have hEllLe : Real.sqrt ref ≤ ell₀ := Real.sqrt_le_sqrt hRefLeCoarse
  have jetsFine : ∀ j ≤ Q, ∀ x ∈ site.obs o, (Real.sqrt ref) ^ j * ‖iteratedFDeriv ℝ (j + 1) G x‖ ≤ value := by
    intro j hj x hx
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hEllLe j) (norm_nonneg _)).trans
      (jetsCoarse j hj x hx)
  constructor
  · -- Part 1: Fine (`e + 2 * par.β`) carrier source
    obtain ⟨dp, narrow, ratio, fits, accuracy, transfer⟩ := coveredF site same aligned hsmallF u width short
    obtain ⟨O, opened, within, target, sameRow, slopeAt, geo⟩ :=
      realize site same aligned o i high highQ N metric nt room Z (128 * (u : ℝ)) row inverse priceAt
        seen domain position (fun x hx => (visits x hx).1) u (Real.sqrt ref) (δ / 2) α value short
        (by linarith only [upos]) (Real.sqrt_nonneg _) narrow ratio ap
        (fun x hx => gram x (seen hx)) (fun j hj x hx => jetsFine j hj x (seen hx))
    have hFast : ∀ a ∈ word.support, ref ≤ site.wavelength o a := by
      intro a ha
      rcases (labels a ha).1 with h0 | h1
      · exact hRefLeCoarse.trans_eq h0.symm
      · exact le_of_eq h1.symm
    obtain ⟨eDet, det⟩ := transfer i o N metric room c y z priceAt holds domain lattice (seen center)
      live.1 live.2.1 live.2.2 grid (sameRow z (within center)) (geo.onto z (within center))
      word frozen hFast mass (fun a ha => (measured a ha).1)
      old tested gap paidAt
    let level : Reg → ℕ := fun a => if wave a = h ^ e then 0 else 1
    have hLevHigh : ∀ a ∈ word.support, level a ≤ 1 := by
      intro a _; dsimp only [level]; split_ifs <;> omega
    have hLevWave : ∀ a ∈ word.support, wave a = (bandWidth par 1 base.amplitude (level a)) ^ 2 := by
      intro a ha
      dsimp only [level]
      split_ifs with h0
      · rw [bandWidth_one_zero par base.positive]; exact h0
      · rw [bandWidth_one_one par base.positive]
        exact ((labels a ha).1).resolve_left h0
    exact assembleFine base same aligned src letter offset wave par zero_lt_one tensor dual basis rates kernel
      o word mass level hLevHigh hLevWave
      z radius fee paid rad diameter oneF (fun a ha => (labels a ha).2.1) firstF hessF higherF
      fits seen (fun a ha => (labels a ha).2.2) O opened within target frame strength freq K kn
      (fun a ha => (measured a ha).2.1) angles (fun a ha => (measured a ha).2.2.trans accuracy)
      eDet det (fun x hx => (slopeAt x hx).trans slope)
      (history_row_geometry_paid pay tensor site.slope G frame strength O Z (Real.sqrt ref) δ dp.le J
        (record tensor site.slope G frame strength O Z (Real.sqrt ref) δ dp.le geo))
  · -- Part 2: Coarse (`e`) carrier source for pure Band-0 words
    intro hAllBand0
    obtain ⟨dp, narrow, ratio, fits, accuracy, transfer⟩ := coveredC site same aligned hsmallC u width short
    have hδEq : materialCenterReserve h par.detLoss feeC = δ := by dsimp only [δ, fee]; rw [hfeeEq]
    rw [hδEq] at dp narrow ratio fits accuracy transfer
    obtain ⟨O, opened, within, target, sameRow, slopeAt, geo⟩ :=
      realize site same aligned o i high highQ N metric nt room Z (128 * (u : ℝ)) row inverse priceAt
        seen domain position (fun x hx => (visits x hx).1) u ell₀ (δ / 2) α value short
        (by linarith only [upos]) (Real.sqrt_nonneg _) narrow ratio ap
        (fun x hx => gram x (seen hx)) (fun j hj x hx => jetsCoarse j hj x (seen hx))
    have hFastC : ∀ a ∈ word.support, h ^ e ≤ site.wavelength o a :=
      fun a ha => le_of_eq (hAllBand0 a ha).symm
    have hPaidCoarse : tested ≤ graph *
        |(materialGridCenterMatrix tensor dual basis (N.row y) old
          (materialSignedReading word (h ^ e) wave frozen)).det| :=
      paidAt.trans (mul_le_mul_of_nonneg_left
        (band0_coarse_det_ge_fine_det tensor dual basis (N.row y) old
          base.positive base.small par.beta_pos.le word wave frozen)
        (zero_le_one.trans hg))
    obtain ⟨eDet, det⟩ := transfer i o N metric room c y z priceAt holds domain lattice (seen center)
      live.1 live.2.1 live.2.2 grid (sameRow z (within center)) (geo.onto z (within center))
      word frozen hFastC mass (fun a ha => (measured a ha).1)
      old tested gap hPaidCoarse
    rw [← hfeeEq] at det
    exact assembleCoarse base same aligned src letter offset wave par tensor dual basis rates kernel
      o word mass hAllBand0
      z radius fee paid rad diameter oneF (fun a ha => (labels a ha).2.1) firstC hessC higherC
      fits seen (fun a ha => (labels a ha).2.2) O opened within target frame strength freq K kn
      (fun a ha => (measured a ha).2.1) angles (fun a ha => (measured a ha).2.2.trans accuracy)
      eDet det (fun x hx => (slopeAt x hx).trans slope)
      (history_row_geometry_paid pay tensor site.slope G frame strength O Z ell₀ δ dp.le J
        (record tensor site.slope G frame strength O Z ell₀ δ dp.le geo))

end SimultaneousCoarseAndFine

/-! ## Section 4: Arbitrary-Order, Arbitrary-Palette Four-Stage Carrier Dispatcher -/

section FourStageDispatcher

variable {n k : ℕ} {M L : Type*} [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Cov" => StrongDual ℝ X

/-- **Arbitrary-Order, Arbitrary-Palette Four-Stage Carrier Dispatcher**:
Given ONE coarse word oracle (for pure Band-0 words touched by `coverU` at `e`, order `Jmax`)
and ONE fine word oracle (for arbitrary two-band words touched by `coverU` or `coverP` at
`e_fine`, order `Jmax`), simultaneously produces ALL FOUR `MaterialGridCarrierSource` families
consumed by `Neon2AttenuatedDrivenClosure.physicalQuarticPacketSolve_of_twoBand_attenuated_driven`:
- Stage 0 (`selectedReturnWordSet pal₀ 2 mask (live_L.forcing U U U 0 o)` at `e_coarse`, order `J₀`),
- Stage 1 (`selectedReturnWordSet pal₁ 3 mask (live_L.forcing U Y U 1 o)` at `e_coarse`, order `J₁`),
- Cross (`selectedReturnWordSet palCross 3 mask (live_both.forcing U P U 1 o)` at `e_fine`, order `J_R`),
- Stage 2 (`selectedReturnWordSet pal₂ 4 mask (live_both.forcing U (Y+P) (Z+R) 2 o)` at `e_fine`, order `J₂`). -/
theorem twoBand_four_stage_carriers_of_word_oracles
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Basis (Fin n) ℝ Cov) (basis : Basis (Fin n) ℝ X)
    (rates : Fin 3 → MixedInverseRates) (kernels : Fin 3 → MaterialGridKernelCosts)
    (Jmax J₀ J₁ J_R J₂ : ℕ)
    (hJ₀ : J₀ ≤ Jmax) (hJ₁ : J₁ ≤ Jmax) (hJR : J_R ≤ Jmax) (hJ₂ : J₂ ≤ Jmax)
    (site : MixedPhysicalSite Reg L n M)
    (φ_L φ_R : Reg → M → ℝ) (tune_L tune_R : Reg → ℝ)
    (U Y Z P₀ R : MixedPhysicalWeight Reg n M) (c_scale : ℝ)
    (coverU : MixedPrimaryCover (site.withMaterialPhases φ_L tune_L) U)
    (coverP₀ : MixedPrimaryCover (site.withMaterialPhases
      (fun a => match a with | .inl k => φ_L (.inl k) | .inr k => φ_R (.inr k))
      (fun a => match a with | .inl k => tune_L (.inl k) | .inr k => tune_R (.inr k))) P₀)
    (hY : (site.withMaterialPhases φ_L tune_L).uses Y ((site.withMaterialPhases φ_L tune_L).forcing U U U 0))
    (hY_both : (site.withMaterialPhases
      (fun a => match a with | .inl k => φ_L (.inl k) | .inr k => φ_R (.inr k))
      (fun a => match a with | .inl k => tune_L (.inl k) | .inr k => tune_R (.inr k))).uses Y
      ((site.withMaterialPhases
        (fun a => match a with | .inl k => φ_L (.inl k) | .inr k => φ_R (.inr k))
        (fun a => match a with | .inl k => tune_L (.inl k) | .inr k => tune_R (.inr k))).forcing U U U 0))
    (hZ : (site.withMaterialPhases
      (fun a => match a with | .inl k => φ_L (.inl k) | .inr k => φ_R (.inr k))
      (fun a => match a with | .inl k => tune_L (.inl k) | .inr k => tune_R (.inr k))).uses Z
      ((site.withMaterialPhases
        (fun a => match a with | .inl k => φ_L (.inl k) | .inr k => φ_R (.inr k))
        (fun a => match a with | .inl k => tune_L (.inl k) | .inr k => tune_R (.inr k))).forcing U Y U 1))
    (hR : (site.withMaterialPhases
      (fun a => match a with | .inl k => φ_L (.inl k) | .inr k => φ_R (.inr k))
      (fun a => match a with | .inl k => tune_L (.inl k) | .inr k => tune_R (.inr k))).uses R
      ((site.withMaterialPhases
        (fun a => match a with | .inl k => φ_L (.inl k) | .inr k => φ_R (.inr k))
        (fun a => match a with | .inl k => tune_L (.inl k) | .inr k => tune_R (.inr k))).forcing U
        (scaleMixedWeight P₀ c_scale) U 1))
    (origins : L → X) (mesh : Pos) (o : L) (cell : Fin n → ℤ)
    (pal₀ pal₁ palCross pal₂ : Finset Reg) (e_coarse e_fine Δ : ℝ)
    (mkCoarse : ∀ (stageIdx : Fin 2) (l : Reg →₀ ℤ),
      2 ≤ l.support.card → (∑ a ∈ l.support, |(l a : ℝ)|) ≤ 4 →
      (∃ y ∈ physicalGridSourceBody site.atlas site.center site.scale origins mesh o cell,
        ∀ j ∈ l.support, ∃ a, coverU.primary a = j ∧
          (site.chart o).symm y ∈ (site.chart (coverU.source a)).symm '' coverU.body a) →
      Nonempty (MaterialGridCarrierSource (q := k) (site.withMaterialPhases φ_L tune_L)
        tensor dual basis (rates stageIdx.castSucc) (kernels stageIdx.castSucc)
        Jmax o l (nativeGridCenter (origins o) mesh cell) (materialGridRadius n mesh) e_coarse Δ))
    (mkFine : ∀ (stageIdx : Fin 3) (l : Reg →₀ ℤ),
      2 ≤ l.support.card → (∑ a ∈ l.support, |(l a : ℝ)|) ≤ 4 →
      (∃ y ∈ physicalGridSourceBody site.atlas site.center site.scale origins mesh o cell,
        ∀ j ∈ l.support,
          (∃ a, coverU.primary a = j ∧
            (site.chart o).symm y ∈ (site.chart (coverU.source a)).symm '' coverU.body a) ∨
          (∃ a, coverP₀.primary a = j ∧
            (site.chart o).symm y ∈ (site.chart (coverP₀.source a)).symm '' coverP₀.body a)) →
      Nonempty (MaterialGridCarrierSource (q := k)
        (site.withMaterialPhases
          (fun a => match a with | .inl k => φ_L (.inl k) | .inr k => φ_R (.inr k))
          (fun a => match a with | .inl k => tune_L (.inl k) | .inr k => tune_R (.inr k)))
        tensor dual basis (rates stageIdx) (kernels stageIdx)
        Jmax o l (nativeGridCenter (origins o) mesh cell) (materialGridRadius n mesh) e_fine Δ)) :
    let live_L := site.withMaterialPhases φ_L tune_L
    let φ_both : Reg → M → ℝ := fun a => match a with | .inl k => φ_L (.inl k) | .inr k => φ_R (.inr k)
    let tune_both : Reg → ℝ := fun a => match a with | .inl k => tune_L (.inl k) | .inr k => tune_R (.inr k)
    let live_both := site.withMaterialPhases φ_both tune_both
    let P := scaleMixedWeight P₀ c_scale
    let z := nativeGridCenter (origins o) mesh cell
    let mask := physicalGridSourceBody site.atlas site.center site.scale origins mesh o cell
    (∀ l ∈ selectedReturnWordSet pal₀ 2 mask (live_L.forcing U U U 0 o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := k) live_L tensor dual basis (rates 0) (kernels 0)
        J₀ o l z (materialGridRadius n mesh) e_coarse Δ)) ∧
    (∀ l ∈ selectedReturnWordSet pal₁ 3 mask (live_L.forcing U Y U 1 o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := k) live_L tensor dual basis (rates 1) (kernels 1)
        J₁ o l z (materialGridRadius n mesh) e_coarse Δ)) ∧
    (∀ l ∈ selectedReturnWordSet palCross 3 mask (live_both.forcing U P U 1 o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := k) live_both tensor dual basis (rates 1) (kernels 1)
        J_R o l z (materialGridRadius n mesh) e_fine Δ)) ∧
    (∀ l ∈ selectedReturnWordSet pal₂ 4 mask
        (live_both.forcing U (appendMixedWeight Y P) (appendMixedWeight Z R) 2 o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := k) live_both tensor dual basis (rates 2) (kernels 2)
        J₂ o l z (materialGridRadius n mesh) e_fine Δ)) := by
  intro live_L φ_both tune_both live_both P z mask
  have hMaskIn : mask ⊆ (site.chart o).target :=
    (nativeGridPaletteWindow_spec site origins mesh o cell).2.2.trans
      (nativeGridPaletteWindow_spec site origins mesh o cell).2.1
  let coverU_both : MixedPrimaryCover live_both U :=
    { source := coverU.source, body := coverU.body, primary := coverU.primary,
      closed := coverU.closed, realBody := coverU.realBody, imagBody := coverU.imagBody,
      label := coverU.label, countRate := coverU.countRate, loss := coverU.loss, count := coverU.count }
  let coverP := scaleMixedWeight_cover coverP₀ c_scale
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hsel hmany
    obtain ⟨y, hy, htouch⟩ := selected_word_common_primary_point live_L U U U 0 coverU
      o pal₀ mask hMaskIn (fun bad => by omega) (fun bad => by omega) l hsel
    have hmass : (∑ a ∈ l.support, |(l a : ℝ)|) ≤ 4 :=
      (selectedReturnWordSet_spec hsel).2.2.1.trans (by norm_num)
    exact Nonempty.map (materialGridCarrierSource_lower_order hJ₀)
      (mkCoarse 0 l hmany hmass ⟨y, hy, htouch⟩)
  · intro l hsel hmany
    obtain ⟨y, hy, htouch⟩ := selected_word_common_primary_point live_L U Y U 1 coverU
      o pal₁ mask hMaskIn (fun _ => hY) (fun bad => by omega) l hsel
    have hmass : (∑ a ∈ l.support, |(l a : ℝ)|) ≤ 4 :=
      (selectedReturnWordSet_spec hsel).2.2.1.trans (by norm_num)
    exact Nonempty.map (materialGridCarrierSource_lower_order hJ₁)
      (mkCoarse 1 l hmany hmass ⟨y, hy, htouch⟩)
  · intro l hsel hmany
    obtain ⟨y, hy, hmass, htouch⟩ := twoScale_common_primary_point_cross live_both U P
      coverU_both coverP o palCross mask hMaskIn l hsel
    exact Nonempty.map (materialGridCarrierSource_lower_order hJR)
      (mkFine 1 l hmany hmass ⟨y, hy, htouch⟩)
  · intro l hsel hmany
    obtain ⟨y, hy, hmass, htouch⟩ := twoScale_common_primary_point_stage2_general live_both U P Y Z R
      coverU_both coverP hY_both hZ hR o pal₂ mask hMaskIn l hsel
    exact Nonempty.map (materialGridCarrierSource_lower_order hJ₂)
      (mkFine 2 l hmany hmass ⟨y, hy, htouch⟩)

end FourStageDispatcher

#print axioms materialGridCenterMatrix_smul
#print axioms band0_coarse_det_ge_fine_det
#print axioms materialGridCarrierSource_of_phase_wave_congr
#print axioms history_coarse_collared_material_source
#print axioms history_coarse_grid_spectrum
#print axioms history_coarse_and_fine_grid_carrier_paid
#print axioms twoBand_four_stage_carriers_of_word_oracles

end CriticalEmbedding.Feedback.Neon2MainCarrierAdapter
