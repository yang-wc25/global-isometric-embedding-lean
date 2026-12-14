import CriticalEmbedding.Feedback.HistoryFineReference
import CriticalEmbedding.Convergence.PhysicalMaterialPhaseCollars

/-! # The measured fine-reference word on its actual receiving ball

The angular election has already measured the fine-reference pencil.
There is no second change of units and no second determinant loss here.
The nominal covector is the original frozen signed sum. Its norm and
its discrepancy from the actual phase are proved from the same letters.
-/

noncomputable section
open Set Filter Function Metric Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology Classical NNReal
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Installation CriticalEmbedding.Phase1

variable {n stage levels : ℕ}

private theorem fine_complex_norm (ξ : StrongDual ℝ (CriticalEmbedding.E n)) :
    ‖Complex.ofRealCLM.comp ξ‖ ≤ ‖ξ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  simpa only [ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,
    Complex.norm_real,Real.norm_eq_abs] using ξ.le_opNorm z

private theorem fine_complex_dist (a b : StrongDual ℝ (CriticalEmbedding.E n)) :
    dist (Complex.ofRealCLM.comp a) (Complex.ofRealCLM.comp b) ≤ dist a b := by
  simp only [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply,← Complex.ofReal_sub,Complex.norm_real] using (a-b).le_opNorm x

variable {M Key idx : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [CompactSpace M] [T2Space M]
  [DecidableEq Key] [Fintype idx] [DecidableEq idx]

/-- A word has at most four units of signed mass at the common fine
reference. The frozen reading and the physical derivative use the same
actual wavelengths, even when all occupied layers are intermediate. -/
theorem history_fine_center (par : PhysicalFeedbackParameters n stage)
    (positive : 0 < levels) (site : MixedPhysicalSite Key idx n M)
    (i : idx) (word : Key →₀ ℤ)
    (mass : (∑ a ∈ word.support, |(word a:ℝ)|) ≤ 4)
    (level : Key → ℕ) (high : ∀ a ∈ word.support, level a ≤ levels)
    (same : ∀ a ∈ word.support, site.wavelength i a =
      (bandWidth par levels site.amplitude (level a))^2)
    (z : CriticalEmbedding.E n) (frozen : Key → StrongDual ℝ (CriticalEmbedding.E n))
    {K ε : ℝ} (kn : 0 ≤ K) (en : 0 ≤ ε)
    (bound : ∀ a ∈ word.support, ‖frozen a‖ ≤ K)
    (accuracy : ∀ a ∈ word.support, dist (fderiv ℝ (site.phase i a) z) (frozen a) ≤ ε) :
    let reference := site.amplitude^(blockExponent stage+2*par.β)
    let nominal := materialSignedReading word reference (site.wavelength i) frozen
    (∀ a ∈ word.support, reference ≤ site.wavelength i a) ∧
    ‖Complex.ofRealCLM.comp nominal‖ ≤ 4*K ∧
    dist (materialSignedReading word reference (site.wavelength i)
      (fun a => fderiv ℝ (site.phase i a) z)) nominal ≤ 4*ε := by
  intro reference nominal
  have coefficients := history_fine_coefficients par positive site.positive site.small
    word mass level (site.wavelength i) high same
  have fastest : ∀ a ∈ word.support, reference ≤ site.wavelength i a :=
    fun a ha => (coefficients.2.1 a ha).2.1
  refine ⟨fastest,?_,?_⟩
  · exact (fine_complex_norm nominal).trans
      (materialSignedReading_norm word reference coefficients.1 _ frozen kn bound fastest mass)
  · exact materialSignedReading_dist word reference coefficients.1 _ _ frozen en accuracy fastest mass

variable {S F : Type*} {q : ℕ} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Construct the carrier source from the actual fine-reference
determinant and the coarse terminal geometry on the same receiving
ball. Neither an angle-bound field nor a signed center-cost field is
supplied. Both are paid by the original frozen letters. -/
def history_fine_source (par : PhysicalFeedbackParameters n stage)
    (positive : 0 < levels) (site : MixedPhysicalSite Key idx n M)
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (basis : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (u : Module.Basis (Fin n) ℝ F) (rates : MixedInverseRates) (kernel : MaterialGridKernelCosts)
    (N : ℕ) (order : 1 ≤ N) (rowPrice : ℝ≥0)
    (rowCap : rowPrice ≤ rates.shapeJet) (slopeCap : rowPrice ≤ kernel.rowSlope)
    (i : idx) (word : Key →₀ ℤ)
    (mass : (∑ a ∈ word.support, |(word a:ℝ)|) ≤ 4)
    (level : Key → ℕ) (high : ∀ a ∈ word.support, level a ≤ levels)
    (same : ∀ a ∈ word.support, site.wavelength i a =
      (bandWidth par levels site.amplitude (level a))^2)
    (z : CriticalEmbedding.E n) (radius fee : ℝ) (rad : 0 ≤ radius) (paidFee : 1 ≤ fee)
    (domain : Set (CriticalEmbedding.E n)) (op : IsOpen domain)
    (inside : closedBall z radius ⊆ domain) (seen : closedBall z radius ⊆ site.obs i)
    (frame : CriticalEmbedding.E n → E q →L[ℝ] E (criticalDim n))
    (strength : CriticalEmbedding.E n → E q →L[ℝ] E q)
    (block : TransferBlock) (book : CorrectionSourceObservation site.atlas block N)
    (src : Key → idx) (letter : Key → StrongDual ℝ (CriticalEmbedding.E n))
    (offset : Key → ℝ) (price : ℝ≥0)
    (letterPaid : ∀ a ∈ word.support, ‖letter a‖ ≤ price)
    (active : ∀ y ∈ closedBall z radius, ∀ a ∈ word.support,
      src a ∈ site.atlas.part.fintsupport ((site.chart i).symm y))
    (germs : ∀ y ∈ closedBall z radius, ∀ a ∈ word.support,
      site.phase i a =ᶠ[𝓝 y] materialAffinePhase site.atlas site.center site.scale
        (src a) (letter a) (offset a) ∘ ((site.chart i).symm : CriticalEmbedding.E n → M))
    (smooth : ∀ a ∈ word.support, ContDiffOn ℝ ∞ (site.phase i a) domain)
    (frozen : Key → StrongDual ℝ (CriticalEmbedding.E n)) (K : ℝ) (kn : 0 ≤ K)
    (bound : ∀ a ∈ word.support, ‖frozen a‖ ≤ K) :
    let reference := site.amplitude^(blockExponent stage+2*par.β)
    let delta := materialCenterReserve site.amplitude par.detLoss fee
    let fraction := (kernel.spectralFraction j basis u rates:ℝ)
    let nominal := materialSignedReading word reference (site.wavelength i) frozen
    let row := physicalMaterialShapeRow j site.slope
      (site.G ∘ ((site.chart i).symm : CriticalEmbedding.E n → M)) frame strength z
    let tr := max 1 (block.transitionPrice:ℝ)
    (price:ℝ)*tr ≤ rates.phase → (price:ℝ)*tr^(N+1) ≤ rates.phaseJet →
    (price:ℝ)*(block.transitionPrice:ℝ)^2 ≤ kernel.hessian →
    4*K+1 ≤ kernel.angles → Real.sqrt reference ≤ delta →
    (∀ a ∈ word.support, dist (fderiv ℝ (site.phase i a) z) (frozen a) ≤ fraction*delta/4) →
    ∀ e : row.ker ≃ₗᵢ[ℝ] F,
    site.amplitude^par.detLoss ≤ fee *
      |(Matrix.det (fun k l => normedMixedStressPencil j row nominal (basis l) (e.symm (u k))))| →
    PhysicalSourceRowGeometry j site.slope
      (site.G ∘ ((site.chart i).symm : CriticalEmbedding.E n → M)) frame strength domain
      (closedBall z radius) (Real.sqrt (site.amplitude^blockExponent stage))
      (Real.sqrt (site.amplitude^blockExponent stage)) N
      rates.immersion rates.position rowPrice rates.rightInverse rates.frame rates.strength →
    MaterialGridCarrierSource (q:=q) site j basis u rates kernel N i word z radius
      (blockExponent stage+2*par.β) delta := by
  intro reference delta fraction nominal row tr first higher hessian angles fits accuracy e spectrum coarse
  have loss : 0 ≤ par.detLoss :=
    add_nonneg par.eta_pos.le (mul_nonneg (by positivity) par.beta_pos.le)
  have reserve := materialCenterReserve_spec site.positive site.small loss paidFee
  have fp : 0 < fraction := (kernel.spectralFraction j basis u rates).property
  have oneLetter : 0 ≤ fraction*delta/4 := div_nonneg (mul_nonneg fp.le reserve.1.le) (by norm_num)
  have readings := history_fine_center par positive site i word mass level high same z
    frozen kn oneLetter bound accuracy
  have center : dist (materialSignedReading word reference (site.wavelength i)
      (fun a => fderiv ℝ (site.phase i a) z)) nominal ≤ fraction*delta := by
    exact readings.2.2.trans_eq (by ring)
  have gap : 2*delta ≤ |(Matrix.det
      (fun k l => normedMixedStressPencil j row nominal (basis l) (e.symm (u k))))| := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le paidFee)
    calc
      fee*(2*delta) = site.amplitude^par.detLoss := by rw [reserve.2.2.1]; ring
      _ ≤ _ := spectrum
  exact MaterialGridCarrierSource.of_terminal_mean_geometry site j basis u rates kernel N order
    rowPrice rowCap slopeCap stage i word z radius (blockExponent stage+2*par.β) delta rad
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) par.beta_pos.le)) domain op inside seen
    frame strength block book src letter offset price letterPaid active germs smooth
    first higher hessian fits readings.1 e nominal
    ((add_le_add readings.2.1 (le_refl (1:ℝ))).trans angles) center gap coarse

/-- The source used by actual collared packets only needs one original
support witness per letter. The transition price is chosen on the fixed
atlas buffers before the site, its centers and its physical fields.
In particular no partition value is assumed nonzero on the whole ball. -/
theorem history_fine_collared_source
    (atlas : BufferedScalarAtlas idx n M) (window : idx → Set M)
    (collar : MaterialPhaseCollar atlas window) (N : ℕ) (order : 1 ≤ N) :
    ∃ T : ℝ, 1 ≤ T ∧
    ∀ (base : MixedPhysicalSite Key idx n M), base.atlas = atlas → base.window = window →
    ∀ (src : Key → idx) (letter : Key → StrongDual ℝ (CriticalEmbedding.E n))
      (offset wave : Key → ℝ),
    let site := base.withMaterialPhases (fun a =>
      (collar.affine base.center base.scale (src a) (letter a) (offset a)).phase) wave
    ∀ (par : PhysicalFeedbackParameters n stage) (positive : 0 < levels)
      (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
      (basis : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
      (u : Module.Basis (Fin n) ℝ F) (rates : MixedInverseRates) (kernel : MaterialGridKernelCosts)
      (rowPrice : ℝ≥0), rowPrice ≤ rates.shapeJet → rowPrice ≤ kernel.rowSlope →
    ∀ (i : idx) (word : Key →₀ ℤ), (∑ a ∈ word.support, |(word a:ℝ)|) ≤ 4 →
    ∀ level : Key → ℕ, (∀ a ∈ word.support, level a ≤ levels) →
      (∀ a ∈ word.support, wave a = (bandWidth par levels base.amplitude (level a))^2) →
    ∀ (z : CriticalEmbedding.E n) (radius fee : ℝ) (price : ℝ≥0),
      0 ≤ radius → 2*radius ≤ collar.radius → 1 ≤ fee →
      (∀ a ∈ word.support, ‖letter a‖ ≤ price) →
      (price:ℝ)*T ≤ rates.phase → (price:ℝ)*T^2 ≤ kernel.hessian →
      (price:ℝ)*T^(N+1) ≤ rates.phaseJet →
    let reference := site.amplitude^(blockExponent stage+2*par.β)
    let delta := materialCenterReserve site.amplitude par.detLoss fee
    let fraction := (kernel.spectralFraction j basis u rates:ℝ)
    let Z := closedBall z radius
    Real.sqrt reference ≤ delta → Z ⊆ site.obs i →
      (∀ a ∈ word.support, ∃ y ∈ Z, (site.chart i).symm y ∈ window (src a)) →
    ∀ domain : Set (CriticalEmbedding.E n), IsOpen domain → Z ⊆ domain →
      domain ⊆ (site.chart i).target →
    ∀ (frame : CriticalEmbedding.E n → E q →L[ℝ] E (criticalDim n))
      (strength : CriticalEmbedding.E n → E q →L[ℝ] E q)
      (frozen : Key → StrongDual ℝ (CriticalEmbedding.E n)) (K : ℝ),
      0 ≤ K → (∀ a ∈ word.support, ‖frozen a‖ ≤ K) → 4*K+1 ≤ kernel.angles →
    let nominal := materialSignedReading word reference wave frozen
    let row := physicalMaterialShapeRow j site.slope
      (site.G ∘ ((site.chart i).symm : CriticalEmbedding.E n → M)) frame strength z
    (∀ a ∈ word.support, dist (fderiv ℝ (site.phase i a) z) (frozen a) ≤ fraction*delta/4) →
    ∀ e : row.ker ≃ₗᵢ[ℝ] F,
      site.amplitude^par.detLoss ≤ fee *
        |(Matrix.det (fun k l => normedMixedStressPencil j row nominal (basis l) (e.symm (u k))))| →
    PhysicalSourceRowGeometry j site.slope
      (site.G ∘ ((site.chart i).symm : CriticalEmbedding.E n → M)) frame strength domain Z
      (Real.sqrt (site.amplitude^blockExponent stage)) (Real.sqrt (site.amplitude^blockExponent stage))
      N rates.immersion rates.position rowPrice rates.rightInverse rates.frame rates.strength →
    Nonempty (MaterialGridCarrierSource (q:=q) site j basis u rates kernel N i word z radius
      (blockExponent stage+2*par.β) delta) := by
  obtain ⟨T,one,table⟩ := collar.exists_word_phase_tables (κ:=Key) N order
  refine ⟨T,one,?_⟩
  intro base atlasEq windowEq
  subst atlas
  subst window
  intro src letter offset wave site par positive j basis u rates kernel rowPrice rowCap slopeCap
    i word mass level high same z radius fee price rad diameter paidFee letterPaid first hessian higher
    reference delta fraction Z fits seen witnesses domain op inside inChart frame strength frozen K
    kn bound angles nominal row accuracy e spectrum coarse
  have loss : 0 ≤ par.detLoss :=
    add_nonneg par.eta_pos.le (mul_nonneg (by positivity) par.beta_pos.le)
  have reserve := materialCenterReserve_spec site.positive site.small loss paidFee
  have small : Real.sqrt reference ≤ 1 := fits.trans reserve.2.1
  have atCenter : z ∈ Z := mem_closedBall_self rad
  have phases := table base.center base.scale base.smallScale i word z radius diameter seen
    src letter offset price letterPaid (fun a ha => by
      obtain ⟨y,hy,hit⟩ := witnesses a ha
      exact ⟨y,hy,seen hy,hit⟩)
    (Real.sqrt reference) delta (Real.sqrt_nonneg _) small fits
  have smooth (a : Key) : ContDiffOn ℝ ∞ (site.phase i a) domain :=
    ((collar.affine base.center base.scale (src a) (letter a) (offset a)).smooth.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas
        (nativeChart_mem_maximalAtlas (base.atlas.smoothChart i) _ _))).contDiffOn.mono inChart
  have fp : 0 < fraction := (kernel.spectralFraction j basis u rates).property
  have en : 0 ≤ fraction*delta/4 := div_nonneg (mul_nonneg fp.le reserve.1.le) (by norm_num)
  have readings := history_fine_center par positive site i word mass level high same z
    frozen kn en bound accuracy
  have carrier := materialGridCenterCarrier_eq site i word (blockExponent stage+2*par.β) z
    readings.1 (fun a _ => ((smooth a).contDiffAt (op.mem_nhds (inside atCenter))).of_le (by simp))
  have band : blockExponent stage ≤ blockExponent stage+2*par.β :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) par.beta_pos.le)
  have width : Real.sqrt reference ≤ Real.sqrt (site.amplitude^blockExponent stage) :=
    Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge site.positive site.small band)
  obtain ⟨slope,geometry⟩ := coarse.at_selected_width order
    (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
    (Real.sqrt_nonneg _) width fits rowCap
  have gap : 2*delta ≤ |(Matrix.det
      (fun k l => normedMixedStressPencil j row nominal (basis l) (e.symm (u k))))| := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le paidFee)
    calc
      fee*(2*delta) = site.amplitude^par.detLoss := by rw [reserve.2.2.1]; ring
      _ ≤ _ := spectrum
  refine ⟨⟨domain,op,inside,frame,strength,e,nominal,
    (add_le_add readings.2.1 (le_refl (1:ℝ))).trans angles,?_,?_,readings.1,
    fun a _ => smooth a,
    fun y hy a ha => (phases y hy a ha).2.1.trans first,
    fun y hy a ha => (phases y hy a ha).2.2.1.trans hessian,?_,
    fun y hy => (slope y hy).trans (show (rowPrice:ℝ) ≤ kernel.rowSlope from slopeCap),geometry⟩⟩
  · rw [carrier]
    change dist (Complex.ofRealCLM.comp (materialSignedReading word reference wave
      (fun a => fderiv ℝ (site.phase i a) z))) (Complex.ofRealCLM.comp nominal) ≤ fraction*delta
    exact (fine_complex_dist _ _).trans (readings.2.2.trans_eq (by ring))
  · rw [materialGridCenterMatrix_eq_intrinsic]
    exact gap
  · intro k hk kN y hy a ha
    exact ((phases y hy a ha).2.2.2 k hk kN).trans
      (mul_le_mul_of_nonneg_right higher reserve.1.le)

/-- Consume the actual purchased observer geometry at the fine width.
The normal-row supplier works at its original local width and pays
`ell / v ≤ delta / 2`; no coarse geometry with equal width and
row margin is requested. All other data and the early phase tariff
are the same as in the collared constructor above. -/
theorem history_fine_collared_material_source
    (atlas : BufferedScalarAtlas idx n M) (window : idx → Set M)
    (collar : MaterialPhaseCollar atlas window) (N : ℕ) (order : 1 ≤ N) :
    ∃ T : ℝ, 1 ≤ T ∧
    ∀ (base : MixedPhysicalSite Key idx n M), base.atlas = atlas → base.window = window →
    ∀ (src : Key → idx) (letter : Key → StrongDual ℝ (CriticalEmbedding.E n))
      (offset wave : Key → ℝ),
    let site := base.withMaterialPhases (fun a =>
      (collar.affine base.center base.scale (src a) (letter a) (offset a)).phase) wave
    ∀ (par : PhysicalFeedbackParameters n stage) (positive : 0 < levels)
      (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
      (basis : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
      (u : Module.Basis (Fin n) ℝ F) (rates : MixedInverseRates) (kernel : MaterialGridKernelCosts),
    ∀ (i : idx) (word : Key →₀ ℤ), (∑ a ∈ word.support, |(word a:ℝ)|) ≤ 4 →
    ∀ level : Key → ℕ, (∀ a ∈ word.support, level a ≤ levels) →
      (∀ a ∈ word.support, wave a = (bandWidth par levels base.amplitude (level a))^2) →
    ∀ (z : CriticalEmbedding.E n) (radius fee : ℝ) (price : ℝ≥0),
      0 ≤ radius → 2*radius ≤ collar.radius → 1 ≤ fee →
      (∀ a ∈ word.support, ‖letter a‖ ≤ price) →
      (price:ℝ)*T ≤ rates.phase → (price:ℝ)*T^2 ≤ kernel.hessian →
      (price:ℝ)*T^(N+1) ≤ rates.phaseJet →
    let reference := site.amplitude^(blockExponent stage+2*par.β)
    let delta := materialCenterReserve site.amplitude par.detLoss fee
    let fraction := (kernel.spectralFraction j basis u rates:ℝ)
    let Z := closedBall z radius
    Real.sqrt reference ≤ delta → Z ⊆ site.obs i →
      (∀ a ∈ word.support, ∃ y ∈ Z, (site.chart i).symm y ∈ window (src a)) →
    ∀ domain : Set (CriticalEmbedding.E n), IsOpen domain → Z ⊆ domain →
      domain ⊆ (site.chart i).target →
    ∀ (frame : CriticalEmbedding.E n → E q →L[ℝ] E (criticalDim n))
      (strength : CriticalEmbedding.E n → E q →L[ℝ] E q)
      (frozen : Key → StrongDual ℝ (CriticalEmbedding.E n)) (K : ℝ),
      0 ≤ K → (∀ a ∈ word.support, ‖frozen a‖ ≤ K) → 4*K+1 ≤ kernel.angles →
    let nominal := materialSignedReading word reference wave frozen
    let row := physicalMaterialShapeRow j site.slope
      (site.G ∘ ((site.chart i).symm : CriticalEmbedding.E n → M)) frame strength z
    (∀ a ∈ word.support, dist (fderiv ℝ (site.phase i a) z) (frozen a) ≤ fraction*delta/4) →
    ∀ e : row.ker ≃ₗᵢ[ℝ] F,
      site.amplitude^par.detLoss ≤ fee *
        |(Matrix.det (fun k l => normedMixedStressPencil j row nominal (basis l) (e.symm (u k))))| →
    (∀ y ∈ Z, (∑ a : Fin q, ‖iteratedFDeriv ℝ 1
      (CriticalEmbedding.NewBatch09.normalizedNormalShapeRow site.slope
        (site.G ∘ ((site.chart i).symm : CriticalEmbedding.E n → M))
        (physicalShapeColumns frame strength a)) y‖) ≤ kernel.rowSlope) →
    PhysicalSourceRowGeometry j site.slope
      (site.G ∘ ((site.chart i).symm : CriticalEmbedding.E n → M)) frame strength domain Z
      (Real.sqrt reference) (delta/2)
      N rates.immersion rates.position (2*(rates.shapeJet:ℝ))
      rates.rightInverse rates.frame rates.strength →
    Nonempty (MaterialGridCarrierSource (q:=q) site j basis u rates kernel N i word z radius
      (blockExponent stage+2*par.β) delta) := by
  obtain ⟨T,one,table⟩ := collar.exists_word_phase_tables (κ:=Key) N order
  refine ⟨T,one,?_⟩
  intro base atlasEq windowEq
  subst atlas
  subst window
  intro src letter offset wave site par positive j basis u rates kernel
    i word mass level high same z radius fee price rad diameter paidFee letterPaid first hessian higher
    reference delta fraction Z fits seen witnesses domain op inside inChart frame strength frozen K
    kn bound angles nominal row accuracy e spectrum rowSlope geometry
  have loss : 0 ≤ par.detLoss :=
    add_nonneg par.eta_pos.le (mul_nonneg (by positivity) par.beta_pos.le)
  have reserve := materialCenterReserve_spec site.positive site.small loss paidFee
  have small : Real.sqrt reference ≤ 1 := fits.trans reserve.2.1
  have atCenter : z ∈ Z := mem_closedBall_self rad
  have phases := table base.center base.scale base.smallScale i word z radius diameter seen
    src letter offset price letterPaid (fun a ha => by
      obtain ⟨y,hy,hit⟩ := witnesses a ha
      exact ⟨y,hy,seen hy,hit⟩)
    (Real.sqrt reference) delta (Real.sqrt_nonneg _) small fits
  have smooth (a : Key) : ContDiffOn ℝ ∞ (site.phase i a) domain :=
    ((collar.affine base.center base.scale (src a) (letter a) (offset a)).smooth.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas
        (nativeChart_mem_maximalAtlas (base.atlas.smoothChart i) _ _))).contDiffOn.mono inChart
  have fp : 0 < fraction := (kernel.spectralFraction j basis u rates).property
  have en : 0 ≤ fraction*delta/4 := div_nonneg (mul_nonneg fp.le reserve.1.le) (by norm_num)
  have readings := history_fine_center par positive site i word mass level high same z
    frozen kn en bound accuracy
  have carrier := materialGridCenterCarrier_eq site i word (blockExponent stage+2*par.β) z
    readings.1 (fun a _ => ((smooth a).contDiffAt (op.mem_nhds (inside atCenter))).of_le (by simp))
  have gap : 2*delta ≤ |(Matrix.det
      (fun k l => normedMixedStressPencil j row nominal (basis l) (e.symm (u k))))| := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le paidFee)
    calc
      fee*(2*delta) = site.amplitude^par.detLoss := by rw [reserve.2.2.1]; ring
      _ ≤ _ := spectrum
  refine ⟨⟨domain,op,inside,frame,strength,e,nominal,
    (add_le_add readings.2.1 (le_refl (1:ℝ))).trans angles,?_,?_,readings.1,
    fun a _ => smooth a,
    fun y hy a ha => (phases y hy a ha).2.1.trans first,
    fun y hy a ha => (phases y hy a ha).2.2.1.trans hessian,?_,
    rowSlope,geometry⟩⟩
  · rw [carrier]
    change dist (Complex.ofRealCLM.comp (materialSignedReading word reference wave
      (fun a => fderiv ℝ (site.phase i a) z))) (Complex.ofRealCLM.comp nominal) ≤ fraction*delta
    exact (fine_complex_dist _ _).trans (readings.2.2.trans_eq (by ring))
  · rw [materialGridCenterMatrix_eq_intrinsic]
    exact gap
  · intro k hk kN y hy a ha
    exact ((phases y hy a ha).2.2.2 k hk kN).trans
      (mul_le_mul_of_nonneg_right higher reserve.1.le)

#print axioms history_fine_center
#print axioms history_fine_source
#print axioms history_fine_collared_source
#print axioms history_fine_collared_material_source
end CriticalEmbedding.Feedback.PhysicalBand
