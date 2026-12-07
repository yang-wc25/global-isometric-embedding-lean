import CriticalEmbedding.Convergence.PhysicalMaterialGridGeometry
import CriticalEmbedding.Endpoint.SignedSheetAssembly

/-!
# Signed coefficient readings at the actual center of a selected word

Use the same physical row, kernel basis, observing chart and primary phases
in the sampling determinant and in the integer carrier. Passing from the
coarse wavelength used to read a signed sum to its actual fastest wavelength
costs the nth power of their ratio. This is the spatial-dimensional term in
the feedback exponent. The observer norm is estimated after this change of
units, so its bound uses just the four original letters and their first jets.
-/

noncomputable section
open Set Filter Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers NewBatch09 CriticalEmbedding.Phase1 Smoothing
open Coefficients Coefficients.Continuation Incidence
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {κ ι S F M : Type*} {n q : ℕ}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Q" => E q
local notation "Row" => κ →₀ ℤ
local notation "Site" => MixedPhysicalSite κ ι n M

section SignedReading
variable [DecidableEq κ] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The entire signed sum in units of v, on exactly the given support. -/
def materialSignedReading (l : Row) (v : ℝ) (λ₀ : κ → ℝ) (d : κ → V) : V :=
  ∑ k ∈ l.support, ((l k:ℝ)*(v/λ₀ k)) • d k

theorem materialSignedReading_congr (l : Row) (v : ℝ) (λ₀ : κ → ℝ) (d d' : κ → V)
    (eq : ∀ k ∈ l.support, d k = d' k) :
    materialSignedReading l v λ₀ d = materialSignedReading l v λ₀ d' :=
  Finset.sum_congr rfl fun k hk ↦ congrArg (fun u : V ↦ ((l k:ℝ)*(v/λ₀ k)) • u) (eq k hk)

theorem materialSignedReading_change_units (l : Row) {v : ℝ} (hv : v ≠ 0) (w : ℝ)
    (λ₀ : κ → ℝ) (d : κ → V) :
    materialSignedReading l w λ₀ d = (w/v) • materialSignedReading l v λ₀ d := by
  unfold materialSignedReading
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [smul_smul]
  congr 1
  by_cases hl : λ₀ k = 0
  · simp [hl]
  · field_simp [hv,hl] <;> ring

/-- All wavelength ratios are at most one at the fastest active scale. -/
theorem materialSignedReading_norm (l : Row) (w : ℝ) (hw : 0 < w) (λ₀ : κ → ℝ)
    (d : κ → V) {K : ℝ} (nonneg : 0 ≤ K) (bound : ∀ k ∈ l.support, ‖d k‖ ≤ K)
    (fast : ∀ k ∈ l.support, w ≤ λ₀ k) (mass : (∑ k ∈ l.support, |(l k:ℝ)|) ≤ 4) :
    ‖materialSignedReading l w λ₀ d‖ ≤ 4*K := by
  calc
    _ ≤ ∑ k ∈ l.support, ‖((l k:ℝ)*(w/λ₀ k)) • d k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ l.support, |(l k:ℝ)|*K := by
      apply Finset.sum_le_sum
      intro k hk
      have pos := hw.trans_le (fast k hk)
      have ratio : w/λ₀ k ≤ 1 := (div_le_one pos).mpr (fast k hk)
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (div_pos hw pos),mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact ((mul_le_mul_of_nonneg_right ratio (norm_nonneg _)).trans_eq (one_mul _)).trans (bound k hk)
    _ = (∑ k ∈ l.support, |(l k:ℝ)|)*K := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right mass nonneg

theorem materialSignedReading_dist (l : Row) (w : ℝ) (hw : 0 < w)
    (λ₀ : κ → ℝ) (d d' : κ → V) {ε : ℝ} (eps : 0 ≤ ε)
    (accuracy : ∀ k ∈ l.support, dist (d k) (d' k) ≤ ε)
    (fast : ∀ k ∈ l.support, w ≤ λ₀ k) (mass : (∑ k ∈ l.support, |(l k:ℝ)|) ≤ 4) :
    dist (materialSignedReading l w λ₀ d) (materialSignedReading l w λ₀ d') ≤ 4*ε := by
  have same : materialSignedReading l w λ₀ (fun k ↦ d k-d' k) =
      materialSignedReading l w λ₀ d-materialSignedReading l w λ₀ d' := by
    simp only [materialSignedReading,smul_sub,Finset.sum_sub_distrib]
  rw [dist_eq_norm,← same]
  exact materialSignedReading_norm l w hw λ₀ _ eps (fun k hk ↦ by
    simpa only [dist_eq_norm] using accuracy k hk) fast mass

end SignedReading

section Centers
variable [DecidableEq κ]

/-- The extended material function is read at the original ray of each
letter. An additive constant and every later extension disappear under the
first derivative, even when the source chart differs from the receiver. -/
theorem materialAffinePhase_center_reading (A : BufferedScalarAtlas ι n M) (c : ι → X)
    (s : {v : ℝ // 0 < v}) (i a : ι) (ξ : StrongDual ℝ X) (offset : ℝ) (z : X)
    (hz : z ∈ (A.nativeCharts c s i).target)
    (hit : (A.nativeCharts c s i).symm z ∈ (A.nativeCharts c s a).source) :
    let ob := A.nativeCharts c s i
    let tr := (A.nativeCharts c s a : M → X) ∘ (ob.symm : X → M)
    fderiv ℝ (materialAffinePhase A c s a ξ offset ∘ (ob.symm : X → M)) z =
      ξ.comp (fderiv ℝ tr z) := by
  intro ob tr
  have reg : ContDiffAt ℝ ∞ tr z :=
    (maximalTransition_contDiffOn (nativeChart_mem_maximalAtlas (A.smoothChart a) (c a) s)
      (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s)).contDiffAt
      ((ob.isOpen_inter_preimage_symm (A.nativeCharts c s a).open_source).mem_nhds ⟨hz,hit⟩)
  have deriv := ξ.hasFDerivAt.comp z (reg.differentiableAt (by simp)).hasFDerivAt
  exact (deriv.add_const offset).fderiv

theorem materialInteger_center_from_chart_readings (L : Site) (i : ι) (l : Row) (z : X) (x : ℝ)
    (src : κ → ι) (letter : κ → StrongDual ℝ X) (offset : κ → ℝ)
    (hz : z ∈ (L.chart i).target) (hit : ∀ k ∈ l.support, (L.chart i).symm z ∈ (L.chart (src k)).source)
    (germ : ∀ k ∈ l.support, L.phase i k =ᶠ[𝓝 z]
      materialAffinePhase L.atlas L.center L.scale (src k) (letter k) (offset k) ∘ ((L.chart i).symm : X → M))
    (fast : ∀ k ∈ l.support, L.amplitude^x ≤ L.wavelength i k)
    (reg : ∀ k ∈ l.support, ContDiffAt ℝ 2 (L.phase i k) z) :
    let d := fun k ↦ (letter k).comp (fderiv ℝ ((L.chart (src k) : M → X) ∘ ((L.chart i).symm : X → M)) z)
    materialGridCenterCarrier L i l x z = Complex.ofRealCLM.comp (materialSignedReading l
      (L.amplitude^x) (L.wavelength i) d) := by
  intro d
  rw [materialGridCenterCarrier_eq L i l x z fast reg]
  apply congrArg (fun u : StrongDual ℝ X ↦ Complex.ofRealCLM.comp u)
  apply materialSignedReading_congr
  intro k hk
  exact (germ k hk).fderiv_eq.trans (materialAffinePhase_center_reading L.atlas L.center L.scale i (src k)
    (letter k) (offset k) z hz (hit k hk))

end Centers

section Coefficients
variable [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {T : Type*} [AddCommGroup T] [Module ℝ T]

variable (j : S ≃ₗ[ℝ] SymmetricSquare X) (basis : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
  (u : Module.Basis (Fin n) ℝ F) (B : S →L[ℝ] Q) (e : B.ker ≃ₗᵢ[ℝ] F)
  {H : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
  {P : PencilStressCoordinates n →ₗ[ℝ] T}

/-- Coefficients of the originally installed mixed form, in the same
ordered kernel and cotangent columns as the geometric word. -/
def materialCenterCoefficientMatrix (rows : InstalledPencilRows j B basis H P)
    (angle : StrongDual ℝ X) : Matrix (Fin n) (Fin n) ℝ :=
  fun k l ↦ pencilStressReading basis (rows.source (e.symm (u k)).val) angle (basis l)

theorem materialGridCenterMatrix_eq_measured (rows : InstalledPencilRows j B basis H P)
    (angle : StrongDual ℝ X) :
    materialGridCenterMatrix j basis u B e angle =
      materialCenterCoefficientMatrix j basis u B e rows angle := by
  rw [materialGridCenterMatrix_eq_intrinsic]
  ext k l
  exact rows.read (e.symm (u k)) angle (basis l)

theorem materialCenterCoefficientMatrix_smul (rows : InstalledPencilRows j B basis H P)
    (t : ℝ) (angle : StrongDual ℝ X) :
    materialCenterCoefficientMatrix j basis u B e rows (t • angle) =
      t • materialCenterCoefficientMatrix j basis u B e rows angle := by
  ext k l
  change pencilStressReading basis _ (t • angle) (basis l) =
    t* (pencilStressReading basis _ angle (basis l))
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]

theorem materialGridCenterMatrix_signed_det [DecidableEq κ] (rows : InstalledPencilRows j B basis H P)
    (l : Row) {v : ℝ} (hv : 0 < v) (w : ℝ) (λ₀ : κ → ℝ) (d : κ → StrongDual ℝ X) :
    (materialGridCenterMatrix j basis u B e (materialSignedReading l w λ₀ d)).det =
      (w/v)^n * (materialCenterCoefficientMatrix j basis u B e rows (materialSignedReading l v λ₀ d)).det := by
  rw [materialGridCenterMatrix_eq_measured j basis u B e rows,
    materialSignedReading_change_units l hv.ne' w,
    materialCenterCoefficientMatrix_smul,Matrix.det_smul,Fintype.card_fin]

end Coefficients

/-- A finite prescribed sampling fee at the coarse reference scale has
the same fee at the feedback exponent after scaling the determinant.
Its number of rows is the native spatial dimension. -/
theorem material_feedback_det_scale {r n : ℕ} (P : PhysicalFeedbackParameters n r)
    {h C d₀ d : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hC : 0 ≤ C)
    {x : ℝ} (band : x = blockExponent r ∨ x = blockExponent r+2*P.β)
    (raw : h^P.η ≤ C*|d₀|)
    (same : d = (h^x/h^(blockExponent r))^n*d₀) :
    h^P.detLoss ≤ C*|d| := by
  let a := blockExponent r
  let t := h^x/h^a
  have ht : 0 < t := div_pos (Real.rpow_pos_of_pos hh _) (Real.rpow_pos_of_pos hh _)
  have beta : h^(2*P.β) ≤ t := by
    dsimp only [t,a]
    rcases band with old | fine
    · rw [old,div_self (Real.rpow_pos_of_pos hh _).ne']
      exact Real.rpow_le_one hh.le h1 (by linarith only [P.beta_pos])
    · rw [fine,← Real.rpow_sub hh]
      exact le_of_eq (congrArg (fun z : ℝ ↦ h^z) (by ring))
  have source : h^P.detLoss = (h^(2*P.β))^n*h^P.η := by
    rw [← Real.rpow_mul_natCast hh.le,← Real.rpow_add hh]
    apply congrArg (fun z : ℝ ↦ h^z)
    dsimp [PhysicalFeedbackParameters.detLoss]
    ring
  have power := pow_le_pow_left₀ (Real.rpow_nonneg hh.le _) beta n
  rw [source,same,abs_mul,abs_of_nonneg (pow_nonneg ht.le n)]
  calc
    _ ≤ t^n*(C*|d₀|) := mul_le_mul power raw (Real.rpow_nonneg hh.le _) (pow_nonneg ht.le _)
    _ = _ := by dsimp only [t,a]; ring

/-- Reserve for the nominal test at the center. The two subsequent
halvings, first for the buffer around that center and then for the raw
word, have separate scalar prices. -/
def materialCenterReserve (h exponent fee : ℝ) : ℝ := h^exponent/(2*fee)

theorem materialCenterReserve_spec {h exponent fee : ℝ} (hh : 0 < h) (h1 : h ≤ 1)
    (he : 0 ≤ exponent) (hfee : 1 ≤ fee) :
    let Δ := materialCenterReserve h exponent fee
    0 < Δ ∧ Δ ≤ 1 ∧ h^exponent = (2*fee)*Δ ∧ h^exponent = (4*fee)*(Δ/2) := by
  intro Δ
  have hf := zero_lt_one.trans_le hfee
  have hp := Real.rpow_pos_of_pos hh exponent
  have hs := Real.rpow_le_one hh.le h1 he
  have pay : h^exponent = (2*fee)*Δ := by
    change _ = (2*fee)*(h^exponent/(2*fee))
    field_simp [hf.ne']
  refine ⟨div_pos hp (by positivity),?_,pay,?_⟩
  · apply (div_le_one (by positivity : 0 < 2*fee)).mpr
    linarith
  · calc
      _ = (2*fee)*Δ := pay
      _ = _ := by ring

section Material
variable [DecidableEq κ] [Fintype ι] [DecidableEq ι] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {T : Type*} [AddCommGroup T] [Module ℝ T]
  {H : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
  {P : PencilStressCoordinates n →ₗ[ℝ] T}

private theorem material_complex_angle_norm (ξ : StrongDual ℝ X) :
    ‖Complex.ofRealCLM.comp ξ‖ ≤ ‖ξ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  simpa only [ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,Complex.norm_real,Real.norm_eq_abs]
    using ξ.le_opNorm z

/-- Produce the integer-center hypotheses from the measured matrix of the
same installed rows. The four changes of scale are visible: the angular
reading uses the true fastest band, the Gaussian sampling fee reads the
coarse band, the center buys two copies of Δ, and the word retains Δ/2.
Per-letter center discrepancies, when present, are measured in the observing
coordinates before summing. -/
theorem material_selected_center_from_measured_rows
    (L : Site) (i : ι) (label : Row) (z : X) {r : ℕ} (params : PhysicalFeedbackParameters n r)
    (x : ℝ) (band : x = blockExponent r ∨ x = blockExponent r+2*params.β)
    (mass : (∑ k ∈ label.support, |(label k:ℝ)|) ≤ 4)
    (fast : ∀ k ∈ label.support, L.amplitude^x ≤ L.wavelength i k)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (basis : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (u : Module.Basis (Fin n) ℝ F) (B : S →L[ℝ] Q) (e : B.ker ≃ₗᵢ[ℝ] F)
    (rows : InstalledPencilRows j B basis H P) (d : κ → StrongDual ℝ X)
    (K ε fee : ℝ) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hfee : 1 ≤ fee)
    (bound : ∀ k ∈ label.support, ‖d k‖ ≤ K)
    (error : ∀ k ∈ label.support, dist (fderiv ℝ (L.phase i k) z) (d k) ≤ ε)
    (sample : L.amplitude^params.η ≤ fee*|(materialCenterCoefficientMatrix j basis u B e rows
      (materialSignedReading label (L.amplitude^(blockExponent r)) (L.wavelength i) d)).det|) :
    let Δ := materialCenterReserve L.amplitude params.detLoss fee
    let ξ₀ := materialSignedReading label (L.amplitude^x) (L.wavelength i) d
    let ξ := materialSignedReading label (L.amplitude^x) (L.wavelength i) (fun k ↦ fderiv ℝ (L.phase i k) z)
    0 < Δ ∧ Δ ≤ 1 ∧ L.amplitude^params.detLoss = (4*fee)*(Δ/2) ∧
      ‖Complex.ofRealCLM.comp ξ₀‖ ≤ 4*K ∧ dist ξ ξ₀ ≤ 4*ε ∧
      2*Δ ≤ |(Matrix.det (fun k l ↦ normedMixedStressPencil j B ξ₀ (basis l) (e.symm (u k))))| := by
  intro Δ ξ₀ ξ
  have loss : 0 ≤ params.detLoss := add_nonneg params.eta_pos.le (mul_nonneg (by positivity) params.beta_pos.le)
  have cost := materialCenterReserve_spec L.positive L.small loss hfee
  have positive := Real.rpow_pos_of_pos L.positive x
  have coarse := Real.rpow_pos_of_pos L.positive (blockExponent r)
  have transfer := materialGridCenterMatrix_signed_det j basis u B e rows label coarse
    (L.amplitude^x) (L.wavelength i) d
  have paid := material_feedback_det_scale params L.positive L.small (zero_le_one.trans hfee) band sample transfer
  have hf := zero_lt_one.trans_le hfee
  refine ⟨cost.1,cost.2.1,cost.2.2.2,
    (material_complex_angle_norm ξ₀).trans (materialSignedReading_norm label _ positive _ d hK bound fast mass),
    materialSignedReading_dist label _ positive _ _ d hε error fast mass,?_⟩
  rw [← materialGridCenterMatrix_eq_intrinsic j basis u B e ξ₀]
  calc
    2*Δ = L.amplitude^params.detLoss/fee := by
      apply (eq_div_iff hf.ne').mpr
      rw [cost.2.2.1]
      ring
    _ ≤ _ := (div_le_iff₀ hf).mpr (paid.trans_eq (mul_comm _ _))

/-- Actual affine letters read the original source covectors through the
derivative of the true chart transition at the selected center. Taking these
readings as the sampling columns removes the center-error input entirely. -/
def MaterialGridCarrierSource.of_measured_center (L : Site)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (basis : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (u : Module.Basis (Fin n) ℝ F) (R : MixedInverseRates) (C : MaterialGridKernelCosts) (N : ℕ) (N₁ : 1 ≤ N)
    {block : ℕ} (params : PhysicalFeedbackParameters n block) (i : ι) (label : Row) (o : X)
    (r exponent fee : ℝ) (hr : 0 ≤ r) (hfee : 1 ≤ fee)
    (band : exponent = blockExponent block ∨ exponent = blockExponent block+2*params.β)
    (mass : (∑ k ∈ label.support, |(label k:ℝ)|) ≤ 4)
    (domain : Set X) (op : IsOpen domain) (inside : closedBall o r ⊆ domain) (seen : closedBall o r ⊆ L.obs i)
    (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q) (blockData : TransferBlock)
    (book : CorrectionSourceObservation L.atlas blockData N)
    (src : κ → ι) (letter : κ → StrongDual ℝ X) (offset : κ → ℝ) (price : ℝ≥0)
    (letterPaid : ∀ k ∈ label.support, ‖letter k‖ ≤ price)
    (active : ∀ z ∈ closedBall o r, ∀ k ∈ label.support, src k ∈ L.atlas.part.fintsupport ((L.chart i).symm z))
    (germs : ∀ z ∈ closedBall o r, ∀ k ∈ label.support, L.phase i k =ᶠ[𝓝 z]
      materialAffinePhase L.atlas L.center L.scale (src k) (letter k) (offset k) ∘ ((L.chart i).symm : X → M))
    (smooth : ∀ k ∈ label.support, ContDiffOn ℝ ∞ (L.phase i k) domain) :
    let t := max 1 (blockData.transitionPrice:ℝ)
    let w := L.amplitude^exponent
    let ell := Real.sqrt w
    let Δ := materialCenterReserve L.amplitude params.detLoss fee
    let map := L.G ∘ ((L.chart i).symm : X → M)
    let row := physicalMaterialShapeRow j L.slope map frame strength o
    let d := fun k ↦ (letter k).comp (fderiv ℝ ((L.chart (src k) : M → X) ∘ ((L.chart i).symm : X → M)) o)
    (price:ℝ)*t ≤ R.phase → (price:ℝ)*t^(N+1) ≤ R.phaseJet → (price:ℝ)*(blockData.transitionPrice:ℝ)^2 ≤ C.hessian →
    4*(R.phase:ℝ)+1 ≤ C.angles → ell ≤ 1 → ell ≤ Δ → (∀ k ∈ label.support, w ≤ L.wavelength i k) →
    ∀ (e : row.ker ≃ₗᵢ[ℝ] F) (rows : InstalledPencilRows j row basis H P),
    L.amplitude^params.η ≤ fee*|(materialCenterCoefficientMatrix j basis u row e rows
      (materialSignedReading label (L.amplitude^(blockExponent block)) (L.wavelength i) d)).det| →
    (∀ z ∈ closedBall o r, (∑ l : Fin q, ‖iteratedFDeriv ℝ 1
      (normalizedNormalShapeRow L.slope map (physicalShapeColumns frame strength l)) z‖) ≤ C.rowSlope) →
    PhysicalSourceRowGeometry j L.slope map frame strength domain (closedBall o r) ell (Δ/2) N
      R.immersion R.position (2*(R.shapeJet:ℝ)) R.rightInverse R.frame R.strength →
    MaterialGridCarrierSource L j basis u R C N i label o r exponent Δ := by
  intro t w ell Δ map row d p₀ p₁ p₂ angles one fits fast e rows sample slope source
  let G := TransferAtlas.ofBufferedScalarAtlas L.atlas L.center L.scale L.smallScale
  have ho : o ∈ closedBall o r := mem_closedBall_self hr
  have obs := seen ho
  have hz : o ∈ (L.chart i).target := (G.regular i).2.2 obs
  have eq (k : κ) (hk : k ∈ label.support) : fderiv ℝ (L.phase i k) o = d k := by
    have hit : (L.chart i).symm o ∈ (L.chart (src k)).source :=
      G.subordinate (src k) ((G.part.mem_fintsupport_iff _ _).mp (active o ho k hk))
    exact (germs o ho k hk).fderiv_eq.trans (materialAffinePhase_center_reading L.atlas L.center L.scale
      i (src k) (letter k) (offset k) o hz hit)
  have prices := materialWord_affine_phase_prices L blockData N book i label (closedBall o r) seen src letter offset
    price price.2 letterPaid active germs (Real.sqrt_nonneg w) one fits
  have result := material_selected_center_from_measured_rows L i label o params exponent band mass fast j basis u row e
    rows d R.phase 0 fee R.phase.2 le_rfl hfee
    (fun k hk ↦ by rw [← eq k hk]; exact (prices.1 o ho k hk).trans p₀)
    (fun k hk ↦ by rw [eq k hk,dist_self]) sample
  let ξ₀ := materialSignedReading label w (L.wavelength i) d
  exact MaterialGridCarrierSource.of_material_center L j basis u R C N N₁ i label o r exponent Δ hr
    domain op inside seen frame strength blockData book src letter offset price letterPaid active germs smooth
    p₀ p₁ p₂ one fits fast e ξ₀ ((add_le_add result.2.2.2.1 (le_refl 1)).trans angles)
    (result.2.2.2.2.1.trans (by rw [mul_zero]; exact mul_nonneg (C.spectralFraction j basis u R).2.le result.1.le))
    result.2.2.2.2.2 slope source

end Material
end CriticalEmbedding.Convergence
end
