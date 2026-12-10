import CriticalEmbedding.Convergence.PhysicalMaterialGridGeometry
import CriticalEmbedding.Endpoint.SignedSheetAssembly
import CriticalEmbedding.NewBatch01.Continuation.PhysicalPencil
import CriticalEmbedding.NewBatch01.ActualHosts.Projective
import CriticalEmbedding.NewBatch07.Sublevel.CoefficientSublevel
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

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

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {κ «ι» S F M : Type*} {n q : ℕ}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Q" => E q
local notation "Row" => κ →₀ ℤ
local notation "Site" => MixedPhysicalSite κ «ι» n M

section SignedReading
variable [DecidableEq κ] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The entire signed sum in units of v, on exactly the given support. -/
def materialSignedReading (l : Row) (v : ℝ) («λ₀» : κ → ℝ) (d : κ → V) : V :=
  ∑ k ∈ l.support, ((l k:ℝ)*(v/«λ₀» k)) • d k

theorem materialSignedReading_congr (l : Row) (v : ℝ) («λ₀» : κ → ℝ) (d d' : κ → V)
    (eq : ∀ k ∈ l.support, d k = d' k) :
    materialSignedReading l v «λ₀» d = materialSignedReading l v «λ₀» d' :=
  Finset.sum_congr rfl fun k hk ↦ congrArg (fun u : V ↦ ((l k:ℝ)*(v/«λ₀» k)) • u) (eq k hk)

theorem materialSignedReading_change_units (l : Row) {v : ℝ} (hv : v ≠ 0) (w : ℝ)
    («λ₀» : κ → ℝ) (d : κ → V) :
    materialSignedReading l w «λ₀» d = (w/v) • materialSignedReading l v «λ₀» d := by
  unfold materialSignedReading
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [smul_smul]
  congr 1
  by_cases hl : «λ₀» k = 0
  · simp [hl]
  · field_simp [hv,hl] <;> ring

/-- All wavelength ratios are at most one at the fastest active scale. -/
theorem materialSignedReading_norm (l : Row) (w : ℝ) (hw : 0 < w) («λ₀» : κ → ℝ)
    (d : κ → V) {K : ℝ} (nonneg : 0 ≤ K) (bound : ∀ k ∈ l.support, ‖d k‖ ≤ K)
    (fast : ∀ k ∈ l.support, w ≤ «λ₀» k) (mass : (∑ k ∈ l.support, |(l k:ℝ)|) ≤ 4) :
    ‖materialSignedReading l w «λ₀» d‖ ≤ 4*K := by
  calc
    _ ≤ ∑ k ∈ l.support, ‖((l k:ℝ)*(w/«λ₀» k)) • d k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ l.support, |(l k:ℝ)| * K := by
      apply Finset.sum_le_sum
      intro k hk
      have pos := hw.trans_le (fast k hk)
      have ratio : w/«λ₀» k ≤ 1 := (div_le_one pos).mpr (fast k hk)
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (div_pos hw pos),mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact ((mul_le_mul_of_nonneg_right ratio (norm_nonneg _)).trans_eq (one_mul _)).trans (bound k hk)
    _ = (∑ k ∈ l.support, |(l k:ℝ)|)*K := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right mass nonneg

theorem materialSignedReading_dist (l : Row) (w : ℝ) (hw : 0 < w)
    («λ₀» : κ → ℝ) (d d' : κ → V) {ε : ℝ} (eps : 0 ≤ ε)
    (accuracy : ∀ k ∈ l.support, dist (d k) (d' k) ≤ ε)
    (fast : ∀ k ∈ l.support, w ≤ «λ₀» k) (mass : (∑ k ∈ l.support, |(l k:ℝ)|) ≤ 4) :
    dist (materialSignedReading l w «λ₀» d) (materialSignedReading l w «λ₀» d') ≤ 4*ε := by
  have same : materialSignedReading l w «λ₀» (fun k ↦ d k-d' k) =
      materialSignedReading l w «λ₀» d-materialSignedReading l w «λ₀» d' := by
    simp only [materialSignedReading,smul_sub,Finset.sum_sub_distrib]
  rw [dist_eq_norm,← same]
  exact materialSignedReading_norm l w hw «λ₀» _ eps (fun k hk ↦ by
    simpa only [dist_eq_norm] using accuracy k hk) fast mass

end SignedReading

section Centers
variable [DecidableEq κ]

/-- The extended material function is read at the original ray of each
letter. An additive constant and every later extension disappear under the
first derivative, even when the source chart differs from the receiver. -/
theorem materialAffinePhase_center_reading (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {v : ℝ // 0 < v}) (i a : «ι») (ξ : StrongDual ℝ X) (offset : ℝ) (z : X)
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

theorem materialInteger_center_from_chart_readings (L : Site) (i : «ι») (l : Row) (z : X) (x : ℝ)
    (src : κ → «ι») (letter : κ → StrongDual ℝ X) (offset : κ → ℝ)
    (hz : z ∈ (L.chart i).target) (hit : ∀ k ∈ l.support, (L.chart i).symm z ∈ (L.chart (src k)).source)
    (germ : ∀ k ∈ l.support, L.phase i k =ᶠ[𝓝 z]
      materialAffinePhase L.atlas L.center L.scale (src k) (letter k) (offset k) ∘ ((L.chart i).symm : X → M))
    (fast : ∀ k ∈ l.support, L.amplitude^x ≤ L.wavelength i k)
    (reg : ∀ k ∈ l.support, ContDiffAt ℝ 2 (L.phase i k) z) :
    let d := fun k ↦ (letter k).comp (fderiv ℝ ((L.chart (src k) : M → X) ∘ ((L.chart i).symm : X → M)) z)
    materialGridCenterCarrier L i l x z = Complex.ofRealCLM.comp (materialSignedReading l
      (L.amplitude^x) (L.wavelength i) d) := by
  intro d
  refine Eq.trans (normalized_carrier_fderiv_and_jet_bound l (L.phase i) (L.wavelength i)
    (Real.rpow_pos_of_pos L.positive x) fast 1 z reg).1 ?_
  apply congrArg (fun u : StrongDual ℝ X ↦ Complex.ofRealCLM.comp u)
  refine materialSignedReading_congr l (L.amplitude^x) (L.wavelength i)
    (fun k ↦ fderiv ℝ (L.phase i k) z) d ?_
  intro k hk
  exact (germ k hk).fderiv_eq.trans (materialAffinePhase_center_reading L.atlas L.center L.scale i (src k)
    (letter k) (offset k) z hz (hit k hk))

end Centers

section Coefficients
variable [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {T : Type*} [AddCommGroup T] [Module ℝ T]

variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (basis : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n)))
  (u : Module.Basis (Fin n) ℝ F) (B : S →L[ℝ] (E q)) (e : B.ker ≃ₗᵢ[ℝ] F)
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
    (l : Row) {v : ℝ} (hv : 0 < v) (w : ℝ) («λ₀» : κ → ℝ) (d : κ → StrongDual ℝ X) :
    (materialGridCenterMatrix j basis u B e (materialSignedReading l w «λ₀» d)).det =
      (w/v)^n * (materialCenterCoefficientMatrix j basis u B e rows (materialSignedReading l v «λ₀» d)).det := by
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
variable [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»] [CompactSpace M] [T2Space M]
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
    (L : Site) (i : «ι») (label : Row) (z : X) {r : ℕ} (params : PhysicalFeedbackParameters n r)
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
    {block : ℕ} (params : PhysicalFeedbackParameters n block) (i : «ι») (label : Row) (o : X)
    (r exponent fee : ℝ) (hr : 0 ≤ r) (hfee : 1 ≤ fee)
    (band : exponent = blockExponent block ∨ exponent = blockExponent block+2*params.β)
    (mass : (∑ k ∈ label.support, |(label k:ℝ)|) ≤ 4)
    (domain : Set X) (op : IsOpen domain) (inside : closedBall o r ⊆ domain) (seen : closedBall o r ⊆ L.obs i)
    (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q) (blockData : TransferBlock)
    (book : CorrectionSourceObservation L.atlas blockData N)
    (src : κ → «ι») (letter : κ → StrongDual ℝ X) (offset : κ → ℝ) (price : ℝ≥0)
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
    MaterialGridCarrierSource (q := q) L j basis u R C N i label o r exponent Δ := by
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

section MixedRadii

open Module GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open scoped Matrix.Norms.Frobenius

/-- The determinant of the two ordinary Schur rows is an actual homogeneous
quadratic of the second angular covector. Surjectivity detects it at the
identity matrix before choosing that covector. -/
private theorem exists_schur_minor_quadratic {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (onto : Surjective L) :
    ∃ Q₂ : QuadraticForm ℝ V, Q₂ ≠ 0 ∧ ∀ ξ, Q₂ ξ = (L ξ).det := by
  let entry (i k : Fin 2) : V →ₗ[ℝ] ℝ :=
    { toFun := fun ξ ↦ L ξ i k
      map_add' := fun x y ↦ by simp
      map_smul' := fun t x ↦ by simp }
  let Q₂ := QuadraticMap.linMulLin (entry 0 0) (entry 1 1) -
    QuadraticMap.linMulLin (entry 0 1) (entry 1 0)
  have value (ξ : V) : Q₂ ξ = (L ξ).det := by
    rw [Matrix.det_fin_two]
    rfl
  obtain ⟨ξ,hξ⟩ := onto 1
  refine ⟨Q₂,?_,value⟩
  intro hz
  have h := value ξ
  rw [hξ, Matrix.det_one, hz] at h
  norm_num at h

section KernelPencil
-- Only the kernel inherits an inner product. Expand the two mixed-stress
-- operators here so the ambient target W retains its arbitrary norm.
variable {V S W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

abbrev materialKernelPencil (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W) :
    StrongDual ℝ V →L[ℝ] (StrongDual ℝ V →L[ℝ] StrongDual ℝ C.ker) :=
  let R := contractionKernelCovectorOperator (j.toLinearMap.comp C.ker.subtype)
  (ContinuousLinearMap.precomp (StrongDual ℝ C.ker) R).comp
    (ContinuousLinearMap.compL ℝ C.ker V ℝ)

abbrev materialKernelRiesz (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W) :
    StrongDual ℝ V →L[ℝ] (StrongDual ℝ V →L[ℝ] C.ker) :=
  let R := (InnerProductSpace.toDual ℝ C.ker).symm.toContinuousLinearEquiv.toContinuousLinearMap
  ((ContinuousLinearMap.compL ℝ (StrongDual ℝ V) (StrongDual ℝ C.ker) C.ker) R).comp
    (materialKernelPencil j C)

end KernelPencil

private def materialTwoBasis («D» : Type*) [NormedAddCommGroup «D»] [NormedSpace ℝ «D»]
    [FiniteDimensional ℝ «D»] (dim : finrank ℝ «D» = 2) : Basis (Fin 2) ℝ «D» :=
  finBasisOfFinrankEq ℝ «D» dim

/-- On an angular host which detects all genuine quadratics, choose the
second ordinary ray so that the *actual* pencil on the sum of the two
rays is regular. The other ray may itself have a singular pencil. -/
theorem exists_mixed_riesz_pencil_regular_ray
    {V S₀ W Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (j₀ : S₀ ≃ₗ[ℝ] SymmetricSquare V) (C : S₀ →L[ℝ] W) (ξ₁ : StrongDual ℝ V)
    (angle : Θ → StrongDual ℝ V) (room : Set Θ)
    (ordinary : finrank ℝ (materialKernelRiesz j₀ C ξ₁).ker = 2)
    (square : finrank ℝ (StrongDual ℝ V) = finrank ℝ C.ker)
    (transverse : Surjective ((rankQNormalBlock (materialKernelRiesz j₀ C ξ₁)).comp
      (materialKernelRiesz j₀ C)))
    (detect : ∀ Q₂ : QuadraticForm ℝ (StrongDual ℝ V), Q₂ ≠ 0 → ∃ θ ∈ room, Q₂ (angle θ) ≠ 0) :
    ∃ θ ∈ room, ∀ᶠ t : ℝ in 𝓝[>] 0,
      Injective (normedMixedStressPencil j₀ C (ξ₁ + t • angle θ)) := by
  classical
  let A := materialKernelRiesz j₀ C
  let B := A ξ₁
  have hk : finrank ℝ B.ker = 2 := ordinary
  have hnull : finrank ℝ B.range + finrank ℝ B.ker = finrank ℝ (StrongDual ℝ V) :=
    B.toLinearMap.finrank_range_add_finrank_ker
  have horth := B.range.finrank_add_finrank_orthogonal
  have hc : finrank ℝ B.rangeᗮ = 2 := by omega
  let b := materialTwoBasis B.ker hk
  let c := materialTwoBasis B.rangeᗮ hc
  let coordinates := schurOperatorCoordinates B b c
  let L := coordinates.toContinuousLinearMap.comp ((rankQNormalBlock B).comp A)
  let K (z : StrongDual ℝ V) := coordinates (rankQSchur B (B + A z))
  have onto : Surjective L := coordinates.surjective.comp transverse
  obtain ⟨form,nonzero,read⟩ := exists_schur_minor_quadratic L.toLinearMap onto
  obtain ⟨θ,hθ,hv⟩ := detect form nonzero
  let v := angle θ
  have hvdet : (L v).det ≠ 0 := fun h ↦ hv ((read v).trans h)
  obtain ⟨hzero,_,hder⟩ := actual_pencil_schur_data B b c A
  have hK0 : K 0 = 0 := hzero
  have hKder : HasFDerivAt K L 0 := hder
  have line : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have deriv : HasDerivAt (fun t : ℝ ↦ K (t • v)) (L v) 0 := by
    have h := (show HasFDerivAt K L ((0 : ℝ) • v) by simpa using hKder).comp_hasDerivAt 0 line
    exact h
  have slope : Tendsto (fun t : ℝ ↦ t⁻¹ • K (t • v)) (𝓝[>] 0) (𝓝 (L v)) := by
    simpa only [zero_add,zero_smul,hK0,sub_zero] using deriv.tendsto_slope_zero_right
  have good : ∀ᶠ t : ℝ in 𝓝[>] 0, (t⁻¹ • K (t • v)).det ≠ 0 :=
    ((continuous_id.matrix_det.continuousAt.tendsto).comp slope).eventually_ne hvdet
  have pivot0 : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have pivot : ∀ᶠ t : ℝ in 𝓝 0, (rankQBlockA B (B + A (t • v))).IsInvertible := by
    have hcont : Continuous (fun t : ℝ ↦ rankQBlockA B (B + A (t • v))) :=
      (rankQBlockA_contDiff B).continuous.comp (continuous_const.add
        (A.continuous.comp (continuous_id.smul continuous_const)))
    exact hcont.continuousAt.eventually_mem (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds
      (by simpa using pivot0))
  refine ⟨θ,hθ,?_⟩
  filter_upwards [good,pivot.filter_mono nhdsWithin_le_nhds] with t ht ha
  have hdet : (K (t • v)).det ≠ 0 := by
    intro hz
    apply ht
    rw [Matrix.det_smul, hz, mul_zero]
  have full := Matrix.rank_of_isUnit (K (t • v))
    ((K (t • v)).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet))
  have rk := actual_pencil_rank_eq_add_schur_matrix_rank B (B + A (t • v)) b c ha
  change finrank ℝ (B + A (t • v)).range = finrank ℝ B.range + (K (t • v)).rank at rk
  have nul := (B + A (t • v)).toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ (B + A (t • v)).range + finrank ℝ (B + A (t • v)).ker = finrank ℝ (StrongDual ℝ V) at nul
  have trivial : (B + A (t • v)).ker = ⊥ := Submodule.finrank_eq_zero.mp (by
    simp only [Fintype.card_fin] at full
    omega)
  have actual : (A (ξ₁ + t • v)).ker = ⊥ := by
    rw [map_add]
    exact trivial
  have inj : Injective (A (ξ₁ + t • v)) := LinearMap.ker_eq_bot.mp (show (A (ξ₁ + t • v)).toLinearMap.ker = ⊥ from actual)
  intro a b hab
  apply inj
  exact congrArg (InnerProductSpace.toDual ℝ C.ker).symm hab


variable [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {T : Type*} [AddCommGroup T] [Module ℝ T]
  {H : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
  {P : PencilStressCoordinates n →ₗ[ℝ] T}

/-- In the actual installed material frame, an injective mixed contraction
has a nonsingular measured matrix. -/
theorem materialCenterCoefficientMatrix_det_ne_zero_of_injective
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Basis (Fin n) ℝ (StrongDual ℝ X))
    (u : Basis (Fin n) ℝ F) (B : S →L[ℝ] Q) (e : B.ker ≃ₗᵢ[ℝ] F)
    (rows : InstalledPencilRows j B β H P) (ξ : StrongDual ℝ X)
    (regular : Injective (mixedStressPencil j B ξ)) :
    (materialCenterCoefficientMatrix j β u B e rows ξ).det ≠ 0 := by
  classical
  let A := materialCenterCoefficientMatrix j β u B e rows ξ
  let op := mixedStressPencil j B ξ
  let eval (y : StrongDual ℝ B.ker) (k : Fin n) := y (e.symm (u k))
  have heval : Injective eval := by
    intro f g h
    have hlin : f.toLinearMap = g.toLinearMap :=
      (u.map e.symm.toLinearEquiv).ext (fun k ↦ congrFun h k)
    ext x
    exact DFunLike.congr_fun hlin x
  have coord (v : Fin n → ℝ) : eval (op (β.equivFun.symm v)) = A.mulVec v := by
    funext k
    let row := (ContinuousLinearMap.apply ℝ ℝ (e.symm (u k))).comp op
    change row (β.equivFun.symm v) = ∑ l, A k l * v l
    rw [β.equivFun_symm_apply,map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_smul,smul_eq_mul,mul_comm]
    exact congrArg (fun t : ℝ ↦ t * v l) (rows.read (e.symm (u k)) ξ (β l))
  apply isUnit_iff_ne_zero.mp
  apply A.isUnit_iff_isUnit_det.mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w h
  exact β.equivFun.symm.injective (regular (heval ((coord v).trans (h.trans (coord w).symm))))

/-- All radial offsets are permitted in this comparison. Along a line
with a regular mixed velocity its exceptional radii are the roots of
one monic characteristic polynomial of the original center matrix. -/
private theorem material_affine_matrix_characteristic
    (A B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0) :
    ∃ p : Polynomial ℝ, p.Monic ∧ p.natDegree = n ∧
      ∀ t : ℝ, (A + t • B).det = B.det * p.eval t := by
  classical
  have unit : IsUnit B := B.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hB)
  obtain ⟨U,rfl⟩ := unit
  let «D» := -((↑U⁻¹ : Matrix (Fin n) (Fin n) ℝ) * A)
  refine ⟨«D».charpoly,«D».charpoly_monic,by simp,fun t ↦ ?_⟩
  have scalar : Matrix.scalar (Fin n) t = t • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i k
    by_cases h : i = k <;> simp [Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply,h]
  have fac : (U : Matrix (Fin n) (Fin n) ℝ) * (Matrix.scalar (Fin n) t - «D») =
      A + t • (U : Matrix (Fin n) (Fin n) ℝ) := by
    simp only [«D»,scalar,sub_neg_eq_add,mul_add,mul_smul_comm,mul_one,←mul_assoc,
      Units.mul_inv,one_mul,add_comm]
  rw [←fac,Matrix.det_mul,Matrix.eval_charpoly]

private theorem material_affine_matrix_regular_cofinite
    (A B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0) :
    ∀ᶠ t : ℝ in Filter.cofinite, (A + t • B).det ≠ 0 := by
  obtain ⟨p,monic,_,read⟩ := material_affine_matrix_characteristic A B hB
  filter_upwards [Polynomial.eventually_eval_ne_zero_cofinite monic.ne_zero] with t ht
  rw [read]
  exact mul_ne_zero hB ht

private theorem material_affine_matrix_det_sublevel
    (A B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0) (hn : 0 < n) (R ε : ℝ)
    (hR : 0 ≤ R) (hε : 0 ≤ ε) :
    MeasureTheory.volume {t : ℝ | |t| ≤ R ∧ |(A + t • B).det| ≤ ε} ≤
      ENNReal.ofReal ((NewBatch07.Sublevel.coefficientLengthConstant n R) ^ ((n:ℝ)⁻¹) *
        (ε / |B.det|) ^ ((n:ℝ)⁻¹)) := by
  obtain ⟨p,monic,deg,read⟩ := material_affine_matrix_characteristic A B hB
  have coeff : p.coeff n = 1 := by simpa only [←deg] using monic.coeff_natDegree
  have pos := abs_pos.mpr hB
  simpa only [div_one] using NewBatch07.Sublevel.volume_le_rpow_of_poly_coeff_floor
    (k := n) (S := {t : ℝ | |t| ≤ R ∧ |(A + t • B).det| ≤ ε})
    p deg.le hn hR (c := 1) zero_lt_one (div_nonneg hε pos.le)
    (by simp only [coeff,abs_one,le_refl]) (fun t ht ↦ ⟨ht.1,by
      apply (le_div_iff₀ pos).mpr
      simpa only [read,abs_mul,mul_comm] using ht.2⟩)

/-- The actual material row remains unchanged when the two radial
coefficients and the frozen lower letters are varied. This linear map
records that row before taking its determinant. -/
private def materialCenterRowLinear
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Basis (Fin n) ℝ (StrongDual ℝ X))
    (u : Basis (Fin n) ℝ F) (B : S →L[ℝ] Q) (e : B.ker ≃ₗᵢ[ℝ] F)
    (rows : InstalledPencilRows j B β H P) :
    StrongDual ℝ X →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun := materialCenterCoefficientMatrix j β u B e rows
  map_add' := by
    intro x y
    ext k l
    change pencilStressReading β _ (x+y) (β l) = _ + _
    simp [materialCenterCoefficientMatrix]
  map_smul' := fun t x ↦ materialCenterCoefficientMatrix_smul j β u B e rows t x

/-- Fix the installed source, its bases, the first ordinary covector and
any previously chosen letters. Choose an actual second host point.
After this angular choice one common radial direction works at every
offset, with only finitely many exceptional radii at each offset.
No center determinant is supplied. -/
theorem exists_material_mixed_center_regular_radial_line
    {Θ : Type*} (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Basis (Fin n) ℝ (StrongDual ℝ X))
    (u : Basis (Fin n) ℝ F) (B : S →L[ℝ] Q) (e : B.ker ≃ₗᵢ[ℝ] F)
    (rows : InstalledPencilRows j B β H P) (ξ₁ : StrongDual ℝ X)
    (angle : Θ → StrongDual ℝ X) (room : Set Θ)
    (ordinary : finrank ℝ (mixedStressRieszPencil j B ξ₁).ker = 2)
    (transverse : Surjective ((rankQNormalBlock (mixedStressRieszPencil j B ξ₁)).comp
      (mixedStressRieszPencil j B)))
    (detect : ∀ Q₂ : QuadraticForm ℝ (StrongDual ℝ X), Q₂ ≠ 0 → ∃ θ ∈ room, Q₂ (angle θ) ≠ 0) :
    ∃ θ ∈ room, ∃ t : ℝ, 0 < t ∧
      ∀ offset : StrongDual ℝ X, ∀ᶠ s : ℝ in Filter.cofinite,
        (materialCenterCoefficientMatrix j β u B e rows (offset + s • (ξ₁ + t • angle θ))).det ≠ 0 := by
  have square : finrank ℝ (StrongDual ℝ X) = finrank ℝ B.ker :=
    (finrank_eq_card_basis β).trans (finrank_eq_card_basis (u.map e.symm.toLinearEquiv)).symm
  obtain ⟨θ,hθ,ht⟩ := exists_mixed_riesz_pencil_regular_ray j B ξ₁ angle room ordinary square transverse detect
  have right : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hpos,hinj⟩ := (right.and ht).exists
  let R := materialCenterRowLinear j β u B e rows
  change Injective (mixedStressPencil j B (ξ₁ + t • angle θ)) at hinj
  have nonsing := materialCenterCoefficientMatrix_det_ne_zero_of_injective j β u B e rows _ hinj
  refine ⟨θ,hθ,t,hpos,fun offset ↦ ?_⟩
  change ∀ᶠ s : ℝ in Filter.cofinite, (R (offset + s • (ξ₁ + t • angle θ))).det ≠ 0
  simp only [map_add,map_smul]
  exact material_affine_matrix_regular_cofinite (R offset) (R ξ₁ + t • R (angle θ))
    (by change (R (ξ₁ + t • angle θ)).det ≠ 0 at nonsing; simpa only [map_add,map_smul] using nonsing)


/-- Vary precisely two supported labels, including their true integer and
wavelength coefficients. All other sampled letters retain their frozen
radii. The variation is a translation along the prescribed physical ray. -/
private theorem materialSignedReading_two_radial_updates [DecidableEq κ]
    (l : κ →₀ ℤ) (w : ℝ) (waves : κ → ℝ) (a b : κ) (ha : a ∈ l.support)
    (hb : b ∈ l.support) (hw : w ≠ 0) (wa : waves a ≠ 0) (wb : waves b ≠ 0)
    (d : κ → StrongDual ℝ X) (ρ : κ → ℝ) (t s : ℝ) :
    let c := fun k ↦ (l k:ℝ) * (w / waves k)
    let velocity := fun k ↦ (if k = a then (c a)⁻¹ else 0) + (if k = b then t / c b else 0)
    materialSignedReading l w waves (fun k ↦ (ρ k + s * velocity k) • d k) =
      materialSignedReading l w waves (fun k ↦ ρ k • d k) + s • (d a + t • d b) := by
  classical
  intro c velocity
  have ca : c a ≠ 0 := mul_ne_zero (by exact_mod_cast Finsupp.mem_support_iff.mp ha) (div_ne_zero hw wa)
  have cb : c b ≠ 0 := mul_ne_zero (by exact_mod_cast Finsupp.mem_support_iff.mp hb) (div_ne_zero hw wb)
  have slope : (∑ k ∈ l.support, (c k * velocity k) • d k) = d a + t • d b := by
    dsimp only [velocity]
    simp only [mul_add,add_smul,Finset.sum_add_distrib]
    have one (k : κ) : (c k * (if k = a then (c a)⁻¹ else 0)) • d k =
        (if k = a then d a else 0) := by split_ifs with h <;> simp_all
    have two (k : κ) : (c k * (if k = b then t / c b else 0)) • d k =
        (if k = b then t • d b else 0) := by
      by_cases h : k = b
      · subst k
        simp [cb,div_eq_mul_inv,mul_comm,mul_left_comm]
      · simp [h]
    simp only [one,two,Finset.sum_ite_eq',ha,hb,if_true]
  unfold materialSignedReading
  change (∑ k ∈ l.support, c k • ((ρ k + s * velocity k) • d k)) =
    (∑ k ∈ l.support, c k • (ρ k • d k)) + s • (d a + t • d b)
  rw [←slope,Finset.smul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [smul_smul,←add_smul]
  congr 1
  ring

/-- Quantitative radial purchase for a genuinely mixed original Finsupp
word. The angle and its leading matrix margin are selected once, before
all offsets, cut widths, and thresholds. The estimate therefore uses the
same constant even as the other letters and the two starting radii vary. -/
theorem exists_material_mixed_word_radial_sublevel [DecidableEq κ]
    {Θ : Type*} (hn : 0 < n) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Basis (Fin n) ℝ (StrongDual ℝ X)) (u : Basis (Fin n) ℝ F)
    (B : S →L[ℝ] Q) (e : B.ker ≃ₗᵢ[ℝ] F) (rows : InstalledPencilRows j B β H P)
    (l : κ →₀ ℤ) (w : ℝ) (waves : κ → ℝ) (a b : κ) (hab : a ≠ b)
    (ha : a ∈ l.support) (hb : b ∈ l.support) (hw : w ≠ 0)
    (wa : waves a ≠ 0) (wb : waves b ≠ 0)
    (d : κ → StrongDual ℝ X) (ang : Θ → StrongDual ℝ X) (room : Set Θ)
    (ordinary : finrank ℝ (mixedStressRieszPencil j B (d a)).ker = 2)
    (transverse : Surjective ((rankQNormalBlock (mixedStressRieszPencil j B (d a))).comp
      (mixedStressRieszPencil j B)))
    (detect : ∀ Q₂ : QuadraticForm ℝ (StrongDual ℝ X), Q₂ ≠ 0 → ∃ θ ∈ room, Q₂ (ang θ) ≠ 0) :
    ∃ θ ∈ room, ∃ t m : ℝ, 0 < t ∧ 0 < m ∧
      let dθ := Function.update d b (ang θ)
      let c := fun k ↦ (l k:ℝ) * (w / waves k)
      let velocity := fun k ↦ (if k = a then (c a)⁻¹ else 0) + (if k = b then t / c b else 0)
      m = |(materialCenterCoefficientMatrix j β u B e rows (dθ a + t • dθ b)).det| ∧
      ∀ (ρ : κ → ℝ) (R ε : ℝ), 0 ≤ R → 0 ≤ ε →
        MeasureTheory.volume {s : ℝ | |s| ≤ R ∧
          |(materialCenterCoefficientMatrix j β u B e rows
            (materialSignedReading l w waves (fun k ↦ (ρ k + s * velocity k) • dθ k))).det| ≤ ε} ≤
          ENNReal.ofReal ((NewBatch07.Sublevel.coefficientLengthConstant n R) ^ ((n:ℝ)⁻¹) *
            (ε/m) ^ ((n:ℝ)⁻¹)) := by
  classical
  have square : finrank ℝ (StrongDual ℝ X) = finrank ℝ B.ker :=
    (finrank_eq_card_basis β).trans (finrank_eq_card_basis (u.map e.symm.toLinearEquiv)).symm
  obtain ⟨θ,hθ,ht⟩ := exists_mixed_riesz_pencil_regular_ray j B (d a) ang room ordinary square transverse detect
  have right : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hpos,hinj⟩ := (right.and ht).exists
  let dθ := Function.update d b (ang θ)
  let C₁ := materialCenterRowLinear j β u B e rows
  let A₁ := C₁ (dθ a + t • dθ b)
  have dd : dθ a + t • dθ b = d a + t • ang θ := by simp [dθ,hab]
  have hA : A₁.det ≠ 0 := by
    change (materialCenterCoefficientMatrix j β u B e rows (dθ a + t • dθ b)).det ≠ 0
    rw [dd]
    exact materialCenterCoefficientMatrix_det_ne_zero_of_injective j β u B e rows _ hinj
  refine ⟨θ,hθ,t,|A₁.det|,hpos,abs_pos.mpr hA,rfl,?_⟩
  intro ρ R ε hR hε
  let offset := materialSignedReading l w waves (fun k ↦ ρ k • dθ k)
  let c := fun k ↦ (l k:ℝ) * (w / waves k)
  let velocity := fun k ↦ (if k = a then (c a)⁻¹ else 0) + (if k = b then t / c b else 0)
  have eq (s : ℝ) : C₁ (materialSignedReading l w waves (fun k ↦ (ρ k + s * velocity k) • dθ k)) =
      C₁ offset + s • A₁ := by
    rw [materialSignedReading_two_radial_updates l w waves a b ha hb hw wa wb dθ ρ t s]
    exact C₁.map_add _ _ |>.trans (congrArg (fun z ↦ C₁ offset + z) (C₁.map_smul s _))
  change MeasureTheory.volume {s : ℝ | |s| ≤ R ∧
    |(C₁ (materialSignedReading l w waves (fun k ↦ (ρ k + s * velocity k) • dθ k))).det| ≤ ε} ≤ _
  simp only [eq]
  exact material_affine_matrix_det_sublevel (C₁ offset) A₁ hA hn R ε hR hε


private theorem physical_sheet_full_normal
    {ξ : StrongDual ℝ X} {B : S →L[ℝ] Q} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {q₀ : B.ker} {s : ℝ} {r : ℕ} {«D» : Submodule ℝ (StrongDual ℝ X)}
    {ℓ : StrongDual ℝ (StrongDual ℝ X)} (point : PhysicalSheetPoint j B q₀ s r «D» ℓ ξ) :
    Surjective ((rankQNormalBlock (mixedStressRieszPencil j B ξ)).comp (mixedStressRieszPencil j B)) := by
  intro y
  obtain ⟨z,hz⟩ := point.normal y
  exact ⟨z.val,hz⟩

/-- Produce both the second ordinary covector and the radial price directly
from the installed ordinary and high sheet observations. The second covector
can be required to lie in any specified neighborhood of its higher-corank
mark. A change of cotangent coordinates to the receiving chart is made
before evaluating the same measured center rows. -/
theorem exists_material_mixed_word_from_installed_sheets [DecidableEq κ]
    (hn : 0 < n) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Basis (Fin n) ℝ (StrongDual ℝ X)) (u : Basis (Fin n) ℝ F)
    (B B₂ : S →L[ℝ] Q) (e : B.ker ≃ₗᵢ[ℝ] F) (e₂ : B₂.ker ≃ₗᵢ[ℝ] F)
    (rows : InstalledPencilRows j B β H P)
    (l : κ →₀ ℤ) (w : ℝ) (waves : κ → ℝ) (a b : κ) (hab : a ≠ b)
    (ha : a ∈ l.support) (hb : b ∈ l.support) (hw : w ≠ 0)
    (wa : waves a ≠ 0) (wb : waves b ≠ 0) (d : κ → StrongDual ℝ X)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (chart : (ℝ × Z) ≃L[ℝ] StrongDual ℝ X) (reader : StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X)
    {q₁ : B.ker} {q₂ : B₂.ker} {s₁ s₂ : ℝ}
    {D₁ D₂ : Submodule ℝ (StrongDual ℝ X)} {ℓ₁ ℓ₂ : StrongDual ℝ (StrongDual ℝ X)}
    {r : ℕ} (hr : 4 ≤ r)
    (first : PhysicalSheetPoint j B q₁ s₁ 2 D₁ ℓ₁ (d a))
    (second : PhysicalSheetPoint j B₂ q₂ s₂ r D₂ ℓ₂ (chart (1,0)))
    (O : Set Z) (hO : IsOpen O) (h₀ : (0:Z) ∈ O) :
    ∃ θ ∈ O, finrank ℝ (mixedStressPencil j B₂ (chart (1,θ))).ker = 2 ∧
      ∃ t m : ℝ, 0 < t ∧ 0 < m ∧
        let dθ := Function.update d b (reader (chart (1,θ)))
        let c := fun k ↦ (l k:ℝ) * (w / waves k)
        let velocity := fun k ↦ (if k = a then (c a)⁻¹ else 0) + (if k = b then t / c b else 0)
        m = |(materialCenterCoefficientMatrix j β u B e rows (dθ a + t • dθ b)).det| ∧
        ∀ (ρ : κ → ℝ) (R ε : ℝ), 0 ≤ R → 0 ≤ ε →
          MeasureTheory.volume {s : ℝ | |s| ≤ R ∧
            |(materialCenterCoefficientMatrix j β u B e rows
              (materialSignedReading l w waves (fun k ↦ (ρ k + s * velocity k) • dθ k))).det| ≤ ε} ≤
            ENNReal.ofReal ((NewBatch07.Sublevel.coefficientLengthConstant n R) ^ ((n:ℝ)⁻¹) *
              (ε/m) ^ ((n:ℝ)⁻¹)) := by
  classical
  let A := mixedStressRieszPencil j B₂
  have square : finrank ℝ (StrongDual ℝ X) = finrank ℝ B₂.ker :=
    (finrank_eq_card_basis β).trans (finrank_eq_card_basis (u.map e₂.symm.toLinearEquiv)).symm
  have high : finrank ℝ (A (chart (1,0))).ker = r := by
    dsimp only [A]
    rw [mixedStressRieszPencil_ker]
    exact second.right
  have normal := physical_sheet_full_normal second
  obtain ⟨U,openU,inU,test⟩ := ordinary_test_of_homogeneous_square_pencil hr A chart square high normal
  obtain ⟨_,_,_,_,_,acc,_⟩ := exists_homogeneous_pencil_host_jet_floor hr A chart square high normal
  obtain ⟨x,hx,hord⟩ := (_root_.mem_closure_iff.mp acc) (O ∩ U) (hO.inter openU) ⟨h₀,inU⟩
  let room := {z : Z | z ∈ O ∩ U ∧ finrank ℝ (A (chart (1,z))).ker = 2}
  have detect (f : QuadraticForm ℝ (StrongDual ℝ X)) (hf : f ≠ 0) :
      ∃ z ∈ room, f (reader (chart (1,z))) ≠ 0 := by
    have hf' : f.comp reader.toLinearMap ≠ 0 := by
      intro hz
      apply hf
      ext y
      obtain ⟨z,rfl⟩ := reader.surjective y
      exact DFunLike.congr_fun hz z
    obtain ⟨z,hz,rank,ok⟩ := test O hO ⟨x,hx,hord⟩ (f.comp reader.toLinearMap) hf'
    exact ⟨z,⟨hz,rank⟩,ok⟩
  have ord₁ : finrank ℝ (mixedStressRieszPencil j B (d a)).ker = 2 := by
    rw [mixedStressRieszPencil_ker]
    exact first.right
  obtain ⟨θ,hθ,paid⟩ := exists_material_mixed_word_radial_sublevel hn j β u B e rows l w waves a b
    hab ha hb hw wa wb d (fun z ↦ reader (chart (1,z))) room ord₁ (physical_sheet_full_normal first) detect
  refine ⟨θ,hθ.1.1,?_,paid⟩
  rw [←mixedStressRieszPencil_ker]
  exact hθ.2

end MixedRadii

end CriticalEmbedding.Convergence
end
