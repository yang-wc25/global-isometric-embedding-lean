import CriticalEmbedding.Feedback.HistoryMixedCoefficients
import CriticalEmbedding.Convergence.PhysicalMaterialGridGeometry

/-! # One reference wavelength for every physical history word

The reference is the fine endpoint of the original schedule. All
intermediate wavelengths remain in the physical field and in its phase
sum. No supported letter has to attain this reference wavelength.
The same coefficient lower bound used in the joint angular election
therefore applies before any word or physical state is selected.
-/

noncomputable section
open Set Function Manifold Bundle
open scoped BigOperators ContDiff Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation

variable {n stage levels : ℕ}

/-- The common fine endpoint is below every actual wavelength, including
the initial band. Its ratio loses at most the original two-beta factor. -/
theorem history_fine_ratio (par : PhysicalFeedbackParameters n stage)
    (positive : 0 < levels) {h : ℝ} (hp : 0 < h) (unit : h ≤ 1)
    {i : ℕ} (high : i ≤ levels) :
    let wavelength := (bandWidth par levels h i)^2
    let reference := h^(blockExponent stage+2*par.β)
    0 < wavelength ∧ 0 < reference ∧
      h^(2*par.β) ≤ reference/wavelength ∧ reference/wavelength ≤ 1 := by
  have endpoint : (bandWidth par levels h levels)^2 =
      h^(blockExponent stage+2*par.β) := by
    rw [(band_endpoints (h:=h) par positive).2,
      Real.sq_sqrt (Real.rpow_nonneg hp.le _)]
  simpa only [endpoint] using
    history_wave_ratio par positive hp unit high (le_refl levels)

/-- Bounds for the actual signed coefficients at the fixed fine
reference. Cancellation is handled by the support of the original
integer word. The statement also covers an empty support. -/
theorem history_fine_coefficients (par : PhysicalFeedbackParameters n stage)
    (positive : 0 < levels) {h : ℝ} (hp : 0 < h) (unit : h ≤ 1)
    {Key : Type*} [DecidableEq Key] (word : Key →₀ ℤ)
    (mass : (∑ a ∈ word.support, |(word a:ℝ)|) ≤ 4)
    (level : Key → ℕ) (wave : Key → ℝ)
    (high : ∀ a ∈ word.support, level a ≤ levels)
    (same : ∀ a ∈ word.support, wave a = (bandWidth par levels h (level a))^2) :
    let reference := h^(blockExponent stage+2*par.β)
    let coeff := fun a => (word a:ℝ)*(reference/wave a)
    0 < reference ∧
    (∀ a ∈ word.support, 0 < wave a ∧ reference ≤ wave a ∧
      h^(2*par.β) ≤ |coeff a| ∧ |coeff a| ≤ |(word a:ℝ)|) ∧
    (∑ a ∈ word.support, |coeff a|) ≤ 4 ∧
    ∀ gain : ℝ, gain*(h^(2*par.β))^n*h^par.η = gain*h^par.detLoss := by
  intro reference coeff
  have each (a) (ha : a ∈ word.support) :
      0 < wave a ∧ reference ≤ wave a ∧
        h^(2*par.β) ≤ |coeff a| ∧ |coeff a| ≤ |(word a:ℝ)| := by
    have lower : 1 ≤ |(word a:ℝ)| := by
      have nz := Finsupp.mem_support_iff.mp ha
      rcases lt_or_gt_of_ne nz with neg|pos
      · rw [abs_of_neg (by exact_mod_cast neg)]
        exact_mod_cast (show 1 ≤ -(word a) by omega)
      · rw [abs_of_pos (by exact_mod_cast pos)]
        exact_mod_cast (show 1 ≤ word a by omega)
    have ratios : 0 < wave a ∧ 0 < reference ∧
        h^(2*par.β) ≤ reference/wave a ∧ reference/wave a ≤ 1 := by
      rw [same a ha]
      exact history_fine_ratio par positive hp unit (high a ha)
    obtain ⟨wa,ref,low,cap⟩ := ratios
    have nn := (div_pos ref wa).le
    refine ⟨wa,(div_le_one wa).mp cap,?_⟩
    unfold coeff
    rw [abs_mul,abs_of_nonneg nn]
    exact ⟨low.trans (le_mul_of_one_le_left nn lower),
      mul_le_of_le_one_right (abs_nonneg _) cap⟩
  refine ⟨Real.rpow_pos_of_pos hp _,each,?_,?_⟩
  · exact (Finset.sum_le_sum fun a ha => (each a ha).2.2.2).trans mass
  · intro gain
    unfold PhysicalFeedbackParameters.detLoss
    rw [← Real.rpow_mul_natCast hp.le,mul_assoc,← Real.rpow_add hp]
    congr 2 <;> ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

/-- The flattened installed grid uses precisely its original layer
wavelengths, labels and coefficients. No new physical field is chosen. -/
theorem history_fine_total_coefficients (par : PhysicalFeedbackParameters n stage)
    (positive : 0 < levels) {h : ℝ} (hp : 0 < h) (unit : h ≤ 1)
    (family : Fin levels → PhysicalBand n M)
    (same : ∀ i a, (family i).wavelength a = (bandWidth par levels h (i.val+1))^2)
    (word : Fin (Fintype.card (Label family)) →₀ ℤ)
    (mass : (∑ a ∈ word.support, |(word a:ℝ)|) ≤ 4) :
    let reference := h^(blockExponent stage+2*par.β)
    let coeff := fun a => (word a:ℝ)*(reference/wave family a)
    0 < reference ∧
    (∀ a ∈ word.support, 0 < wave family a ∧ reference ≤ wave family a ∧
      h^(2*par.β) ≤ |coeff a| ∧ |coeff a| ≤ |(word a:ℝ)|) ∧
    (∑ a ∈ word.support, |coeff a|) ≤ 4 ∧
    ∀ gain : ℝ, gain*(h^(2*par.β))^n*h^par.η = gain*h^par.detLoss :=
  history_fine_coefficients par positive hp unit word mass
    (fun a => (read family a).1.val+1) (wave family)
    (fun a _ => (read family a).1.isLt)
    (fun a _ => same (read family a).1 (read family a).2)

variable {Key idx : Type*} [DecidableEq Key] [Fintype idx] [DecidableEq idx]
  [CompactSpace M] [T2Space M]

/-- Read the actual logarithmic derivative used by the material inverse
at the fixed fine reference. The original phase and wavelength arrays
occur on both sides; only the reference in the normalized reading is
fixed. This equality does not assert a determinant for pure words. -/
theorem history_fine_carrier (par : PhysicalFeedbackParameters n stage)
    (positive : 0 < levels) (site : MixedPhysicalSite Key idx n M)
    (i : idx) (word : Key →₀ ℤ)
    (mass : (∑ a ∈ word.support, |(word a:ℝ)|) ≤ 4)
    (level : Key → ℕ)
    (high : ∀ a ∈ word.support, level a ≤ levels)
    (same : ∀ a ∈ word.support, site.wavelength i a =
      (bandWidth par levels site.amplitude (level a))^2)
    (z : CriticalEmbedding.E n)
    (regular : ∀ a ∈ word.support, ContDiffAt ℝ 2 (site.phase i a) z) :
    let reference := site.amplitude^(blockExponent stage+2*par.β)
    let coeff := fun a => (word a:ℝ)*(reference/site.wavelength i a)
    materialGridCenterCarrier site i word (blockExponent stage+2*par.β) z =
      Complex.ofRealCLM.comp (∑ a ∈ word.support, coeff a • fderiv ℝ (site.phase i a) z) ∧
    (∀ a ∈ word.support, reference ≤ site.wavelength i a ∧
      site.amplitude^(2*par.β) ≤ |coeff a|) ∧
    (∑ a ∈ word.support, |coeff a|) ≤ 4 := by
  intro reference coeff
  have paid := history_fine_coefficients par positive site.positive site.small
    word mass level (site.wavelength i) high same
  refine ⟨?_,fun a ha => ⟨(paid.2.1 a ha).2.1,(paid.2.1 a ha).2.2.1⟩,paid.2.2.1⟩
  exact materialGridCenterCarrier_eq site i word (blockExponent stage+2*par.β) z
    (fun a ha => (paid.2.1 a ha).2.1) regular

#print axioms history_fine_ratio
#print axioms history_fine_coefficients
#print axioms history_fine_total_coefficients
#print axioms history_fine_carrier
end CriticalEmbedding.Feedback.PhysicalBand
