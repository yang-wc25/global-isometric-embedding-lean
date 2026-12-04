import CriticalEmbedding.Installation.ShapeResponse
import CriticalEmbedding.Convergence.Smoothing.UnifiedEstimates

/-!
# A fixed shape radius for the actual signed-kernel smoothing

TeX 2251–2262 and 3440–3455.  The actual convolution supplies the first three
raw derivatives used by the actual normal-polar shape response.  Only the
kernel's absolute integral bound enters the low norm; the radius is selected
before its moment order and before the smoothing width.

This is the buffered Euclidean chart estimate.  The costs of a manifold
partition, chart transitions and membership in the full geometric record
windows remain separate inputs to the installation.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Installation.SmoothedShape

open Convergence.Smoothing ShapeResponse FirstJetClass PolarGap

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- The chosen moment kernel gives bounds on the ordinary first, second and
third derivatives of its actual output.  There is no kernel derivative price
in this estimate, and the same source buffer is used at every observed order. -/
theorem actual_smoothing_raw_bounds (moment : ℕ) {b : ℝ} (hb : 0 < b)
    {u : EuclideanSpace ℝ (Fin n) → F}
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hV : IsOpen V)
    (hu : ContDiffOn ℝ ∞ u V)
    (hbuffer : ∀ x ∈ U, ∀ y ∈ tsupport (smoothingKernel n moment), x - b • y ∈ V)
    {r : ℝ} (hr : 0 ≤ r)
    (hsource : ∀ j ≤ 3, ∀ z ∈ V, ‖iteratedFDeriv ℝ j u z‖ ≤ r) :
    let W := nativeConvolution volume (smoothingKernel n moment) b u
    ContDiffOn ℝ 3 W U ∧ ∀ x ∈ U,
      ‖fderiv ℝ W x‖ ≤ 2*r ∧ ‖iteratedFDeriv ℝ 2 W x‖ ≤ 2*r ∧
        ‖iteratedFDeriv ℝ 3 W x‖ ≤ 2*r := by
  intro W
  have hs := smoothingKernel_spec n moment
  have hW : ContDiffOn ℝ ∞ W U :=
    nativeConvolution_contDiffOn volume hs.1 hs.2.1 hb hU hV hu hbuffer
  have hj := smoothingKernel_low_jet_bound n moment 3 hb hU hV hu hbuffer hr hsource
  refine ⟨hW.of_le (by simp), ?_⟩
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · simpa only [norm_iteratedFDeriv_one] using hj 1 (by omega) x hx
  · exact hj 2 (by omega) x hx
  · exact hj 3 le_rfl x hx

/-- One positive radius makes every complete finite row strictly small for
all later moment orders, widths, physical maps, normal columns and row
multipliers obeying the displayed bounds.  The response is computed for
f + μ W with W the actual convolution, rather than an arbitrary surrogate. -/
theorem exists_moment_independent_row_radius {ι : Type*} (s : Finset ι)
    (B a R ε : ℝ) (ha : 0 < a) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ moment : ℕ, ∀ b : ℝ, 0 < b →
      ∀ (f u : EuclideanSpace ℝ (Fin n) → F)
        (U V : Set (EuclideanSpace ℝ (Fin n))), IsOpen U → IsOpen V →
      ContDiffOn ℝ 3 f U → ContDiffOn ℝ ∞ u V →
      (∀ x ∈ U, ∀ y ∈ tsupport (smoothingKernel n moment), x - b • y ∈ V) →
      (∀ j ≤ 3, ∀ z ∈ V, ‖iteratedFDeriv ℝ j u z‖ ≤ r) →
      ∀ x ∈ U, fderiv ℝ f x ∈ firstJets B a →
        ‖iteratedFDeriv ℝ 2 f x‖ ≤ R → ‖iteratedFDeriv ℝ 3 f x‖ ≤ R →
      ∀ μ : ℝ, 0 < μ → μ ≤ 1 →
      ∀ (ν : ι → EuclideanSpace ℝ (Fin n) → F)
        (A : ι → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i ∈ s, DifferentiableAt ℝ (ν i) x ∧ DifferentiableAt ℝ (A i) x ∧
        (∀ᶠ y in 𝓝 x, ν i y ∈ firstJetNormal (fderiv ℝ f y)) ∧
        ‖ν i x‖ ≤ R ∧ ‖fderiv ℝ (ν i) x‖ ≤ R ∧
        ‖A i x‖ ≤ R ∧ ‖fderiv ℝ (A i) x‖ ≤ R) →
      ∀ v w : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        let W := nativeConvolution volume (smoothingKernel n moment) b u
        DifferentiableAt ℝ (fun y => ∑ i ∈ s, A i y * dividedEntry f W μ (ν i) v w y) x ∧
        firstNorm (fun y => ∑ i ∈ s, A i y * dividedEntry f W μ (ν i) v w y) x < ε := by
  obtain ⟨K, hK, hrow⟩ := exists_uniform_finite_row_bound
    (E := EuclideanSpace ℝ (Fin n)) (F := F) s B a R ha hR
  let r := min (1/2 : ℝ) (min (a/12) (ε/(4*K)))
  have hr : 0 < r := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hr1 : 2*r ≤ 1 := by
    have h := min_le_left (1/2 : ℝ) (min (a/12) (ε/(4*K)))
    dsimp only [r]
    linarith
  have hra : 2*r ≤ a/6 := by
    have h : r ≤ a/12 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hrε : K*(2*r) < ε := by
    have h : r ≤ ε/(4*K) := (min_le_right _ _).trans (min_le_right _ _)
    calc
      _ = (2*K)*r := by ring
      _ ≤ (2*K)*(ε/(4*K)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = ε/2 := by field_simp; ring
      _ < ε := by linarith
  refine ⟨r, hr, ?_⟩
  intro moment b hb f u U V hU hV hf hu hbuffer hsource x hx hfx hF₂ hF₃
    μ hμ hμ1 ν A hall v w hv hw
  let W := nativeConvolution volume (smoothingKernel n moment) b u
  obtain ⟨hW, hraw⟩ := actual_smoothing_raw_bounds moment hb hU hV hu hbuffer hr.le hsource
  obtain ⟨hW₁, hW₂, hW₃⟩ := hraw x hx
  have h := hrow f W U hU hf hW x hx hfx μ (2*r) hμ hμ1 (by positivity) hr1 hra
    ((raw_jet_norms f x).1.trans_le hF₂) ((raw_jet_norms f x).2.trans_le hF₃)
    hW₁ ((raw_jet_norms W x).1.trans_le hW₂) ((raw_jet_norms W x).2.trans_le hW₃)
    ν A hall v w hv hw
  exact ⟨h.1, h.2.trans_lt hrε⟩

#print axioms actual_smoothing_raw_bounds
#print axioms exists_moment_independent_row_radius

end CriticalEmbedding.Installation.SmoothedShape
