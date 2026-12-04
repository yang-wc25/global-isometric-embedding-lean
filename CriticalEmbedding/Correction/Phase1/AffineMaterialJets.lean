import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-!
# Finite-order jets in an affine material chart

In TeX 3308–3329 the coordinate dilation is `y ↦ x_c + s • y` and the
ambient map is centered and divided by `s`. The physical buffer is open.
All statements evaluate its jets at actual points of that buffer.
-/

noncomputable section
set_option autoImplicit false
open scoped ContDiff

namespace CriticalEmbedding.Correction.Phase1

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Each input of the actual multilinear derivative receives the same scalar.
The source map only needs finite smoothness on the physical buffer. -/
theorem affine_material_source_jet {O : Set E} (hO : IsOpen O) {f : E → F} (k : ℕ)
    (hf : ContDiffOn ℝ k f O) (a : E) (s : ℝ) (y : E) (hy : a + s • y ∈ O) :
    iteratedFDeriv ℝ k (fun z ↦ f (a + s • z)) y =
      s^k • iteratedFDeriv ℝ k f (a + s • y) := by
  let T : Set E := (fun z : E ↦ a + z) ⁻¹' O
  let L : E →L[ℝ] E := s • ContinuousLinearMap.id ℝ E
  have hT : IsOpen T := hO.preimage (continuous_const.add continuous_id)
  have hL : IsOpen (L ⁻¹' T) := hT.preimage L.continuous
  have hin : L y ∈ T := hy
  have hshift : ContDiffOn ℝ k (fun z : E ↦ f (a + z)) T :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hz ↦ hz)
  have hcomp := L.iteratedFDerivWithin_comp_right hshift hT.uniqueDiffOn hL.uniqueDiffOn hin
    (i := k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k hL hin, iteratedFDerivWithin_of_isOpen k hT hin,
    iteratedFDeriv_comp_add_left] at hcomp
  change iteratedFDeriv ℝ k ((fun z : E ↦ f (a + z)) ∘ L) y = _
  rw [hcomp]
  ext m
  change iteratedFDeriv ℝ k f (a + s • y) (fun i ↦ s • m i) =
    s^k • iteratedFDeriv ℝ k f (a + s • y) m
  simpa using (iteratedFDeriv ℝ k f (a + s • y)).map_smul_univ (fun _ ↦ s) m

/-- This positive-order formula retains both scale factors, including at zero
dilation. A fixed ambient center contributes no positive-order derivative. -/
theorem centered_material_jet_factors {O : Set E} (hO : IsOpen O) {f : E → F} (j : ℕ)
    (hf : ContDiffOn ℝ (j + 1 : ℕ) f O) (a : E) (center : F) (s : ℝ) (y : E)
    (hy : a + s • y ∈ O) :
    iteratedFDeriv ℝ (j+1) (fun z ↦ s⁻¹ • (f (a + s • z) - center)) y =
      (s⁻¹ * s^(j+1)) • iteratedFDeriv ℝ (j+1) f (a + s • y) := by
  have hfAt := hf.contDiffAt (hO.mem_nhds hy)
  have harg : ContDiffAt ℝ (j+1 : ℕ) (fun z : E ↦ a + s • z) y :=
    contDiffAt_const.add (contDiffAt_id.const_smul s)
  have hcenter : ContDiffAt ℝ (j+1 : ℕ) (fun z : E ↦ f (a + s • z) - center) y :=
    (hfAt.comp y harg).sub (contDiffAt_const (c := center))
  rw [iteratedFDeriv_const_smul_apply' (a := s⁻¹) hcenter]
  change s⁻¹ • iteratedFDeriv ℝ (j+1) (fun z ↦ (f - fun _ : E ↦ center) (a + s • z)) y = _
  have hsub : ContDiffOn ℝ (j+1 : ℕ) (f - fun _ : E ↦ center) O := hf.sub contDiffOn_const
  rw [affine_material_source_jet hO (j+1) hsub a s y hy,
    iteratedFDeriv_sub_apply hfAt (contDiffAt_const (c := center)), iteratedFDeriv_succ_const,
    Pi.zero_apply, sub_zero, smul_smul]

/-- The derivative of order `j+1` in the centered material chart costs the
physical derivative times exactly `s^j`. -/
theorem centered_material_jet {O : Set E} (hO : IsOpen O) {f : E → F} (j : ℕ)
    (hf : ContDiffOn ℝ (j + 1 : ℕ) f O) (a : E) (center : F) (s : ℝ) (hs : s ≠ 0) (y : E)
    (hy : a + s • y ∈ O) :
    iteratedFDeriv ℝ (j+1) (fun z ↦ s⁻¹ • (f (a + s • z) - center)) y =
      s^j • iteratedFDeriv ℝ (j+1) f (a + s • y) := by
  rw [centered_material_jet_factors hO j hf a center s y hy, pow_succ', ← mul_assoc,
    inv_mul_cancel₀ hs, one_mul]

/-- Exact operator norm on a fixed physical chart component. -/
theorem norm_centered_material_jet {O : Set E} (hO : IsOpen O) {f : E → F} (j : ℕ)
    (hf : ContDiffOn ℝ (j + 1 : ℕ) f O) (a : E) (center : F) (s : ℝ) (hs : s ≠ 0) (y : E)
    (hy : a + s • y ∈ O) :
    ‖iteratedFDeriv ℝ (j+1) (fun z ↦ s⁻¹ • (f (a + s • z) - center)) y‖ =
      |s|^j * ‖iteratedFDeriv ℝ (j+1) f (a + s • y)‖ := by
  rw [centered_material_jet hO j hf a center s hs y hy, norm_smul, Real.norm_eq_abs, abs_pow]

/-- The physical position and every derivative of the same increment carry
the ambient factor `s μ` and one inverse source factor for each input. -/
theorem physical_increment_jet_factors {O : Set E} (hO : IsOpen O) {V : E → F} (k : ℕ)
    (hV : ContDiffOn ℝ k V O) (a : E) (s μ : ℝ) (x : E)
    (hx : s⁻¹ • (x - a) ∈ O) :
    iteratedFDeriv ℝ k (fun z ↦ (s * μ) • V (s⁻¹ • (z - a))) x =
      ((s * μ) * (s⁻¹)^k) • iteratedFDeriv ℝ k V (s⁻¹ • (x - a)) := by
  let b := -(s⁻¹ • a)
  have hpoint (z : E) : b + s⁻¹ • z = s⁻¹ • (z - a) := by
    rw [smul_sub, sub_eq_add_neg, add_comm]
  have hin : b + s⁻¹ • x ∈ O := (hpoint x).symm ▸ hx
  have hc : ContDiffAt ℝ k (fun z : E ↦ b + s⁻¹ • z) x :=
    contDiffAt_const.add (contDiffAt_id.const_smul s⁻¹)
  have hVAt : ContDiffAt ℝ k (fun z : E ↦ V (b + s⁻¹ • z)) x :=
    (hV.contDiffAt (hO.mem_nhds hin)).comp x hc
  have hfun : (fun z : E ↦ (s * μ) • V (s⁻¹ • (z - a))) =
      fun z : E ↦ (s * μ) • V (b + s⁻¹ • z) := by
    funext z
    rw [hpoint]
  rw [hfun, iteratedFDeriv_const_smul_apply' (a := s * μ) hVAt,
    affine_material_source_jet hO k hV b s⁻¹ x hin, hpoint, smul_smul]

/-- In physical coordinates the derivative of order `j+1` gains the exact
factor `μ (s⁻¹)^j`. -/
theorem physical_increment_jet {O : Set E} (hO : IsOpen O) {V : E → F} (j : ℕ)
    (hV : ContDiffOn ℝ (j + 1 : ℕ) V O) (a : E) (s μ : ℝ) (hs : s ≠ 0) (x : E)
    (hx : s⁻¹ • (x - a) ∈ O) :
    iteratedFDeriv ℝ (j+1) (fun z ↦ (s * μ) • V (s⁻¹ • (z - a))) x =
      (μ * (s⁻¹)^j) • iteratedFDeriv ℝ (j+1) V (s⁻¹ • (x - a)) := by
  have hscalar : (s * μ) * (s⁻¹)^(j+1) = μ * (s⁻¹)^j := by
    calc
      _ = μ * ((s * s⁻¹) * (s⁻¹)^j) := by rw [pow_succ']; ac_rfl
      _ = _ := by rw [mul_inv_cancel₀ hs, one_mul]
  rw [physical_increment_jet_factors hO (j+1) hV a s μ x hx, hscalar]

/-- The physical width is `|s| δ`. At corresponding points, every weighted
grade of the physical increment, including its position, has the same
ambient factor `|s μ|`. -/
theorem weighted_physical_increment_jet {O : Set E} (hO : IsOpen O) {V : E → F} (k : ℕ)
    (hV : ContDiffOn ℝ k V O) (a : E) (s μ δ : ℝ) (hs : s ≠ 0) (x : E)
    (hx : s⁻¹ • (x - a) ∈ O) :
    (|s| * δ)^k * ‖iteratedFDeriv ℝ k (fun z ↦ (s * μ) • V (s⁻¹ • (z - a))) x‖ =
      |s * μ| * (δ^k * ‖iteratedFDeriv ℝ k V (s⁻¹ • (x - a))‖) := by
  rw [physical_increment_jet_factors hO k hV a s μ x hx, norm_smul, Real.norm_eq_abs,
    abs_mul (s * μ), abs_pow, abs_inv, mul_pow]
  have hunit : |s|^k * (|s|⁻¹)^k = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (abs_ne_zero.mpr hs), one_pow]
  calc
    _ = (|s|^k * (|s|⁻¹)^k) * (|s * μ| * (δ^k * ‖iteratedFDeriv ℝ k V (s⁻¹ • (x - a))‖)) := by
      ring
    _ = _ := by rw [hunit, one_mul]

#print axioms affine_material_source_jet
#print axioms centered_material_jet_factors
#print axioms centered_material_jet
#print axioms norm_centered_material_jet
#print axioms physical_increment_jet_factors
#print axioms physical_increment_jet
#print axioms weighted_physical_increment_jet

end CriticalEmbedding.Correction.Phase1
