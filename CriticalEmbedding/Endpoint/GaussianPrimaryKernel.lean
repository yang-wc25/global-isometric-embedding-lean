import CriticalEmbedding.Endpoint.MaterialTaylorTube
import GlobalEmbedding.Paper.IncrementsOscillatoryFirstJet
import GlobalEmbedding.Paper.CollarGaussianNormalizedTail
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module

/-!
# The material Hermitian kernel of a Gaussian primary

The positions below use one real phase, spatial envelope scale `d` and
wavelength `d²`. Both envelopes can be vector valued. Their derivatives
therefore include derivatives of a frame, a window, a polynomial or a
chirp included in them. Removing the real phase after differentiating the
two positions gives an explicit smooth extension at zero width.

On a fixed compact material class a compactly supported window in the
rescaled spatial variable gives integrable majorants at every requested
mixed order. The price in that assertion depends on the chosen window.
The uncut constant-envelope case has a separate global Gaussian estimate.
-/

noncomputable section

open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper
open scoped Topology ContDiff BigOperators Classical

namespace CriticalEmbedding.Endpoint.GaussianPrimary

variable {n N : ℕ}
local notation "X" => E n
local notation "V" => E N

/-- The square root of the isotropic spatial Gaussian in the Hermitian
mean. No normalization of the center or of the angular measure is hidden
in this factor. -/
def envelope (y : X) : ℝ := Real.exp ((-(1/2 : ℝ)) * ‖y‖^2)

theorem envelope_smooth : ContDiff ℝ ∞ (envelope (n := n)) := by
  unfold envelope
  have hsq : ContDiff ℝ ∞ (fun y : X => ‖y‖ ^ 2) := by
    have heq : (fun y : X => ‖y‖ ^ 2) = fun y : X => inner ℝ y y :=
      funext fun y => (real_inner_self_eq_norm_sq y).symm
    rw [heq]
    exact (contDiff_id (E := X)).inner ℝ contDiff_id
  exact (contDiff_const.mul hsq).exp

theorem envelope_sq (y : X) : envelope y ^ 2 = Real.exp (-‖y‖^2) := by
  rw [envelope,pow_two,← Real.exp_add]
  congr 1
  ring

theorem envelope_derivative (y u : X) :
    fderiv ℝ envelope y u = -envelope y * inner ℝ y u := by
  have h := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (-(1/2 : ℝ))).exp
  change HasFDerivAt envelope _ y at h
  rw [h.fderiv]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,innerSL_apply_apply]
  unfold envelope
  ring

def offset (z : X) (d : ℝ) (x : X) : X := d⁻¹ • (x-z)

theorem offset_centered {d : ℝ} (hd : d ≠ 0) (z y : X) :
    offset z d (z + d • y) = y := by
  simp [offset,smul_smul,hd]

private theorem offset_hasFDeriv (z : X) (d : ℝ) (x : X) :
    HasFDerivAt (offset z d) (d⁻¹ • ContinuousLinearMap.id ℝ X) x := by
  exact ((hasFDerivAt_id x).sub_const z).const_smul d⁻¹

def phase (ξ : X →L[ℝ] ℝ) (z x : X) : ℝ := ξ (x-z)

private theorem phase_hasFDeriv (ξ : X →L[ℝ] ℝ) (z x : X) :
    HasFDerivAt (phase ξ z) ξ x := by
  have h : HasFDerivAt (phase ξ z) (ξ.comp (ContinuousLinearMap.id ℝ X)) x :=
    ξ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)
  rwa [ContinuousLinearMap.comp_id] at h

/-- A true native position envelope of size `w=d²`. -/
def positionAmplitude (a : X → V) (z : X) (d : ℝ) (x : X) : V :=
  d^2 • (envelope (offset z d x) • a (offset z d x))

/-- The envelope derivative after extracting the common Gaussian. -/
def envelopeRow (a : X → V) (y u : X) : V :=
  fderiv ℝ a y u - inner ℝ y u • a y

private theorem envelopeProduct_derivative (a : X → V) (y u : X)
    (ha : DifferentiableAt ℝ a y) :
    fderiv ℝ (fun t ↦ envelope t • a t) y u = envelope y • envelopeRow a y u := by
  rw [fderiv_fun_smul (envelope_smooth.differentiable (by simp) y) ha]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,envelope_derivative]
  unfold envelopeRow
  module

private theorem amplitude_differentiable (a : X → V) {z x : X} {d : ℝ}
    (ha : DifferentiableAt ℝ a (offset z d x)) :
    DifferentiableAt ℝ (positionAmplitude a z d) x := by
  have h1 : DifferentiableAt ℝ (fun t : X => envelope t • a t) (offset z d x) :=
    (envelope_smooth.differentiable (by simp) (offset z d x)).smul ha
  exact (h1.comp x (offset_hasFDeriv z d x).differentiableAt).const_smul (d ^ 2)

private theorem amplitude_derivative (a : X → V) {d : ℝ} (hd : d ≠ 0) (z y u : X)
    (ha : DifferentiableAt ℝ a y) :
    fderiv ℝ (positionAmplitude a z d) (z+d • y) u =
      (d * envelope y) • envelopeRow a y u := by
  let x := z+d • y
  have hy : offset z d x = y := offset_centered hd z y
  let f := fun t : X ↦ envelope t • a t
  have hf : DifferentiableAt ℝ f (offset z d x) := by
    rw [hy]
    exact (envelope_smooth.differentiable (by simp) y).smul ha
  have h := (hf.hasFDerivAt.comp x (offset_hasFDeriv z d x)).const_smul (d^2)
  change HasFDerivAt (positionAmplitude a z d) _ x at h
  change fderiv ℝ (positionAmplitude a z d) x u = _
  rw [h.fderiv]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    map_smul,hy]
  rw [show fderiv ℝ f y u = _ from envelopeProduct_derivative a y u ha]
  simp only [smul_smul]
  congr 1
  field_simp [hd] <;> ring

/-- The two actual positions before taking any derivative. -/
def realPosition (ξ : X →L[ℝ] ℝ) (a b : X → V) (z : X) (d : ℝ) (x : X) : V :=
  WithLp.toLp 2 fun i : Fin N ↦ (Complex.exp (((phase ξ z x / d^2 : ℝ) : ℂ) * Complex.I) *
    ((positionAmplitude a z d x i : ℂ) + Complex.I * (positionAmplitude b z d x i : ℂ))).re

def imagPosition (ξ : X →L[ℝ] ℝ) (a b : X → V) (z : X) (d : ℝ) (x : X) : V :=
  WithLp.toLp 2 fun i : Fin N ↦ (Complex.exp (((phase ξ z x / d^2 : ℝ) : ℂ) * Complex.I) *
    ((positionAmplitude a z d x i : ℂ) + Complex.I * (positionAmplitude b z d x i : ℂ))).im

def realRow (ξ : X →L[ℝ] ℝ) (a b : X → V) (d : ℝ) (y u : X) : V :=
  d • envelopeRow a y u - ξ u • b y

def imagRow (ξ : X →L[ℝ] ℝ) (a b : X → V) (d : ℝ) (y u : X) : V :=
  d • envelopeRow b y u + ξ u • a y

/-- Differentiation of both positions at the same physical point. The
true envelope rows survive division by the carrier wavelength. -/
theorem position_derivatives (ξ : X →L[ℝ] ℝ) (a b : X → V) {d : ℝ}
    (hd : d ≠ 0) (z y u : X) (ha : DifferentiableAt ℝ a y) (hb : DifferentiableAt ℝ b y) :
    let x := z + d • y
    let t := phase ξ z x / d^2
    let R := realRow ξ a b d y u
    let I := imagRow ξ a b d y u
    fderiv ℝ (realPosition ξ a b z d) x u =
        envelope y • (Real.cos t • R - Real.sin t • I) ∧
      fderiv ℝ (imagPosition ξ a b z d) x u =
        envelope y • (Real.sin t • R + Real.cos t • I) := by
  let x := z + d • y
  have hy : offset z d x = y := offset_centered hd z y
  have p := phase_hasFDeriv ξ z x
  have pa : DifferentiableAt ℝ (positionAmplitude a z d) x :=
    amplitude_differentiable a (by rwa [hy])
  have pb : DifferentiableAt ℝ (positionAmplitude b z d) x :=
    amplitude_differentiable b (by rwa [hy])
  have r := increments_scaled_oscillatory_first_jet (phase ξ z) (d^2)
    (positionAmplitude a z d) (positionAmplitude b z d) x u p.differentiableAt pa pb
  have i := increments_scaled_oscillatory_im_first_jet (phase ξ z) (d^2)
    (positionAmplitude a z d) (positionAmplitude b z d) x u p.differentiableAt pa pb
  have der (f : X → V) (hf : DifferentiableAt ℝ f y) :
      fderiv ℝ (positionAmplitude f z d) x u = (d * envelope y) • envelopeRow f y u :=
    amplitude_derivative f hd z y u hf
  have val (f : X → V) : positionAmplitude f z d x = d^2 • (envelope y • f y) := by
    simp only [positionAmplitude,hy]
  have cancel : (ξ u / d^2) * d^2 = ξ u := div_mul_cancel₀ _ (pow_ne_zero _ hd)
  constructor
  · apply r.trans
    rw [p.fderiv,der a ha,der b hb,val a,val b]
    unfold realRow imagRow
    generalize hq : ξ u / d^2 = q at cancel ⊢
    rw [← cancel]
    module
  · apply i.trans
    rw [p.fderiv,der a ha,der b hb,val a,val b]
    unfold realRow imagRow
    generalize hq : ξ u / d^2 = q at cancel ⊢
    rw [← cancel]
    module

/-- The full extension. It contains no quotient by the width. -/
def kernel (ξ : X →L[ℝ] ℝ) (a b : X → V) (d : ℝ) (y u v : X) : ℝ :=
  (1/2 : ℝ) * Real.exp (-‖y‖^2) *
    (inner ℝ (realRow ξ a b d y u) (realRow ξ a b d y v) +
      inner ℝ (imagRow ξ a b d y u) (imagRow ξ a b d y v))

theorem actual_hermitian (ξ : X →L[ℝ] ℝ) (a b : X → V) {d : ℝ}
    (hd : d ≠ 0) (z y u v : X) (ha : DifferentiableAt ℝ a y) (hb : DifferentiableAt ℝ b y) :
    let x := z + d • y
    let R := fderiv ℝ (realPosition ξ a b z d) x
    let I := fderiv ℝ (imagPosition ξ a b z d) x
    (1/2 : ℝ) * (inner ℝ (R u) (R v) + inner ℝ (I u) (I v)) = kernel ξ a b d y u v := by
  dsimp only
  obtain ⟨ru,iu⟩ := position_derivatives ξ a b hd z y u ha hb
  obtain ⟨rv,iv⟩ := position_derivatives ξ a b hd z y v ha hb
  rw [ru,rv,iu,iv,kernel,← envelope_sq]
  simp only [real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right,
    inner_add_left,inner_add_right]
  linear_combination (norm := ring_nf)
    (envelope y ^ 2 / 2 * (inner ℝ (realRow ξ a b d y u) (realRow ξ a b d y v) +
      inner ℝ (imagRow ξ a b d y u) (imagRow ξ a b d y v))) *
    Real.sin_sq_add_cos_sq (phase ξ z (z + d • y) / d^2)

theorem zero_width (ξ : X →L[ℝ] ℝ) (a b : X → V) (y u v : X) :
    kernel ξ a b 0 y u v = (1/2 : ℝ) * Real.exp (-‖y‖^2) *
      (‖a y‖^2 + ‖b y‖^2) * ξ u * ξ v := by
  simp only [kernel,realRow,imagRow,zero_smul,zero_sub,zero_add,inner_neg_left,
    inner_neg_right,neg_neg,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring


/-- There is no cutoff or angular regularity assumption in this
noncompact spatial majorant. -/
def quadraticGaussian (y : X) : ℝ := (1+‖y‖^2) * Real.exp (-‖y‖^2)

theorem quadraticGaussian_pos (y : X) : 0 < quadraticGaussian y := by
  unfold quadraticGaussian
  positivity

theorem quadraticGaussian_integrable (n : ℕ) :
    Integrable (quadraticGaussian (n := n)) := by
  let c := (Real.pi * 2) ^ (-(n : ℝ)/2)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have h := ((collar_gaussian_normalized_tail n).1 2 (by norm_num)).2.1
  have base : Integrable (fun y : E n ↦ Real.exp (-‖y‖^2 / 2)) := by
    convert h.const_mul c⁻¹ using 1
    ext y
    change Real.exp (-‖y‖^2/2) = c⁻¹ * (c * Real.exp (-‖y‖^2/2))
    rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  apply (base.const_mul 2).mono'
  · exact (show Continuous (quadraticGaussian (n := n)) by unfold quadraticGaussian; fun_prop).aestronglyMeasurable
  · apply ae_of_all
    intro y
    rw [Real.norm_eq_abs,abs_of_pos (quadraticGaussian_pos y)]
    let s := ‖y‖^2
    have hin : 1 + s ≤ 2 * Real.exp (s/2) := by linarith [Real.add_one_le_exp (s/2)]
    change (1+s)*Real.exp (-s) ≤ 2*Real.exp (-s/2)
    calc
      _ ≤ (2*Real.exp (s/2))*Real.exp (-s) :=
        mul_le_mul_of_nonneg_right hin (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2; ring

/-- No cutoffs are needed for the constant polarization. The second
term is the derivative of the Gaussian in the true position. -/
theorem constant_kernel (ξ : X →L[ℝ] ℝ) (B : V) (d : ℝ) (y u v : X) :
    kernel ξ (fun _ ↦ B) (fun _ ↦ 0) d y u v =
      (1/2 : ℝ) * ‖B‖^2 * Real.exp (-‖y‖^2) *
        (ξ u * ξ v + d^2 * inner ℝ y u * inner ℝ y v) := by
  simp only [kernel,realRow,imagRow,envelopeRow,fderiv_fun_const,Pi.zero_apply,zero_apply,smul_zero,
    zero_sub,sub_zero,zero_add,smul_neg,neg_zero,inner_neg_left,inner_neg_right,neg_neg,
    real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

theorem constant_kernel_bound (ξ : X →L[ℝ] ℝ) (B : V) {d : ℝ} (hd : |d| ≤ 1)
    (y u v : X) :
    |kernel ξ (fun _ ↦ B) (fun _ ↦ 0) d y u v| ≤
      ((1/2 : ℝ)*‖B‖^2*(1+‖ξ‖^2)*‖u‖*‖v‖) * quadraticGaussian y := by
  have hu : |ξ u| ≤ ‖ξ‖*‖u‖ := ξ.le_opNorm u
  have hv : |ξ v| ≤ ‖ξ‖*‖v‖ := ξ.le_opNorm v
  have hξ := mul_le_mul hu hv (abs_nonneg _) (by positivity)
  have hy := mul_le_mul (abs_real_inner_le_norm y u) (abs_real_inner_le_norm y v)
    (abs_nonneg _) (by positivity)
  have dd : d^2 ≤ 1 := by
    have h := abs_le.mp hd
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ 1+d by linarith [h.1])]
  have hterm : |d^2 * inner ℝ y u * inner ℝ y v| ≤ (‖y‖*‖u‖)*(‖y‖*‖v‖) := by
    rw [mul_assoc,abs_mul,abs_of_nonneg (sq_nonneg d),abs_mul]
    exact (mul_le_mul_of_nonneg_right dd (by positivity)).trans (by simpa using hy)
  have full := (abs_add_le (ξ u*ξ v) (d^2*inner ℝ y u*inner ℝ y v)).trans
    (add_le_add (by simpa only [abs_mul] using hξ) hterm)
  have monotone : (‖ξ‖*‖u‖)*(‖ξ‖*‖v‖)+(‖y‖*‖u‖)*(‖y‖*‖v‖) ≤
      (1+‖ξ‖^2)*‖u‖*‖v‖*(1+‖y‖^2) := by
    nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg v),
      mul_nonneg (mul_nonneg (sq_nonneg ‖ξ‖) (sq_nonneg ‖y‖))
        (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
  rw [constant_kernel,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ (1/2 : ℝ) * ‖B‖^2 * Real.exp (-‖y‖^2))]
  calc
    _ ≤ ((1/2 : ℝ)*‖B‖^2*Real.exp (-‖y‖^2)) *
        ((1+‖ξ‖^2)*‖u‖*‖v‖*(1+‖y‖^2)) :=
      mul_le_mul_of_nonneg_left (full.trans monotone) (by positivity)
    _ = _ := by unfold quadraticGaussian; ring

section Families

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "T" => (ℝ × P) × X

/-- Material width, center/angle parameters and offset are independent
variables. The partial spatial derivative holds the other two fixed. -/
def familyKernel (ξ : P → X →L[ℝ] ℝ) (a b : T → V) (u v : X) (p : T) : ℝ :=
  kernel (ξ p.1.2) (fun y ↦ a (p.1,y)) (fun y ↦ b (p.1,y)) p.1.1 p.2 u v

private theorem familyEnvelopeRow_smooth (a : T → V) (ha : ContDiff ℝ ∞ a) (u : X) :
    ContDiff ℝ ∞ fun p : T ↦ envelopeRow (fun y ↦ a (p.1,y)) p.2 u := by
  have partialRow : ContDiff ℝ ∞ (Function.uncurry fun (p : T) (y : X) ↦ a (p.1,y)) :=
    ha.comp (by fun_prop)
  have derivative : ContDiff ℝ ∞ (fun p : T ↦ fderiv ℝ (fun y ↦ a (p.1,y)) p.2 u) :=
    partialRow.fderiv_apply contDiff_snd contDiff_const (by simp)
  unfold envelopeRow
  exact derivative.sub (((contDiff_snd.inner ℝ contDiff_const)).smul ha)

theorem familyKernel_smooth (ξ : P → X →L[ℝ] ℝ) (a b : T → V) (u v : X)
    (hξ : ContDiff ℝ ∞ ξ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (familyKernel ξ a b u v) := by
  have dir (w : X) : ContDiff ℝ ∞ fun p : T ↦ ξ p.1.2 w :=
    (hξ.comp (contDiff_snd.comp contDiff_fst)).clm_apply contDiff_const
  have rr (w : X) : ContDiff ℝ ∞ fun p : T ↦
      realRow (ξ p.1.2) (fun y ↦ a (p.1,y)) (fun y ↦ b (p.1,y)) p.1.1 p.2 w :=
    ((contDiff_fst.comp contDiff_fst).smul (familyEnvelopeRow_smooth a ha w)).sub ((dir w).smul hb)
  have ii (w : X) : ContDiff ℝ ∞ fun p : T ↦
      imagRow (ξ p.1.2) (fun y ↦ a (p.1,y)) (fun y ↦ b (p.1,y)) p.1.1 p.2 w :=
    ((contDiff_fst.comp contDiff_fst).smul (familyEnvelopeRow_smooth b hb w)).add ((dir w).smul ha)
  unfold familyKernel kernel
  have hsq : ContDiff ℝ ∞ (fun p : T ↦ ‖p.2‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using contDiff_snd.inner ℝ contDiff_snd
  have hgauss : ContDiff ℝ ∞ (fun p : T ↦ (1 / 2 : ℝ) * Real.exp (-‖p.2‖ ^ 2)) :=
    contDiff_const.mul hsq.neg.exp
  exact hgauss.mul (((rr u).inner ℝ (rr v)).add ((ii u).inner ℝ (ii v)))

/-- Every mixed derivative has a joint extension across width zero,
including the envelope and angular derivatives present in the data. -/
theorem familyKernel_mixedJet (ξ : P → X →L[ℝ] ℝ) (a b : T → V) (u v : X)
    (hξ : ContDiff ℝ ∞ ξ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (j : ℕ) :
    ContDiff ℝ ∞ (iteratedFDeriv ℝ j (familyKernel ξ a b u v)) :=
  (familyKernel_smooth ξ a b u v hξ ha hb).iteratedFDeriv_right (by simp)

/-- A literal finite transport amplitude multiplied by the actual spatial
cutoff. Any smooth slow factors or transported chirps in the coefficients
are differentiated along with the rest of the position. -/
def finiteAmplitude {J : Type*} [Fintype J] (χ : X → ℝ) (grade : J → ℕ)
    (piece : J → T → V) (p : T) : V :=
  χ p.2 • ∑ j, p.1.1^(grade j) • piece j p

theorem finiteAmplitude_smooth {J : Type*} [Fintype J] (χ : X → ℝ) (grade : J → ℕ)
    (piece : J → T → V) (hχ : ContDiff ℝ ∞ χ) (reg : ∀ j, ContDiff ℝ ∞ (piece j)) :
    ContDiff ℝ ∞ (finiteAmplitude χ grade piece) := by
  unfold finiteAmplitude
  apply (hχ.comp contDiff_snd).smul
  exact ContDiff.sum fun j _ ↦ ((contDiff_fst.comp contDiff_fst).pow (grade j)).smul (reg j)

theorem finiteAmplitude_off {J : Type*} [Fintype J] (χ : X → ℝ) (grade : J → ℕ)
    (piece : J → T → V) {p : T} (hp : p.2 ∉ tsupport χ) :
    (fun t : X ↦ finiteAmplitude χ grade piece (p.1,t)) =ᶠ[𝓝 p.2] fun _ ↦ 0 := by
  filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hp] with y hy
  have zero := image_eq_zero_of_notMem_tsupport hy
  simp only [finiteAmplitude,zero,zero_smul]

theorem finiteKernel_off {J : Type*} [Fintype J] (ξ : P → X →L[ℝ] ℝ)
    (χ : X → ℝ) (grade : J → ℕ) (a b : J → T → V) (u v : X) {p : T}
    (hp : p.2 ∉ tsupport χ) :
    familyKernel ξ (finiteAmplitude χ grade a) (finiteAmplitude χ grade b) u v p = 0 := by
  have za := finiteAmplitude_off χ grade a (p := p) hp
  have zb := finiteAmplitude_off χ grade b (p := p) hp
  have da := za.fderiv_eq (𝕜 := ℝ)
  have db := zb.fderiv_eq (𝕜 := ℝ)
  simp only [fderiv_fun_const,Pi.zero_apply] at da db
  simp [familyKernel,kernel,realRow,imagRow,envelopeRow,da,db,za.self_of_nhds,zb.self_of_nhds]

/-- A single price is fixed for the *whole* original compact parameter
and width class, all offsets and all orders through m. Compact support is
used only of the explicit cutoff in the positions. At its boundary the
joint continuous jets are retained. No derivative bound is an input. -/
theorem finite_kernel_jet_majorant {J : Type*} [Fintype J] (ξ : P → X →L[ℝ] ℝ)
    (χ : X → ℝ) (grade : J → ℕ) (a b : J → T → V) (u v : X)
    (hξ : ContDiff ℝ ∞ ξ) (hχ : ContDiff ℝ ∞ χ) (support : HasCompactSupport χ)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hb : ∀ j, ContDiff ℝ ∞ (b j))
    (weight : T → ℝ) (hw : ContDiff ℝ ∞ weight)
    (K : Set P) (hK : IsCompact K) (cap : ℝ) (m : ℕ) :
    let f := fun t : T ↦ weight t * familyKernel ξ (finiteAmplitude χ grade a) (finiteAmplitude χ grade b) u v t
    ∃ C > 0, Integrable (fun y : X ↦ C * quadraticGaussian y) ∧
      ∀ d ∈ Icc (-cap) cap, ∀ p ∈ K, ∀ y : X, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j f ((d,p),y)‖ ≤ C * quadraticGaussian y := by
  intro f
  have smooth : ContDiff ℝ ∞ f := hw.mul (familyKernel_smooth ξ _ _ u v hξ
    (finiteAmplitude_smooth χ grade a hχ ha) (finiteAmplitude_smooth χ grade b hχ hb))
  let W := (Icc (-cap) cap ×ˢ K) ×ˢ tsupport χ
  have compact : IsCompact W := (isCompact_Icc.prod hK).prod support
  have paid (i : Fin (m+1)) := compact.exists_bound_of_continuousOn
    (f := fun t : T ↦ ‖iteratedFDeriv ℝ i.val f t‖ / quadraticGaussian t.2)
    (show ContinuousOn _ W from
      (((smooth.iteratedFDeriv_right (m := ∞) (i := i.val) (by simp)).continuous.norm).div
        (by unfold quadraticGaussian; fun_prop) (fun x ↦ (quadraticGaussian_pos x.2).ne')).continuousOn)
  choose bound boundAt using paid
  let C := 1 + ∑ i, |bound i|
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,(quadraticGaussian_integrable n).const_mul C,?_⟩
  intro d hd p hp y j hj
  let t : T := ((d,p),y)
  by_cases hit : y ∈ tsupport χ
  · let i : Fin (m+1) := ⟨j,by omega⟩
    have h := boundAt i t ⟨⟨hd,hp⟩,hit⟩
    have hi := Finset.single_le_sum (f := fun j ↦ |bound j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    apply (div_le_iff₀ (quadraticGaussian_pos y)).mp
    change ‖iteratedFDeriv ℝ i.val f t‖/quadraticGaussian t.2 ≤ C
    apply (le_abs_self _).trans
    exact h.trans (by dsimp [C]; linarith [le_abs_self (bound i)])
  · have loc : ∀ᶠ s : T in 𝓝 t, s.2 ∉ tsupport χ :=
      continuous_snd.continuousAt ((isClosed_tsupport χ).isOpen_compl.mem_nhds (show t.2 ∈ (tsupport χ)ᶜ from hit))
    have van : f =ᶠ[𝓝 t] (fun _ ↦ 0) :=
      loc.mono fun s hs ↦ by dsimp only [f]; rw [finiteKernel_off ξ χ grade a b u v hs,mul_zero]
    have zero := (van.iteratedFDeriv ℝ j).self_of_nhds
    change ‖iteratedFDeriv ℝ j f t‖ ≤ _
    rw [zero,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
    exact mul_nonneg hC.le (quadraticGaussian_pos y).le

end Families

section QuadraticPhase

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "T" => (ℝ × P) × X
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ

/-- Real and imaginary parts after inserting the actual complex
quadratic phase. The exponential ratio changes the common isotropic
factor of the position to its prescribed damping form q. No derivative
of the quadratic phase is frozen in this operation. -/
def chirpedPiece (imag : Bool) (q h : Form) (a b : V) (y : X) : V :=
  let e := Real.exp ((‖y‖^2-q y y)/2)
  let t := h y y/2
  e • (if imag then Real.sin t • a + Real.cos t • b
    else Real.cos t • a - Real.sin t • b)

theorem chirpedPiece_smooth (imag : Bool) (q h : T → Form) (a b : T → V)
    (hq : ContDiff ℝ ∞ q) (hh : ContDiff ℝ ∞ h) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun p : T ↦ chirpedPiece imag (q p) (h p) (a p) (b p) p.2) := by
  have qc := (hq.clm_apply contDiff_snd).clm_apply contDiff_snd
  have hc := (hh.clm_apply contDiff_snd).clm_apply contDiff_snd
  have hsq : ContDiff ℝ ∞ (fun p : T ↦ ‖p.2‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using contDiff_snd.inner ℝ contDiff_snd
  have hexp : ContDiff ℝ ∞ (fun p : T ↦ Real.exp ((‖p.2‖ ^ 2 - q p p.2 p.2) / 2)) :=
    ((hsq.sub qc).div_const 2).exp
  have hcos : ContDiff ℝ ∞ (fun p : T ↦ Real.cos (h p p.2 p.2 / 2)) := (hc.div_const 2).cos
  have hsin : ContDiff ℝ ∞ (fun p : T ↦ Real.sin (h p p.2 p.2 / 2)) := (hc.div_const 2).sin
  cases imag
  · change ContDiff ℝ ∞ (fun p : T => Real.exp ((‖p.2‖ ^ 2 - q p p.2 p.2) / 2) •
      (Real.cos (h p p.2 p.2 / 2) • a p - Real.sin (h p p.2 p.2 / 2) • b p))
    exact hexp.smul ((hcos.smul ha).sub (hsin.smul hb))
  · change ContDiff ℝ ∞ (fun p : T => Real.exp ((‖p.2‖ ^ 2 - q p p.2 p.2) / 2) •
      (Real.sin (h p p.2 p.2 / 2) • a p + Real.cos (h p p.2 p.2 / 2) • b p))
    exact hexp.smul ((hsin.smul ha).add (hcos.smul hb))

private theorem chirped_damping (q : Form) (y : X) :
    envelope y * Real.exp ((‖y‖^2-q y y)/2) = Real.exp (-(q y y)/2) := by
  rw [envelope,← Real.exp_add]
  congr 1
  ring

/-- Identification with the requested anisotropic Gaussian and chirp
already holds for the two positions, before GE takes their derivatives. -/
theorem chirped_amplitude (imag : Bool) (q h : Form) (a b : X → V)
    {d : ℝ} (hd : d ≠ 0) (z y : X) :
    positionAmplitude (fun t ↦ chirpedPiece imag q h (a t) (b t) t) z d (z+d • y) =
      (d^2 * Real.exp (-(q y y)/2)) •
        (if imag then Real.sin (h y y/2) • a y + Real.cos (h y y/2) • b y
        else Real.cos (h y y/2) • a y - Real.sin (h y y/2) • b y) := by
  simp only [positionAmplitude,offset_centered hd,chirpedPiece,smul_smul,← mul_assoc]
  rw [mul_assoc,chirped_damping]

/-- The leading slot contains the actual damping form q. The real
quadratic chirp cancels from this Hermitian slot alone. -/
theorem chirped_zero_width (ξ : X →L[ℝ] ℝ) (q h : Form) (a b : X → V) (y u v : X) :
    kernel ξ (fun t ↦ chirpedPiece false q h (a t) (b t) t)
      (fun t ↦ chirpedPiece true q h (a t) (b t) t) 0 y u v =
      (1/2 : ℝ)*Real.exp (-(q y y))*(‖a y‖^2+‖b y‖^2)*ξ u*ξ v := by
  let e := Real.exp ((‖y‖^2-q y y)/2)
  let t := h y y/2
  have gram : ‖chirpedPiece false q h (a y) (b y) y‖^2 +
      ‖chirpedPiece true q h (a y) (b y) y‖^2 = e^2*(‖a y‖^2+‖b y‖^2) := by
    change ‖e • (Real.cos t • a y-Real.sin t • b y)‖^2 +
      ‖e • (Real.sin t • a y+Real.cos t • b y)‖^2 = _
    simp only [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_add_left,
      inner_add_right,real_inner_smul_left,real_inner_smul_right]
    linear_combination (norm := ring_nf) (e^2*(inner ℝ (a y) (a y)+inner ℝ (b y) (b y))) *
      Real.sin_sq_add_cos_sq t
  have damping : Real.exp (-‖y‖^2)*e^2 = Real.exp (-(q y y)) := by
    dsimp only [e]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [zero_width,gram,← damping]
  ring

/-- The majorant for all mixed jets of the actual finite chirped
transport. Its hypotheses concern the two quadratic forms, finite
transport coefficients, weights and cutoff. All are upstream of the
two native velocity derivatives. -/
theorem finite_chirped_jet_majorant {J : Type*} [Fintype J] (ξ : P → X →L[ℝ] ℝ)
    (q h : T → Form) (χ : X → ℝ) (grade : J → ℕ) (a b : J → T → V) (weight : T → ℝ)
    (u v : X) (K : Set P) (hK : IsCompact K) (cap : ℝ) (m : ℕ)
    (hξ : ContDiff ℝ ∞ ξ) (hq : ContDiff ℝ ∞ q) (hh : ContDiff ℝ ∞ h)
    (hχ : ContDiff ℝ ∞ χ) (support : HasCompactSupport χ)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hb : ∀ j, ContDiff ℝ ∞ (b j)) (hw : ContDiff ℝ ∞ weight) :
    let piece := fun imag j (t : T) ↦ chirpedPiece imag (q t) (h t) (a j t) (b j t) t.2
    let f := fun t : T ↦ weight t * familyKernel ξ (finiteAmplitude χ grade (piece false))
      (finiteAmplitude χ grade (piece true)) u v t
    ∃ C > 0, Integrable (fun y : X ↦ C*quadraticGaussian y) ∧
      ∀ d ∈ Icc (-cap) cap, ∀ p ∈ K, ∀ y : X, ∀ j ≤ m, ‖iteratedFDeriv ℝ j f ((d,p),y)‖ ≤ C*quadraticGaussian y := by
  intro piece f
  exact finite_kernel_jet_majorant ξ χ grade (piece false) (piece true) u v hξ hχ support
    (fun j ↦ chirpedPiece_smooth false q h _ _ hq hh (ha j) (hb j))
    (fun j ↦ chirpedPiece_smooth true q h _ _ hq hh (ha j) (hb j)) weight hw K hK cap m

end QuadraticPhase

section SpatialIntegral

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "T" => (ℝ × P) × X

/-- Width differentiation holds the original material parameter and
offset fixed. The vector has product-space norm one even in dimension
zero or for a trivial material parameter space. -/
theorem widthJet_eq (f : T → ℝ) (reg : ContDiff ℝ ∞ f) (p : P) (y : X) (d : ℝ) (j : ℕ) :
    iteratedDeriv j (fun s ↦ f ((s,p),y)) d =
      iteratedFDeriv ℝ j f ((d,p),y) (fun _ ↦ (((1:ℝ),(0:P)),(0:X))) := by
  let w : T := (((1:ℝ),(0:P)),(0:X))
  let A := (ContinuousLinearMap.id ℝ ℝ).smulRight w
  let t : T := (((0:ℝ),p),y)
  let g := fun h : T ↦ f (t+h)
  have path (s : ℝ) : t+A s = ((s,p),y) := by
    simp [t,A,w,ContinuousLinearMap.smulRight_apply,Prod.smul_mk]
  have mapOne : A 1 = w := by simp [A]
  have hg : ContDiff ℝ ∞ g := reg.comp (contDiff_const.add contDiff_id)
  have hfun : (fun s ↦ f ((s,p),y)) = g ∘ A := funext fun s ↦ congrArg f (path s).symm
  change iteratedFDeriv ℝ j (fun s ↦ f ((s,p),y)) d (fun _ ↦ (1:ℝ)) = _
  rw [hfun,A.iteratedFDeriv_comp_right hg d (by simp)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,mapOne,g,iteratedFDeriv_comp_add_left,path,w]

theorem widthJet_bound (f : T → ℝ) (reg : ContDiff ℝ ∞ f) (p : P) (y : X) (d : ℝ) (j : ℕ) :
    ‖iteratedDeriv j (fun s ↦ f ((s,p),y)) d‖ ≤ ‖iteratedFDeriv ℝ j f ((d,p),y)‖ := by
  rw [widthJet_eq f reg p y d j]
  simpa using (iteratedFDeriv ℝ j f ((d,p),y)).le_opNorm (fun _ ↦ (((1:ℝ),(0:P)),(0:X)))

private theorem widthJet_continuous (f : T → ℝ) (reg : ContDiff ℝ ∞ f) (p : P) (d : ℝ) (j : ℕ) :
    Continuous fun y : X ↦ iteratedDeriv j (fun s ↦ f ((s,p),y)) d := by
  simp only [widthJet_eq f reg]
  have hc := (reg.iteratedFDeriv_right (m := ∞) (i := j) (by simp)).continuous
  exact (hc.comp (continuous_const.prodMk continuous_id)).eval continuous_const

/-- Spatial integration of the real two-slot kernel at positive width.
The compact parameters, cutoff and finite depth are fixed before C.
The full Gaussian majorant supplies integrability at every width and
of every coefficient, and pays the integrated Taylor remainder. -/
theorem finite_kernel_integralTaylor {J : Type*} [Fintype J] (ξ : P → X →L[ℝ] ℝ)
    (χ : X → ℝ) (grade : J → ℕ) (a b : J → T → V) (u v : X)
    (hξ : ContDiff ℝ ∞ ξ) (hχ : ContDiff ℝ ∞ χ) (support : HasCompactSupport χ)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hb : ∀ j, ContDiff ℝ ∞ (b j))
    (weight : T → ℝ) (hw : ContDiff ℝ ∞ weight)
    (K : Set P) (hK : IsCompact K) {cap : ℝ} (hc : 0 < cap) (q : ℕ) :
    let f := fun t : T ↦ weight t * familyKernel ξ (finiteAmplitude χ grade a) (finiteAmplitude χ grade b) u v t
    ∃ C > 0, ∀ p ∈ K, ∀ d ∈ Icc 0 cap,
      Integrable (fun y : X ↦ f ((d,p),y)) ∧
      (∀ j ≤ q, Integrable (fun y : X ↦ iteratedDeriv j (fun s ↦ f ((s,p),y)) 0)) ∧
      ‖(∫ y : X, f ((d,p),y)) - ∑ j ∈ Finset.range (q+1),
        (d^j * (j.factorial : ℝ)⁻¹) • (∫ y : X, iteratedDeriv j (fun s ↦ f ((s,p),y)) 0)‖ ≤
        (∫ y : X, C * quadraticGaussian y) * d^(q+1) / (q.factorial : ℝ) := by
  intro f
  have smooth : ContDiff ℝ ∞ f := hw.mul (familyKernel_smooth ξ _ _ u v hξ
    (finiteAmplitude_smooth χ grade a hχ ha) (finiteAmplitude_smooth χ grade b hχ hb))
  obtain ⟨C,hC,major,price⟩ := finite_kernel_jet_majorant ξ χ grade a b u v hξ hχ support ha hb weight hw K hK cap (q+1)
  refine ⟨C,hC,?_⟩
  intro p hp d hd
  have rows {s : ℝ} (hs : s ∈ Icc 0 cap) (y : X) {j : ℕ} (hj : j ≤ q+1) :
      ‖iteratedDeriv j (fun t ↦ f ((t,p),y)) s‖ ≤ C * quadraticGaussian y :=
    (widthJet_bound f smooth p y s j).trans (price s ⟨by linarith [hs.1],hs.2⟩ p hp y j hj)
  have int {s : ℝ} (hs : s ∈ Icc 0 cap) {j : ℕ} (hj : j ≤ q+1) :
      Integrable (fun y : X ↦ iteratedDeriv j (fun t ↦ f ((t,p),y)) s) :=
    major.mono' (widthJet_continuous f smooth p s j).aestronglyMeasurable
      (ae_of_all _ (fun y ↦ rows hs y hj))
  have base : Integrable (fun y : X ↦ f ((d,p),y)) := by
    simpa only [iteratedDeriv_zero] using int hd (j := 0) (by omega)
  have coeff (j : ℕ) (hj : j ≤ q) := int (s := 0) ⟨le_rfl,hc.le⟩ (j := j) (by omega)
  refine ⟨base,coeff,?_⟩
  let approx := fun y : X ↦ materialTaylorPolynomial q (fun s ↦ f ((s,p),y)) d
  have terms (j : ℕ) (hj : j ∈ Finset.range (q+1)) :
      Integrable (fun y : X ↦ (d^j * (j.factorial : ℝ)⁻¹) • iteratedDeriv j (fun s ↦ f ((s,p),y)) 0) := by
    simpa only [smul_eq_mul] using
      (coeff j (by have := Finset.mem_range.mp hj; omega)).const_mul (d ^ j * (j.factorial : ℝ)⁻¹)
  have integralApprox : (∫ y : X, approx y) = _ :=
    calc
      _ = ∑ j ∈ Finset.range (q+1), ∫ y : X, (d^j * (j.factorial : ℝ)⁻¹) •
          iteratedDeriv j (fun s ↦ f ((s,p),y)) 0 := integral_finsetSum _ terms
      _ = ∑ j ∈ Finset.range (q+1), (d^j * (j.factorial : ℝ)⁻¹) •
          (∫ y : X, iteratedDeriv j (fun s ↦ f ((s,p),y)) 0) := by simp only [integral_smul]
  have happroxInt : Integrable approx := integrable_finsetSum _ terms
  rw [← integralApprox, ← integral_sub base happroxInt]
  let scale := d^(q+1)/(q.factorial : ℝ)
  have point (y : X) : ‖f ((d,p),y)-approx y‖ ≤ scale*(C*quadraticGaussian y) := by
    have reg : ContDiff ℝ ∞ (fun s ↦ f ((s,p),y)) := smooth.comp (by fun_prop)
    apply (materialTaylor_remainder (q := q) _ hc (fun t _ ↦ reg.contDiffAt.of_le (by simp))
      (fun t ht ↦ rows ht y le_rfl) hd).trans_eq
    dsimp [scale]
    ring
  apply (norm_integral_le_of_norm_le (major.const_mul scale) (ae_of_all _ point)).trans_eq
  rw [integral_const_mul]
  dsimp [scale]
  ring

end SpatialIntegral

end CriticalEmbedding.Endpoint.GaussianPrimary

namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Correction.Phase1 Convergence Convergence.Smoothing
open GaussianPrimary

section NativeSource

variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {Ω : Type*} [MeasurableSpace Ω]
local notation "X" => E n
local notation "V" => E (criticalDim n)
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
  {D : NormalMeanChart (n := n) S k F e σ}
variable {A : (z : D.domain) → PhysicalMeanCover (n := n) D z.1 z.2 Ω}

/-- The two placement germs are statements about the actual global
positions. They permit compactly supported chart gluing outside the
observed neighborhood. The conclusion concerns the original stress
coordinates and the unaltered weight of the material. -/
theorem MaterialPrimarySource.gaussian_position_reading (L : MaterialPrimarySource A)
    (ξ : X →L[ℝ] ℝ) (a b : X → V) {d : ℝ} (hd : 0 < d) (z y u v : X) (θ : Ω)
    (chart : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,X) ∞ M) (site : z+d • y ∈ e.target)
    (observed : L.observation d z y = z+d • y)
    (real : (L.realPosition d z θ ∘ (e.symm : X → M)) =ᶠ[𝓝 (z+d • y)] GaussianPrimary.realPosition ξ a b z d)
    (imag : (L.imagPosition d z θ ∘ (e.symm : X → M)) =ᶠ[𝓝 (z+d • y)] GaussianPrimary.imagPosition ξ a b z d)
    (ha : DifferentiableAt ℝ a y) (hb : DifferentiableAt ℝ b y) :
    L.transport (L.physicalRepresentative.resolved z y θ d) (D.stress.symm (symmetricSquareProduct X u v)) =
      L.scalar d z y θ * GaussianPrimary.kernel ξ a b d y u v := by
  rw [L.physicalRepresentative_native hd z y θ chart (by rwa [observed]) u v]
  unfold MaterialPrimarySource.nativeKernelSlot
  rw [observed]
  dsimp only
  rw [real.fderiv_eq (𝕜 := ℝ), imag.fderiv_eq (𝕜 := ℝ)]
  exact congrArg (fun h : ℝ ↦ L.scalar d z y θ * h) (actual_hermitian ξ a b hd.ne' z y u v ha hb)

/-- Spatial Taylor expansion of an actual chart-placed, finite, windowed
primary. Only the two position germs, the outer scalar and the material
observation are matched. The zeroth and higher coefficients come from
the same Gaussian envelopes. The native integration domain is precisely
the support of the chosen window. -/
theorem MaterialPrimarySource.placedGaussian_integralTaylor {P J : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype J]
    (L : MaterialPrimarySource A) (K : Set P) (hK : IsCompact K) (center : P → X) (angle : P → Ω)
    (ξ : P → X →L[ℝ] ℝ) (χ : X → ℝ) (grade : J → ℕ) (u v : X)
    (a b : J → (ℝ × P) × X → V) (weight : (ℝ × P) × X → ℝ)
    (hξ : ContDiff ℝ ∞ ξ) (hχ : ContDiff ℝ ∞ χ) (support : HasCompactSupport χ)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hb : ∀ j, ContDiff ℝ ∞ (b j)) (hw : ContDiff ℝ ∞ weight)
    (chart : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,X) ∞ M) {cap : ℝ} (hc : 0 < cap) (q : ℕ)
    (placed : ∀ p ∈ K, ∀ d ∈ Ioc 0 cap, ∀ y ∈ tsupport χ,
      let z := center p
      let θ := angle p
      let ar := fun t ↦ finiteAmplitude χ grade a ((d,p),t)
      let ai := fun t ↦ finiteAmplitude χ grade b ((d,p),t)
      z+d • y ∈ e.target ∧ L.observation d z y = z+d • y ∧ L.scalar d z y θ = weight ((d,p),y) ∧
        ((L.realPosition d z θ ∘ (e.symm : X → M)) =ᶠ[𝓝 (z+d • y)] GaussianPrimary.realPosition (ξ p) ar ai z d) ∧
        ((L.imagPosition d z θ ∘ (e.symm : X → M)) =ᶠ[𝓝 (z+d • y)] GaussianPrimary.imagPosition (ξ p) ar ai z d)) :
    let f := fun t : (ℝ × P) × X ↦ weight t * familyKernel ξ (finiteAmplitude χ grade a)
      (finiteAmplitude χ grade b) u v t
    ∃ C > 0, ∀ p ∈ K, ∀ d ∈ Ioc 0 cap,
      ‖(∫ y : X in tsupport χ, L.transport (L.physicalRepresentative.resolved (center p) y (angle p) d)
          (D.stress.symm (symmetricSquareProduct X u v))) -
        ∑ j ∈ Finset.range (q+1), (d^j * (j.factorial : ℝ)⁻¹) •
          (∫ y : X, iteratedDeriv j (fun s ↦ f ((s,p),y)) 0)‖ ≤
        (∫ y : X, C * quadraticGaussian y) * d^(q+1) / (q.factorial : ℝ) := by
  intro f
  obtain ⟨C,hC,price⟩ := finite_kernel_integralTaylor ξ χ grade a b u v hξ hχ support ha hb weight hw K hK hc q
  refine ⟨C,hC,?_⟩
  intro p hp d hd
  let read := fun y : X ↦ L.transport (L.physicalRepresentative.resolved (center p) y (angle p) d)
    (D.stress.symm (symmetricSquareProduct X u v))
  have eq : (tsupport χ).indicator read = fun y ↦ f ((d,p),y) := by
    funext y
    by_cases hit : y ∈ tsupport χ
    · obtain ⟨site,observed,scalar,real,imag⟩ := placed p hp d hd y hit
      have da : ContDiff ℝ ∞ (fun t : X ↦ finiteAmplitude χ grade a ((d,p),t)) :=
        (finiteAmplitude_smooth χ grade a hχ ha).comp (contDiff_const.prodMk contDiff_id)
      have db : ContDiff ℝ ∞ (fun t : X ↦ finiteAmplitude χ grade b ((d,p),t)) :=
        (finiteAmplitude_smooth χ grade b hχ hb).comp (contDiff_const.prodMk contDiff_id)
      rw [Set.indicator_of_mem hit]
      exact (L.gaussian_position_reading (ξ p) _ _ hd.1 (center p) y u v (angle p) chart site
        observed real imag (da.differentiable (by simp) y) (db.differentiable (by simp) y)).trans
          (by simp only [f,familyKernel,scalar])
    · rw [Set.indicator_of_notMem hit]
      change 0 = weight _ * familyKernel ξ _ _ u v _
      rw [GaussianPrimary.finiteKernel_off ξ χ grade a b u v hit,mul_zero]
  have integralEq : (∫ y : X in tsupport χ, read y) = ∫ y : X, f ((d,p),y) := by
    rw [← integral_indicator (isClosed_tsupport χ).measurableSet,eq]
  change ‖(∫ y : X in tsupport χ, read y)-_‖ ≤ _
  rw [integralEq]
  exact (price p hp d ⟨hd.1.le,hd.2⟩).2.2

/-- At zero width the flat reconstructed polarization is the actual
normal frame and shape coefficient of the same mark. GE's unnormalized
spatial integral supplies its mass. -/
theorem NormalMeanChart.gaussian_leading_integral (D : NormalMeanChart S k F e σ)
    (z u v : X) (m : MeanAngularMark n)
    (mass : m.mass = Real.pi ^ ((n : ℝ)/2)) :
    (∫ y : X, GaussianPrimary.kernel m.direction (fun _ ↦ D.primaryVector z m) (fun _ ↦ 0) 0 y u v) =
      D.primaryIntegrand z m (D.stress.symm (symmetricSquareProduct X u v)) := by
  let c := (1/2 : ℝ)*‖D.primaryVector z m‖^2*(m.direction u * m.direction v)
  have eq (y : X) : GaussianPrimary.kernel m.direction (fun _ ↦ D.primaryVector z m) (fun _ ↦ 0) 0 y u v =
      c*Real.exp (-(1:ℝ)*‖y‖^2) := by
    rw [zero_width]
    simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,neg_one_mul]
    dsimp [c]
    ring
  simp only [eq,integral_const_mul]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm zero_lt_one, D.primaryIntegrand_slot, mass]
  simp only [finrank_euclideanSpace,Fintype.card_fin,div_one]
  dsimp [c]
  ring

/-- In the uncut isotropic packet the complete integrated self mean has
an exact quadratic correction. It is the product of the two envelope
derivatives evaluated in independent directions. Its integral is
absolutely convergent on the entire native Euclidean space. -/
theorem NormalMeanChart.gaussian_actual_integral (D : NormalMeanChart S k F e σ)
    (z u v : X) (m : MeanAngularMark n) (mass : m.mass = Real.pi ^ ((n : ℝ)/2))
    {d : ℝ} (hd : d ≠ 0) :
    let B := D.primaryVector z m
    let R := GaussianPrimary.realPosition m.direction (fun _ ↦ B) (fun _ ↦ 0) z d
    let I := GaussianPrimary.imagPosition m.direction (fun _ ↦ B) (fun _ ↦ 0) z d
    let actual := fun y : X ↦ (1/2 : ℝ) *
      (inner ℝ (fderiv ℝ R (z+d • y) u) (fderiv ℝ R (z+d • y) v) +
       inner ℝ (fderiv ℝ I (z+d • y) u) (fderiv ℝ I (z+d • y) v))
    let correction := fun y : X ↦ (1/2 : ℝ)*‖B‖^2*Real.exp (-‖y‖^2)*inner ℝ y u*inner ℝ y v
    Integrable correction ∧ Integrable actual ∧
      (∫ y : X, actual y) = D.primaryIntegrand z m (D.stress.symm (symmetricSquareProduct X u v)) +
        d^2 * ∫ y : X, correction y := by
  intro B R I actual correction
  let leading := fun y : X ↦ GaussianPrimary.kernel m.direction (fun _ ↦ B) (fun _ ↦ 0) 0 y u v
  have corr : Integrable correction := by
    let c := (1/2 : ℝ)*‖B‖^2*‖u‖*‖v‖
    apply ((quadraticGaussian_integrable n).const_mul c).mono'
    · exact (show Continuous correction by dsimp [correction]; fun_prop).aestronglyMeasurable
    · apply ae_of_all
      intro y
      have hy := mul_le_mul (abs_real_inner_le_norm y u) (abs_real_inner_le_norm y v)
        (abs_nonneg _) (by positivity)
      have he := mul_le_mul_of_nonneg_left hy (by positivity :
        0 ≤ (1/2 : ℝ)*‖B‖^2*Real.exp (-‖y‖^2))
      dsimp only [correction,c,quadraticGaussian]
      rw [Real.norm_eq_abs]
      simp only [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/2),
        abs_of_nonneg (sq_nonneg ‖B‖),abs_of_pos (Real.exp_pos _)]
      have h1 : ‖y‖ * ‖u‖ * (‖y‖ * ‖v‖) = ‖y‖ ^ 2 * (‖u‖ * ‖v‖) := by ring
      have h2 : ‖y‖ ^ 2 ≤ 1 + ‖y‖ ^ 2 := by linarith
      calc
        1 / 2 * ‖B‖ ^ 2 * Real.exp (-‖y‖ ^ 2) * |inner ℝ y u| * |inner ℝ y v|
            = 1 / 2 * ‖B‖ ^ 2 * Real.exp (-‖y‖ ^ 2) * (|inner ℝ y u| * |inner ℝ y v|) := by ring
        _ ≤ 1 / 2 * ‖B‖ ^ 2 * Real.exp (-‖y‖ ^ 2) * (‖y‖ * ‖u‖ * (‖y‖ * ‖v‖)) := he
        _ = 1 / 2 * ‖B‖ ^ 2 * ‖u‖ * ‖v‖ * (‖y‖ ^ 2 * Real.exp (-‖y‖ ^ 2)) := by rw [h1]; ring
        _ ≤ 1 / 2 * ‖B‖ ^ 2 * ‖u‖ * ‖v‖ * ((1 + ‖y‖ ^ 2) * Real.exp (-‖y‖ ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have lead : Integrable leading := by
    apply ((quadraticGaussian_integrable n).const_mul
      ((1/2 : ℝ)*‖B‖^2*(1+‖m.direction‖^2)*‖u‖*‖v‖)).mono'
    · have h : Continuous leading := by
        dsimp only [leading]
        simp only [zero_width]
        fun_prop
      exact h.aestronglyMeasurable
    · exact ae_of_all _ fun y ↦ constant_kernel_bound m.direction B (d := 0) (by simp) y u v
  have same : actual = fun y ↦ leading y+d^2*correction y := by
    funext y
    change (1/2 : ℝ)*(_+_) = _
    rw [actual_hermitian m.direction (fun _ ↦ B) (fun _ ↦ 0) hd z y u v
      (differentiableAt_const B) (differentiableAt_const (0 : V))]
    dsimp only [leading,correction]
    rw [constant_kernel,constant_kernel]
    ring
  rw [same]
  refine ⟨corr,lead.add (corr.const_mul _),?_⟩
  rw [integral_add lead (corr.const_mul _),integral_const_mul]
  exact congrArg (fun h : ℝ ↦ h+d^2*∫ y : X, correction y) (D.gaussian_leading_integral z u v m mass)

end NativeSource
end CriticalEmbedding.Endpoint
end
