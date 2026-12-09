import CriticalEmbedding.Endpoint.GaussianPrimaryKernel
import GlobalEmbedding.Paper.SchwartzLatticeJetBounds
import GlobalEmbedding.Offline.TaylorAlongLine
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Uniform tails of growing Gaussian windows

The cutoff is evaluated at `ρ • y` with `ρ=h^ν`. The parameter ρ is
included among the variables being differentiated. Polynomial factors
are estimated before ρ is chosen. The Gaussian floor is needed only on
the compact material class where the bound is used.
-/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper
open scoped ContDiff Topology SchwartzMap BigOperators Classical

namespace CriticalEmbedding.Endpoint.GaussianPrimary

section Decay
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

private theorem norm_exp_jet (j : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ j Real.exp x‖ = Real.exp x := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have h := congrFun (iteratedDeriv_exp_const_mul j 1) x
  simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos x)] using congrArg norm (by simpa using h :
    iteratedDeriv j Real.exp x = Real.exp x)

/-- Polynomial factors of any prescribed degree are paid by one half
of a positive quadratic damping floor. The constant contains no support
radius. -/
theorem absorb_gaussian_power (N : ℕ) {«λ₀» : ℝ} («hλ» : 0 < «λ₀») (r : ℝ) (hr : 0 ≤ r) :
    (1+r)^N * Real.exp (-«λ₀»*r^2) ≤
      ((N.factorial : ℝ)*Real.exp (1+1/(2*«λ₀»))) * Real.exp (-(«λ₀»/2)*r^2) := by
  have v := Real.pow_div_factorial_le_exp (1 + r) (show 0 ≤ 1+r by linarith) N
  have p : (1+r)^N ≤ (N.factorial : ℝ)*Real.exp (1+r) := by
    have := (div_le_iff₀ (show 0 < (N.factorial : ℝ) by positivity)).mp v
    linarith
  have e : («λ₀»*r-1)^2/(2*«λ₀») = («λ₀»/2)*r^2-r+1/(2*«λ₀») := by
    field_simp [«hλ».ne'] <;> ring
  have ne := div_nonneg (sq_nonneg («λ₀»*r-1)) (show 0 ≤ 2*«λ₀» by positivity)
  have comp : 1+r+(-«λ₀»*r^2) ≤ (1+1/(2*«λ₀»))+(-(«λ₀»/2)*r^2) := by rw [e] at ne; linarith
  apply (mul_le_mul_of_nonneg_right p (Real.exp_pos _).le).trans
  rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr comp) (by positivity)

/-- A product of a polynomially growing amplitude and a decaying
exponential. The growing coefficient is estimated by its real derivatives.
The derivatives of the exponential are taken by the composition bound,
so the exponential itself survives unchanged at every order. -/
private theorem product_exp_jet (A Q : D → ℝ)
    (a : Function.HasTemperateGrowth A) (q : Function.HasTemperateGrowth Q) (j : ℕ) :
    ∃ t : ℕ, ∃ B ≥ 0, ∀ x,
      ‖iteratedFDeriv ℝ j (fun z ↦ A z * Real.exp (-(Q z))) x‖ ≤
        B*(1+‖x‖)^t*Real.exp (-(Q x)) := by
  obtain ⟨k,C,hC,coeff⟩ := a.norm_iteratedFDeriv_le_uniform j
  have qn : Function.HasTemperateGrowth (fun x ↦ -(Q x)) := q.neg
  obtain ⟨l,H,hH,phase⟩ := qn.norm_iteratedFDeriv_le_uniform j
  let B := (∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)) * C * (j.factorial : ℝ) * (1+H)^j
  refine ⟨k+l*j,B,by dsimp [B]; positivity,?_⟩
  intro x
  let D₀ := (1+H)*(1+‖x‖)^l
  have big : 1 ≤ D₀ := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by simp))
  have innerPrice (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ j) :
      ‖iteratedFDeriv ℝ i (fun z ↦ -(Q z)) x‖ ≤ D₀^i := by
    apply (phase i hi x).trans
    calc
      _ ≤ D₀ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := le_self_pow₀ big (by omega)
  have expPrice (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i (fun z ↦ Real.exp (-(Q z))) x‖ ≤
      (j.factorial : ℝ)*Real.exp (-(Q x))*D₀^j := by
    apply (norm_iteratedFDeriv_comp_le (g := Real.exp) (f := fun z ↦ -(Q z)) Real.contDiff_exp qn.1
      (by simp : (i : ℕ∞ω) ≤ ∞) x (C := Real.exp (-(Q x))) (D := D₀)
      (fun s _ ↦ (norm_exp_jet s _).le) (fun s lo h ↦ innerPrice s lo (h.trans hi))).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) (Real.exp_pos _).le)
      (pow_le_pow_right₀ big hi) (pow_nonneg (zero_le_one.trans big) _) (by positivity)
  have reg : ContDiff ℝ ∞ (fun z ↦ Real.exp (-(Q z))) := qn.1.exp
  apply (norm_iteratedFDeriv_mul_le a.1 reg x (by simp : (j : ℕ∞ω) ≤ ∞)).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) *
        (C*(1+‖x‖)^k) * ((j.factorial : ℝ)*Real.exp (-(Q x))*D₀^j) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul (mul_le_mul_of_nonneg_left (coeff i (by have := Finset.mem_range.mp hi; omega) x)
        (by positivity)) (expPrice _ (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ = _ := by
      simp only [← Finset.sum_mul,B,D₀,mul_pow,pow_add,pow_mul]
      ring

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
local notation "X" => E n

/-- Arbitrarily many spatial moments are left available while all joint
orders through m are estimated. Compactness is used for the material
parameters, never for the unbounded offset y. -/
theorem gaussian_mixed_moment (A Q : P × X → ℝ)
    (a : Function.HasTemperateGrowth A) (q : Function.HasTemperateGrowth Q)
    (K : Set P) (hk : IsCompact K) {«λ₀» : ℝ} («hλ» : 0 < «λ₀»)
    (floor : ∀ p ∈ K, ∀ y, «λ₀»*‖y‖^2 ≤ Q (p,y)) (m N : ℕ) :
    ∃ C > 0, ∀ p ∈ K, ∀ y, ∀ j ≤ m,
      ‖y‖^N * ‖iteratedFDeriv ℝ j (fun z ↦ A z * Real.exp (-(Q z))) (p,y)‖ ≤
        C * Real.exp (-(«λ₀»/2)*‖y‖^2) := by
  obtain ⟨L,paid⟩ := hk.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  have single (i : Fin (m+1)) : ∃ C ≥ 0, ∀ p ∈ K, ∀ y,
      ‖y‖^N*‖iteratedFDeriv ℝ i.val (fun z ↦ A z*Real.exp (-(Q z))) (p,y)‖ ≤
        C*Real.exp (-(«λ₀»/2)*‖y‖^2) := by
    obtain ⟨k,B,hB,h⟩ := product_exp_jet A Q a q i.val
    let J := N+k
    let C := B*(1+|L|)^k*((J.factorial : ℝ)*Real.exp (1+1/(2*«λ₀»)))
    refine ⟨C, by dsimp [C]; positivity, ?_⟩
    intro p hp y
    have hp' : ‖p‖ ≤ |L| := (paid p hp).trans (le_abs_self _)
    have xy : 1 + ‖(p,y)‖ ≤ (1+|L|)*(1+‖y‖) := by
      rw [Prod.norm_mk]
      rcases le_total ‖p‖ ‖y‖ with t | t
      · rw [max_eq_right t]; nlinarith [abs_nonneg L,mul_nonneg (abs_nonneg L) (norm_nonneg y)]
      · rw [max_eq_left t]; nlinarith [norm_nonneg y,mul_nonneg (abs_nonneg L) (norm_nonneg y)]
    have gauss := Real.exp_le_exp.mpr (neg_le_neg (floor p hp y))
    have raw : ‖iteratedFDeriv ℝ i.val (fun z ↦ A z*Real.exp (-(Q z))) (p,y)‖ ≤
        B*((1+|L|)*(1+‖y‖))^k*Real.exp (-«λ₀»*‖y‖^2) := by
      apply (h (p,y)).trans
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) xy k) hB)
        (by simpa only [neg_mul] using gauss) (Real.exp_pos _).le (by positivity)
    have move := mul_le_mul (pow_le_pow_left₀ (norm_nonneg y) (by linarith : ‖y‖ ≤ 1+‖y‖) N)
      raw (norm_nonneg _) (by positivity)
    apply move.trans
    calc
      _ = (B*(1+|L|)^k)*((1+‖y‖)^J * Real.exp (-«λ₀»*‖y‖^2)) := by dsimp [J]; rw [mul_pow,pow_add]; ring
      _ ≤ (B*(1+|L|)^k)*(((J.factorial : ℝ)*Real.exp (1+1/(2*«λ₀»)))*Real.exp (-(«λ₀»/2)*‖y‖^2)) :=
        mul_le_mul_of_nonneg_left (absorb_gaussian_power J «hλ» _ (norm_nonneg _)) (by positivity)
      _ = _ := by dsimp [C]; ring
  choose unit positive bound using single
  let C := 1 + ∑ i, unit i
  refine ⟨C, by dsimp [C]; exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => positive i), ?_⟩
  intro p hp y j hj
  let i : Fin (m+1) := ⟨j,by omega⟩
  apply (bound i p hp y).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hi := Finset.single_le_sum (f := unit) (fun i _ ↦ positive i) (Finset.mem_univ i)
  dsimp [C]
  linarith

/-- For an actual exponent with a fixed positive quadratic floor, the
finite-dimensional Gaussian gives the continuum dominator. -/
theorem integrable_floor_gaussian (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : E n ↦ Real.exp (-c*‖y‖^2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hc]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hc) _).ne'

/-- A single concrete polynomial times a positive quadratic Gaussian
defines a Schwartz function on the full native Euclidean space. -/
def polynomialGaussian (A Q : X → ℝ) (a : Function.HasTemperateGrowth A)
    (q : Function.HasTemperateGrowth Q) {«λ₀» : ℝ} («hλ» : 0 < «λ₀») (floor : ∀ y, «λ₀»*‖y‖^2 ≤ Q y) :
    𝓢(X,ℝ) where
  toFun y := A y*Real.exp (-(Q y))
  smooth' := a.1.mul q.1.neg.exp
  decay' N j := by
    obtain ⟨k,B,hB,h⟩ := product_exp_jet A Q a q j
    let t := N+k
    let C := B*((t.factorial : ℝ)*Real.exp (1+1/(2*«λ₀»)))
    refine ⟨C,?_⟩
    intro y
    have raw := (h y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (floor y))) (by positivity))
    have m := mul_le_mul (pow_le_pow_left₀ (norm_nonneg y) (by linarith : ‖y‖ ≤ 1+‖y‖) N)
      raw (norm_nonneg _) (by positivity)
    apply m.trans
    calc
      _ = B*((1+‖y‖)^t*Real.exp (-«λ₀»*‖y‖^2)) := by dsimp [t]; rw [pow_add]; ring
      _ ≤ B*(((t.factorial : ℝ)*Real.exp (1+1/(2*«λ₀»)))*Real.exp (-(«λ₀»/2)*‖y‖^2)) :=
        mul_le_mul_of_nonneg_left (absorb_gaussian_power t «hλ» _ (norm_nonneg _)) hB
      _ ≤ C := by
        have small : Real.exp (-(«λ₀»/2)*‖y‖^2) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos «hλ»).le) (sq_nonneg _))
        dsimp [C]
        nlinarith [mul_nonneg (mul_nonneg hB (show 0 ≤ (t.factorial : ℝ)*Real.exp (1+1/(2*«λ₀»)) by positivity))
          (sub_nonneg.mpr small)]

/-- The periodization majorant is that of the very same Gaussian as the
continuum estimate. Translates cover full norm balls and dimension zero. -/
theorem polynomialGaussian_lattice (A Q : X → ℝ) (a : Function.HasTemperateGrowth A)
    (q : Function.HasTemperateGrowth Q) {«λ₀» : ℝ} («hλ» : 0 < «λ₀») (floor : ∀ y, «λ₀»*‖y‖^2 ≤ Q y)
    (L : Submodule ℤ X) [DiscreteTopology L] (j : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ v : L → ℝ, Summable v ∧ ∀ z : L, ∀ x : X, ‖x‖ ≤ r →
      ‖iteratedFDeriv ℝ j (fun y ↦ A y*Real.exp (-(Q y))) (x+z)‖ ≤ v z :=
  schwartz_lattice_jet_majorant L (polynomialGaussian A Q a q «hλ» floor) j hr

end Decay

section MaterialRows

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n N : ℕ}
local notation "X" => E n
local notation "V" => E N
local notation "T" => (ℝ × P) × X

private theorem growth_derivative {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : D → F} (hf : Function.HasTemperateGrowth f) :
    Function.HasTemperateGrowth (fderiv ℝ f) := by
  refine ⟨hf.1.fderiv_right (by simp),?_⟩
  intro j
  obtain ⟨k,C,h⟩ := hf.2 (j+1)
  exact ⟨k,C,fun x ↦ (norm_iteratedFDeriv_fderiv (𝕜 := ℝ)).trans_le (h x)⟩

private theorem growth_apply {D G F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : D → G →L[ℝ] F} {b : D → G} (ha : Function.HasTemperateGrowth a)
    (hb : Function.HasTemperateGrowth b) : Function.HasTemperateGrowth (fun t ↦ a t (b t)) :=
  (ContinuousLinearMap.apply ℝ F).flip.bilinear_hasTemperateGrowth ha hb

private theorem growth_inner {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {a b : D → V} (ha : Function.HasTemperateGrowth a) (hb : Function.HasTemperateGrowth b) :
    Function.HasTemperateGrowth (fun t ↦ inner ℝ (a t) (b t)) :=
  (innerSL ℝ).bilinear_hasTemperateGrowth ha hb

/-- The norm of this scaled cutoff is never used to set a physical
radius. Its argument is the actual reparametrized offset. -/
def growingCutoff (χ : X → ℝ) (t : T) : ℝ := χ (t.1.1 • t.2)

private theorem growingCutoff_growth (χ : X → ℝ) (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ) :
    Function.HasTemperateGrowth (growingCutoff (P := P) χ) := by
  have r : Function.HasTemperateGrowth (fun t : T ↦ t.1.1) :=
    ((ContinuousLinearMap.fst ℝ ℝ P).comp (ContinuousLinearMap.fst ℝ (ℝ × P) X)).hasTemperateGrowth
  have y : Function.HasTemperateGrowth (fun t : T ↦ t.2) := (ContinuousLinearMap.snd ℝ (ℝ × P) X).hasTemperateGrowth
  exact (hc.hasTemperateGrowth hs).comp (r.smul y)

/-- Evaluate the spatial partial of the original joint amplitude,
leaving the width and material variables fixed. -/
def spatialPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : T → F) (t : T) (u : X) : F := fderiv ℝ f t (0,u)

private theorem spatialPartial_growth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : T → F) (hf : Function.HasTemperateGrowth f) (u : X) :
    Function.HasTemperateGrowth (fun t ↦ spatialPartial f t u) :=
  growth_apply (growth_derivative hf) (.const _)

private theorem spatialPartial_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : T → F) (t : T) (u : X) (hf : DifferentiableAt ℝ f t) :
    fderiv ℝ (fun y ↦ f (t.1,y)) t.2 u = spatialPartial f t u := by
  have h := hf.hasFDerivAt.comp t.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) t.1 t.2)
  exact congrArg (fun a : X →L[ℝ] F ↦ a u) h.fderiv

/-- Relative to the actual anisotropic envelope exp(-Q/2), the real
amplitude derivative is Da - (DQ/2)a. Q is allowed to be a joint
function of every variable. -/
def dampedPartial (Q : T → ℝ) (a : T → V) (t : T) (u : X) : V :=
  spatialPartial a t u - ((1/2 : ℝ)*spatialPartial Q t u) • a t

private theorem dampedPartial_growth (Q : T → ℝ) (a : T → V)
    (q : Function.HasTemperateGrowth Q) (ha : Function.HasTemperateGrowth a) (u : X) :
    Function.HasTemperateGrowth (fun t ↦ dampedPartial Q a t u) :=
  (spatialPartial_growth a ha u).sub
    (((Function.HasTemperateGrowth.const (1/2 : ℝ)).mul (spatialPartial_growth Q q u)).smul ha)

def dampedReal (Q d : T → ℝ) (ξ : T → X →L[ℝ] ℝ) (a b : T → V) (t : T) (u : X) : V :=
  d t • dampedPartial Q a t u - ξ t u • b t

def dampedImag (Q d : T → ℝ) (ξ : T → X →L[ℝ] ℝ) (a b : T → V) (t : T) (u : X) : V :=
  d t • dampedPartial Q b t u + ξ t u • a t

def gramCoefficient (Q d : T → ℝ) (ξ : T → X →L[ℝ] ℝ) (a b : T → V) (u v : X) (t : T) : ℝ :=
  (1/2 : ℝ)*(inner ℝ (dampedReal Q d ξ a b t u) (dampedReal Q d ξ a b t v) +
    inner ℝ (dampedImag Q d ξ a b t u) (dampedImag Q d ξ a b t v))

private theorem gramCoefficient_growth (Q d : T → ℝ) (ξ : T → X →L[ℝ] ℝ) (a b : T → V)
    (q : Function.HasTemperateGrowth Q) (hd : Function.HasTemperateGrowth d)
    (hξ : Function.HasTemperateGrowth ξ) (ha : Function.HasTemperateGrowth a)
    (hb : Function.HasTemperateGrowth b) (u v : X) :
    Function.HasTemperateGrowth (gramCoefficient Q d ξ a b u v) := by
  have rr (w : X) : Function.HasTemperateGrowth (fun t ↦ dampedReal Q d ξ a b t w) :=
    (hd.smul (dampedPartial_growth Q a q ha w)).sub ((growth_apply hξ (.const w)).smul hb)
  have ii (w : X) : Function.HasTemperateGrowth (fun t ↦ dampedImag Q d ξ a b t w) :=
    (hd.smul (dampedPartial_growth Q b q hb w)).add ((growth_apply hξ (.const w)).smul ha)
  exact (Function.HasTemperateGrowth.const (1/2 : ℝ)).mul
    ((growth_inner (rr u) (rr v)).add (growth_inner (ii u) (ii v)))

/-- This factor replaces precisely the common isotropic half-Gaussian
in the chart definitions of the two native positions. -/
def relativeFactor (Q : X → ℝ) (y : X) : ℝ := Real.exp ((1/2 : ℝ)*(‖y‖^2-Q y))

private theorem relativeFactor_smooth {Q : X → ℝ} (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (relativeFactor Q) := by
  unfold relativeFactor
  have hsq : ContDiff ℝ ∞ (fun y : X => ‖y‖ ^ 2) := by
    have heq : (fun y : X => ‖y‖ ^ 2) = fun y : X => inner ℝ y y :=
      funext fun y => (real_inner_self_eq_norm_sq y).symm
    rw [heq]
    exact (contDiff_id (E := X)).inner ℝ contDiff_id
  exact (contDiff_const.mul (hsq.sub hQ)).exp

private theorem relativeFactor_deriv (Q : X → ℝ) (y u : X) (q : DifferentiableAt ℝ Q y) :
    fderiv ℝ (relativeFactor Q) y u =
      relativeFactor Q y * (inner ℝ y u - (1/2 : ℝ)*fderiv ℝ Q y u) := by
  have h := (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.sub q.hasFDerivAt).const_mul (1/2 : ℝ)).exp
  change HasFDerivAt (relativeFactor Q) _ y at h
  rw [h.fderiv]
  simp [relativeFactor, innerSL_apply_apply]
  ring

def anisotropicAmplitude (Q : T → ℝ) (a : T → V) (p : ℝ × P) (y : X) : V :=
  relativeFactor (fun w ↦ Q (p,w)) y • a (p,y)

private theorem anisotropic_row (Q : T → ℝ) (a : T → V) (t : T) (u : X)
    (q : ContDiff ℝ ∞ Q) (ha : ContDiff ℝ ∞ a) :
    envelopeRow (anisotropicAmplitude Q a t.1) t.2 u =
      relativeFactor (fun w ↦ Q (t.1,w)) t.2 • dampedPartial Q a t u := by
  have qs : ContDiff ℝ ∞ (fun w ↦ Q (t.1,w)) := q.comp (contDiff_const.prodMk contDiff_id)
  have as' : ContDiff ℝ ∞ (fun w ↦ a (t.1,w)) := ha.comp (contDiff_const.prodMk contDiff_id)
  have e : ContDiff ℝ ∞ (relativeFactor (fun w ↦ Q (t.1,w))) := relativeFactor_smooth qs
  unfold envelopeRow anisotropicAmplitude dampedPartial
  rw [fderiv_fun_smul (e.differentiable (by simp) t.2) (as'.differentiable (by simp) t.2)]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    relativeFactor_deriv _ _ _ (qs.differentiable (by simp) t.2),
    spatialPartial_eq Q t u (q.differentiable (by simp) t),
    spatialPartial_eq a t u (ha.differentiable (by simp) t)]
  module

/-- Exact factorization of the previously differentiated real physical
Hermitian kernel. The finite profile in the new row includes every
derivative of the cutoff in a and b. -/
theorem anisotropic_kernel (Q d : T → ℝ) (ξ : T → X →L[ℝ] ℝ) (a b : T → V) (t : T) (u v : X)
    (q : ContDiff ℝ ∞ Q) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    kernel (ξ t) (anisotropicAmplitude Q a t.1) (anisotropicAmplitude Q b t.1) (d t) t.2 u v =
      gramCoefficient Q d ξ a b u v t * Real.exp (-(Q t)) := by
  let e := relativeFactor (fun w ↦ Q (t.1,w)) t.2
  have rr (w : X) : realRow (ξ t) (anisotropicAmplitude Q a t.1) (anisotropicAmplitude Q b t.1) (d t) t.2 w =
      e • dampedReal Q d ξ a b t w := by
    rw [realRow,anisotropic_row Q a t w q ha]
    dsimp only [e,dampedReal,anisotropicAmplitude]
    module
  have ii (w : X) : imagRow (ξ t) (anisotropicAmplitude Q a t.1) (anisotropicAmplitude Q b t.1) (d t) t.2 w =
      e • dampedImag Q d ξ a b t w := by
    rw [imagRow,anisotropic_row Q b t w q hb]
    dsimp only [e,dampedImag,anisotropicAmplitude]
    module
  have gaussian : Real.exp (-‖t.2‖^2)*e^2 = Real.exp (-(Q t)) := by
    dsimp only [e,relativeFactor]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [kernel,rr u,rr v,ii u,ii v,← gaussian]
  simp only [gramCoefficient,real_inner_smul_left,real_inner_smul_right]
  ring

/-- Cut off both native positions *before* differentiation. -/
def cutAmplitude (χ : X → ℝ) (a : T → V) (t : T) : V := growingCutoff χ t • a t

def cutCoefficientDifference (χ : X → ℝ) (Q d weight : T → ℝ) (ξ : T → X →L[ℝ] ℝ)
    (a b : T → V) (u v : X) (t : T) : ℝ :=
  weight t * (gramCoefficient Q d ξ (cutAmplitude χ a) (cutAmplitude χ b) u v t -
    gramCoefficient Q d ξ a b u v t)

def physicalWindowDifference (χ : X → ℝ) (Q d weight : T → ℝ) (ξ : T → X →L[ℝ] ℝ)
    (a b : T → V) (u v : X) (t : T) : ℝ :=
  weight t *
    (kernel (ξ t) (anisotropicAmplitude Q (cutAmplitude χ a) t.1) (anisotropicAmplitude Q (cutAmplitude χ b) t.1)
        (d t) t.2 u v -
      kernel (ξ t) (anisotropicAmplitude Q a t.1) (anisotropicAmplitude Q b t.1) (d t) t.2 u v)

theorem physicalWindowDifference_eq (χ : X → ℝ) (Q d weight : T → ℝ) (ξ : T → X →L[ℝ] ℝ)
    (a b : T → V) (u v : X) (hs : ContDiff ℝ ∞ χ) (q : ContDiff ℝ ∞ Q)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    physicalWindowDifference χ Q d weight ξ a b u v = fun t ↦
      cutCoefficientDifference χ Q d weight ξ a b u v t * Real.exp (-(Q t)) := by
  funext t
  have cg : ContDiff ℝ ∞ (growingCutoff (P := P) χ) := hs.comp (by fun_prop)
  have hca : ContDiff ℝ ∞ (cutAmplitude χ a) := cg.smul ha
  have hcb : ContDiff ℝ ∞ (cutAmplitude χ b) := cg.smul hb
  rw [physicalWindowDifference,anisotropic_kernel Q d ξ _ _ t u v q hca hcb,
    anisotropic_kernel Q d ξ _ _ t u v q ha hb,cutCoefficientDifference]
  ring

private theorem cutCoefficientDifference_zero (χ : X → ℝ) (Q d weight : T → ℝ) (ξ : T → X →L[ℝ] ℝ)
    (a b : T → V) (u v : X) (plateau : ∀ x, ‖x‖ < 1 → χ x = 1) (t : T) (ht : ‖t.1.1 • t.2‖ < 1) :
    cutCoefficientDifference χ Q d weight ξ a b u v t = 0 := by
  have openPlateau : ∀ᶠ s : T in 𝓝 t, ‖s.1.1 • s.2‖ < 1 :=
    (show Continuous (fun s : T ↦ ‖s.1.1 • s.2‖) by fun_prop).continuousAt.eventually_lt continuousAt_const ht
  have germ (f : T → V) : cutAmplitude χ f =ᶠ[𝓝 t] f :=
    openPlateau.mono fun s h ↦ by simp only [cutAmplitude,growingCutoff,plateau _ h,one_smul]
  have ra := germ a
  have ib := germ b
  simp only [cutCoefficientDifference,gramCoefficient,dampedReal,dampedImag,dampedPartial,spatialPartial,
    ra.fderiv_eq (𝕜 := ℝ),ib.fderiv_eq (𝕜 := ℝ),ra.self_of_nhds,ib.self_of_nhds,sub_self,mul_zero]

/-- Uniform bound for the derivatives of the physical cutoff error.
Taking the cutoff first and then the full velocity produces terms with
one and two differentiated cutoffs in the Gram product. -/
theorem physical_growing_window_jets (χ : X → ℝ) (Q d weight : T → ℝ) (ξ : T → X →L[ℝ] ℝ)
    (a b : T → V) (u v : X) (support : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ)
    (plateau : ∀ x, ‖x‖ < 1 → χ x = 1)
    (q : Function.HasTemperateGrowth Q) (hd : Function.HasTemperateGrowth d)
    (hw : Function.HasTemperateGrowth weight) (hξ : Function.HasTemperateGrowth ξ)
    (ha : Function.HasTemperateGrowth a) (hb : Function.HasTemperateGrowth b)
    (K : Set P) (hk : IsCompact K) {«λ₀» : ℝ} («hλ» : 0 < «λ₀»)
    (floor : ∀ ρ ∈ Icc (0:ℝ) 1, ∀ p ∈ K, ∀ y, «λ₀»*‖y‖^2 ≤ Q ((ρ,p),y)) (m k : ℕ) :
    let E := physicalWindowDifference χ Q d weight ξ a b u v
    ∃ C > 0, Integrable (fun y : X ↦ C*Real.exp (-(«λ₀»/2)*‖y‖^2)) ∧
      ∀ ρ ∈ Icc (0:ℝ) 1, ∀ p ∈ K, ∀ y : X, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j E ((ρ,p),y)‖ ≤ ρ^k*(C*Real.exp (-(«λ₀»/2)*‖y‖^2)) := by
  intro E
  let A := cutCoefficientDifference χ Q d weight ξ a b u v
  have c := growingCutoff_growth (P := P) χ support hs
  have ac : Function.HasTemperateGrowth A := hw.mul
    ((gramCoefficient_growth Q d ξ _ _ q hd hξ (c.smul ha) (c.smul hb) u v).sub
      (gramCoefficient_growth Q d ξ a b q hd hξ ha hb u v))
  have factor : E = fun t ↦ A t * Real.exp (-(Q t)) :=
    physicalWindowDifference_eq χ Q d weight ξ a b u v hs q.1 ha.1 hb.1
  obtain ⟨C,hC,price⟩ := gaussian_mixed_moment A Q ac q (Icc (0:ℝ) 1 ×ˢ K) (isCompact_Icc.prod hk)
    «hλ» (fun s hp y ↦ floor s.1 hp.1 s.2 hp.2 y) m k
  refine ⟨C,hC,(integrable_floor_gaussian n (half_pos «hλ»)).const_mul C,?_⟩
  intro ρ hρ p hp y j hj
  let t : T := ((ρ,p),y)
  by_cases inside : ‖ρ • y‖ < 1
  · have near : ∀ᶠ s : T in 𝓝 t, ‖s.1.1 • s.2‖ < 1 :=
      (show Continuous (fun s : T ↦ ‖s.1.1 • s.2‖) by fun_prop).continuousAt.eventually_lt continuousAt_const inside
    have zero : E =ᶠ[𝓝 t] fun _ ↦ 0 := by
      rw [factor]
      exact near.mono fun s h ↦ by dsimp only [A]; rw [cutCoefficientDifference_zero χ Q d weight ξ a b u v plateau s h,zero_mul]
    have van := (zero.iteratedFDeriv ℝ j).self_of_nhds
    change ‖iteratedFDeriv ℝ j E t‖ ≤ _
    rw [van,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
    exact mul_nonneg (pow_nonneg hρ.1 k) (mul_nonneg hC.le (Real.exp_pos _).le)
  · have thick : 1 ≤ ρ*‖y‖ := by simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hρ.1] using le_of_not_gt inside
    have gain := one_le_pow₀ thick (n := k)
    rw [mul_pow] at gain
    have bound := price (ρ,p) ⟨hρ,hp⟩ y j hj
    rw [← factor] at bound
    calc
      _ ≤ (ρ^k*‖y‖^k)*‖iteratedFDeriv ℝ j E t‖ := le_mul_of_one_le_left (norm_nonneg _) gain
      _ = ρ^k*(‖y‖^k*‖iteratedFDeriv ℝ j E t‖) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left bound (pow_nonneg hρ.1 _)

end MaterialRows

section FinitePolynomial

variable {P J : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype J]
  {n N : ℕ}
local notation "X" => E n
local notation "V" => E N
local notation "T" => (ℝ × P) × X
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ

/-- Coefficients at a single material mark. Both complex polynomial
parts are retained before the actual quadratic chirp is inserted. -/
structure PolynomialMark (J : Type*) (n N : ℕ) where
  width : ℝ
  weight : ℝ
  frequency : E n →L[ℝ] ℝ
  damping : E n →L[ℝ] E n →L[ℝ] ℝ
  chirp : E n →L[ℝ] E n →L[ℝ] ℝ
  realCoeff : J → E N
  imagCoeff : J → E N

namespace PolynomialMark

def localize (x : PolynomialMark J n N) (η : ℝ) : PolynomialMark J n N where
  width := η • x.width
  weight := η • x.weight
  frequency := η • x.frequency
  damping := η • x.damping
  chirp := η • x.chirp
  realCoeff j := η • x.realCoeff j
  imagCoeff j := η • x.imagCoeff j

theorem localize_one (x : PolynomialMark J n N) : x.localize 1 = x := by cases x; simp [localize]

def polynomial (x : PolynomialMark J n N) (coordinate : Fin n → X →L[ℝ] ℝ)
    (grade : J → ℕ) (multi : J → Fin n → ℕ) (c : J → V) (y : X) : V :=
  ∑ j, (x.width^(grade j) * ∏ i, (coordinate i y)^(multi j i)) • c j

def chirped (x : PolynomialMark J n N) (coordinate : Fin n → X →L[ℝ] ℝ)
    (grade : J → ℕ) (multi : J → Fin n → ℕ) (imag : Bool) (y : X) : V :=
  let a := x.polynomial coordinate grade multi x.realCoeff y
  let b := x.polynomial coordinate grade multi x.imagCoeff y
  let t := x.chirp y y / 2
  if imag then Real.sin t • a + Real.cos t • b else Real.cos t • a - Real.sin t • b

/-- The scalar discrepancy read in the original two native directions.
The argument ρ controls only the cutoff, while the carrier width comes
from the original material mark. -/
def windowDifference (x : PolynomialMark J n N) (χ : X → ℝ) (coordinate : Fin n → X →L[ℝ] ℝ)
    (grade : J → ℕ) (multi : J → Fin n → ℕ) (u v : X) (ρ : ℝ) (y : X) : ℝ :=
  let a := x.chirped coordinate grade multi false
  let b := x.chirped coordinate grade multi true
  let g := fun y : X ↦ relativeFactor (fun t ↦ x.damping t t) y
  x.weight * (kernel x.frequency (fun t ↦ g t • (χ (ρ • t) • a t)) (fun t ↦ g t • (χ (ρ • t) • b t)) x.width y u v -
    kernel x.frequency (fun t ↦ g t • a t) (fun t ↦ g t • b t) x.width y u v)

end PolynomialMark

/-- Smoothness is required only of the finite list of material
coefficients. The spatial polynomial, the mixed derivatives, the
decay and the tail prices are all constructed below. -/
structure PolynomialMarkSmooth (G : P → PolynomialMark J n N) : Prop where
  width : ContDiff ℝ ∞ fun p ↦ (G p).width
  weight : ContDiff ℝ ∞ fun p ↦ (G p).weight
  frequency : ContDiff ℝ ∞ fun p ↦ (G p).frequency
  damping : ContDiff ℝ ∞ fun p ↦ (G p).damping
  chirp : ContDiff ℝ ∞ fun p ↦ (G p).chirp
  realCoeff (j : J) : ContDiff ℝ ∞ fun p ↦ (G p).realCoeff j
  imagCoeff (j : J) : ContDiff ℝ ∞ fun p ↦ (G p).imagCoeff j

private theorem product_growth {I D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (s : Finset I) (f : I → D → ℝ) (h : ∀ i, Function.HasTemperateGrowth (f i)) :
    Function.HasTemperateGrowth (fun t ↦ ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (Function.HasTemperateGrowth.const (E := D) (1:ℝ))
  | insert a s hs ih =>
    have hm : Function.HasTemperateGrowth (fun t => f a t * ∏ i ∈ s, f i t) := (h a).mul ih
    have heq : (fun t => ∏ i ∈ insert a s, f i t) = (fun t => f a t * ∏ i ∈ s, f i t) := by
      funext t
      exact Finset.prod_insert hs
    rw [heq]
    exact hm

/-- The polynomial inputs themselves produce a single price fixed before
h or ν. Actual h-dependent coefficients may be passed as components
of the compact mark. Every mixed jet through m of the genuine difference
of the two Hermitian means is paid on the full native space. -/
theorem finite_polynomial_growing_tail (G : P → PolynomialMark J n N) (sg : PolynomialMarkSmooth G)
    (χ : X → ℝ) (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ) (plateau : ∀ y, ‖y‖ < 1 → χ y = 1)
    (coordinate : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ) (u v : X)
    (K : Set P) (hk : IsCompact K) {«λ₀» : ℝ} («hλ» : 0 < «λ₀»)
    (floor : ∀ p ∈ K, ∀ y, «λ₀»*‖y‖^2 ≤ (G p).damping y y) (m k : ℕ) :
    let E := fun t : T ↦ (G t.1.2).windowDifference χ coordinate grade multi u v t.1.1 t.2
    ∃ C > 0, Integrable (fun y : X ↦ C*Real.exp (-(«λ₀»/2)*‖y‖^2)) ∧
      (∃ f : T → ℝ, ContDiff ℝ ∞ f ∧ ∀ ρ p, p ∈ K → ∀ y, E =ᶠ[𝓝 ((ρ,p),y)] f) ∧
      (∀ ρ p, p ∈ K → ∀ y, ContDiffAt ℝ ∞ E ((ρ,p),y)) ∧
      ∀ {h ν : ℝ}, h ∈ Ioc 0 1 → 0 ≤ ν → ∀ p ∈ K, ∀ y : X, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j E ((h^ν,p),y)‖ ≤ h^((k:ℝ)*ν)*(C*Real.exp (-(«λ₀»/2)*‖y‖^2)) := by
  intro E
  obtain ⟨r,rad⟩ := hk.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  let η : ContDiffBump (0:P) := ⟨|r|+1,|r|+2,by positivity,by linarith⟩
  have localEq (p : P) (hp : p ∈ K) : (η : P → ℝ) =ᶠ[𝓝 p] (fun _ ↦ 1) :=
    η.eventuallyEq_one_of_mem_ball (by
      rw [Metric.mem_ball,dist_zero_right]
      change ‖p‖ < |r|+1
      have hp' : ‖p‖ ≤ r := rad p hp
      linarith [hp', le_abs_self r])
  let F := fun p ↦ (G p).localize (η p)
  let atMark := fun t : T ↦ t.1.2
  have prm : Function.HasTemperateGrowth atMark :=
    ((ContinuousLinearMap.snd ℝ ℝ P).comp (ContinuousLinearMap.fst ℝ (ℝ × P) X)).hasTemperateGrowth
  have ordinate : Function.HasTemperateGrowth (fun t : T ↦ t.2) :=
    (ContinuousLinearMap.snd ℝ (ℝ × P) X).hasTemperateGrowth
  have lift {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : P → W) (hf : ContDiff ℝ ∞ f) :
      Function.HasTemperateGrowth (fun t : T ↦ η (atMark t) • f (atMark t)) :=
    (η.hasCompactSupport.smul_right.hasTemperateGrowth (η.contDiff.smul hf)).comp prm
  let width := fun t : T ↦ (F (atMark t)).width
  let weight := fun t : T ↦ (F (atMark t)).weight
  let ξ := fun t : T ↦ (F (atMark t)).frequency
  let Q := fun t : T ↦ (F (atMark t)).damping t.2 t.2
  let H := fun t : T ↦ (F (atMark t)).chirp t.2 t.2
  have wd : Function.HasTemperateGrowth width := by
    simpa only [width, F, PolynomialMark.localize, smul_eq_mul] using lift (fun p => (G p).width) sg.width
  have wt : Function.HasTemperateGrowth weight := by
    simpa only [weight, F, PolynomialMark.localize, smul_eq_mul] using lift (fun p => (G p).weight) sg.weight
  have xi : Function.HasTemperateGrowth ξ := lift _ sg.frequency
  have q : Function.HasTemperateGrowth Q := growth_apply (growth_apply (lift _ sg.damping) ordinate) ordinate
  have hh : Function.HasTemperateGrowth H := growth_apply (growth_apply (lift _ sg.chirp) ordinate) ordinate
  have mo (j : J) : Function.HasTemperateGrowth (fun t : T ↦ ∏ i, (coordinate i t.2)^(multi j i)) :=
    product_growth Finset.univ _ (fun i ↦ ((coordinate i).hasTemperateGrowth.comp ordinate).pow _)
  have pol (coeff : J → T → V) (reg : ∀ j, Function.HasTemperateGrowth (coeff j)) :
      Function.HasTemperateGrowth (fun t : T ↦
        ∑ j, (width t^(grade j) * ∏ i, (coordinate i t.2)^(multi j i)) • coeff j t) :=
    Function.HasTemperateGrowth.sum fun j _ ↦ ((wd.pow _).mul (mo j)).smul (reg j)
  let R := fun t : T ↦ (F (atMark t)).polynomial coordinate grade multi (F (atMark t)).realCoeff t.2
  let I := fun t : T ↦ (F (atMark t)).polynomial coordinate grade multi (F (atMark t)).imagCoeff t.2
  have re : Function.HasTemperateGrowth R := pol _ (fun j ↦ lift _ (sg.realCoeff j))
  have im : Function.HasTemperateGrowth I := pol _ (fun j ↦ lift _ (sg.imagCoeff j))
  have angle : Function.HasTemperateGrowth (fun t : T ↦ H t / 2) := by
    have h2 : Function.HasTemperateGrowth (fun t : T ↦ H t * (2 : ℝ)⁻¹) :=
      hh.mul (Function.HasTemperateGrowth.const ((2 : ℝ)⁻¹))
    have heq : (fun t : T ↦ H t / 2) = fun t : T ↦ H t * (2 : ℝ)⁻¹ :=
      funext fun t => div_eq_mul_inv (H t) 2
    rw [heq]
    exact h2
  have co := Real.hasTemperateGrowth_cos.comp angle
  have si := Real.hasTemperateGrowth_sin.comp angle
  let a := fun t : T ↦ (F (atMark t)).chirped coordinate grade multi false t.2
  let b := fun t : T ↦ (F (atMark t)).chirped coordinate grade multi true t.2
  have ar : Function.HasTemperateGrowth a := (co.smul re).sub (si.smul im)
  have bi : Function.HasTemperateGrowth b := (si.smul re).add (co.smul im)
  have fEq (p : P) (hp : p ∈ K) : F p = G p := by
    dsimp only [F]
    rw [(localEq p hp).self_of_nhds,PolynomialMark.localize_one]
  obtain ⟨C,hC,integrable,all⟩ := physical_growing_window_jets χ Q width weight ξ a b u v hc hs plateau
    q wd wt xi ar bi K hk «hλ» (fun ρ _ p hp y ↦ by
      change «λ₀»*‖y‖^2 ≤ (F p).damping y y
      rw [fEq p hp]; exact floor p hp y) m k
  have same (ρ : ℝ) (p : P) (hp : p ∈ K) (y : X) :
      E =ᶠ[𝓝 ((ρ,p),y)] physicalWindowDifference χ Q width weight ξ a b u v := by
    have near : ∀ᶠ t : T in 𝓝 ((ρ,p),y), η (atMark t) = 1 :=
      ((localEq p hp).comp_tendsto (prm.1.continuous.continuousAt (x := ((ρ, p), y))).tendsto).mono fun _ h ↦ h
    filter_upwards [near] with t ht
    change (G (atMark t)).windowDifference χ coordinate grade multi u v t.1.1 t.2 =
      (F (atMark t)).windowDifference χ coordinate grade multi u v t.1.1 t.2
    simp only [F,ht,PolynomialMark.localize_one]
  have cc := growingCutoff_growth (P := P) χ hc hs
  have diff : Function.HasTemperateGrowth (cutCoefficientDifference χ Q width weight ξ a b u v) := wt.mul
    ((gramCoefficient_growth Q width ξ _ _ q wd xi (cc.smul ar) (cc.smul bi) u v).sub
      (gramCoefficient_growth Q width ξ a b q wd xi ar bi u v))
  have smooth : ContDiff ℝ ∞ (physicalWindowDifference χ Q width weight ξ a b u v) := by
    rw [physicalWindowDifference_eq χ Q width weight ξ a b u v hs q.1 ar.1 bi.1]
    exact diff.1.mul q.1.neg.exp
  refine ⟨C,hC,integrable,⟨_,smooth,same⟩,fun ρ p hp y ↦ smooth.contDiffAt.congr_of_eventuallyEq (same ρ p hp y),?_⟩
  intro h ν hpos hν p hp y j hj
  let ρ := h^ν
  have hr : ρ ∈ Icc (0:ℝ) 1 := ⟨(Real.rpow_pos_of_pos hpos.1 _).le,Real.rpow_le_one hpos.1.le hpos.2 hν⟩
  rw [((same ρ p hp y).iteratedFDeriv ℝ j).self_of_nhds]
  have exponent : ρ^k = h^((k:ℝ)*ν) := by
    dsimp [ρ]
    rw [← Real.rpow_natCast,← Real.rpow_mul hpos.1.le,mul_comm]
  simpa only [exponent] using all ρ hr p hp y j hj

end FinitePolynomial

section Integrals

variable {P J : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype J]
  {n N : ℕ}
local notation "X" => E n
local notation "T" => (ℝ × P) × X

/-- Integrals of all mixed rows of the actual finite-polynomial difference
on a native observation window. The measurable window can be chosen
after the single price. The absolute integrals obey the same gain. -/
theorem finite_polynomial_growing_integral (G : P → PolynomialMark J n N) (sg : PolynomialMarkSmooth G)
    (χ : X → ℝ) (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ) (plateau : ∀ y, ‖y‖ < 1 → χ y = 1)
    (coordinate : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ) (u v : X)
    (K : Set P) (hk : IsCompact K) {«λ₀» : ℝ} («hλ» : 0 < «λ₀»)
    (floor : ∀ p ∈ K, ∀ y, «λ₀»*‖y‖^2 ≤ (G p).damping y y) (m k : ℕ) :
    let E := fun t : T ↦ (G t.1.2).windowDifference χ coordinate grade multi u v t.1.1 t.2
    ∃ charge ≥ 0, ∀ {h ν : ℝ}, h ∈ Ioc 0 1 → 0 ≤ ν → ∀ p ∈ K, ∀ U : Set X, ∀ j ≤ m,
      let row := fun y : X ↦ iteratedFDeriv ℝ j E ((h^ν,p),y)
      Integrable row ∧ (∫ y in U, ‖row y‖) ≤ h^((k:ℝ)*ν)*charge := by
  intro E
  obtain ⟨C,hC,integrable,_,regular,all⟩ := finite_polynomial_growing_tail G sg χ hc hs plateau coordinate grade multi
    u v K hk «hλ» floor m k
  let g := fun y : X ↦ C*Real.exp (-(«λ₀»/2)*‖y‖^2)
  refine ⟨∫ y, g y,integral_nonneg (fun _ ↦ mul_nonneg hC.le (Real.exp_pos _).le),?_⟩
  intro h ν hh hν p hp U j hj row
  let gain := h^((k:ℝ)*ν)
  have nonneg : 0 ≤ gain := Real.rpow_nonneg hh.1.le _
  have rowCont : Continuous row := continuous_iff_continuousAt.mpr fun y ↦
    (((regular (h^ν) p hp y).iteratedFDeriv_right (m := ∞) (i := j) (by simp)).continuousAt).comp
      (continuous_const.prodMk continuous_id).continuousAt
  have point (y : X) : ‖row y‖ ≤ gain*g y := all hh hν p hp y j hj
  have major : Integrable (fun y ↦ gain*g y) := integrable.const_mul gain
  have ri := major.mono' rowCont.aestronglyMeasurable (ae_of_all _ point)
  refine ⟨ri,?_⟩
  calc
    (∫ y in U, ‖row y‖) ≤ ∫ y, ‖row y‖ := setIntegral_le_integral ri.norm (ae_of_all _ (fun _ ↦ norm_nonneg _))
    _ ≤ ∫ y, gain*g y := integral_mono ri.norm major point
    _ = _ := integral_const_mul _ _

/-- Derivatives on the physical path use a changing width and a changing
center simultaneously. The test vector has offset component zero and
center component -y. Its polynomial norm is charged to the Gaussian,
with one additional half of the damping floor. -/
theorem comoving_growing_tail (G : (ℝ × X) → PolynomialMark J n N) (sg : PolynomialMarkSmooth G)
    (χ : X → ℝ) (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ) (plateau : ∀ y, ‖y‖ < 1 → χ y = 1)
    (coordinate : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ) (u v : X)
    (K : Set (ℝ × X)) (hk : IsCompact K) {«λ₀» : ℝ} («hλ» : 0 < «λ₀»)
    (floor : ∀ p ∈ K, ∀ y, «λ₀»*‖y‖^2 ≤ (G p).damping y y) (m k : ℕ) :
    let line := fun (ρ : ℝ) (x y : X) (s : ℝ) ↦
      (G (s,x+s • (-y))).windowDifference χ coordinate grade multi u v ρ y
    ∃ C > 0, Integrable (fun y : X ↦ C*Real.exp (-(«λ₀»/4)*‖y‖^2)) ∧
      ∀ {h ν : ℝ}, h ∈ Ioc 0 1 → 0 ≤ ν → ∀ (x y : X) (s : ℝ), (s,x+s • (-y)) ∈ K →
        (ContDiffAt ℝ ∞ (line (h^ν) x y) s ∧ ∀ j ≤ m, ‖iteratedDeriv j (line (h^ν) x y) s‖ ≤
          h^((k:ℝ)*ν)*(C*Real.exp (-(«λ₀»/4)*‖y‖^2))) := by
  intro line
  let Z := (ℝ × (ℝ × X)) × X
  let E := fun t : Z ↦ (G t.1.2).windowDifference χ coordinate grade multi u v t.1.1 t.2
  obtain ⟨C,hC,_,⟨f,regular,coincide⟩,_,all⟩ := finite_polynomial_growing_tail G sg χ hc hs plateau coordinate
    grade multi u v K hk «hλ» floor m k
  let B := (m.factorial : ℝ)*Real.exp (1+1/(2*(«λ₀»/2)))
  have pos : 0 < C*B := by dsimp [B]; positivity
  refine ⟨C*B,pos,(integrable_floor_gaussian n (show 0 < «λ₀»/4 by positivity)).const_mul _,?_⟩
  intro h ν hh hν x y s hit
  let ρ := h^ν
  let base : Z := ((ρ,(0,x)),y)
  let vec : Z := ((0,(1,-y)),0)
  let path := fun t : ℝ ↦ base+t • vec
  have path_eq (t : ℝ) : path t = ((ρ,(t,x+t • (-y))),y) :=
    Prod.ext
      (Prod.ext
        (by change ρ + t * 0 = ρ; ring)
        (Prod.ext
          (by change (0 : ℝ) + t * 1 = t; ring)
          (by change x + t • (-y) = x + t • (-y); rfl)))
      (by change y + t • (0 : X) = y; rw [smul_zero, add_zero])
  have cp : ContDiff ℝ ∞ path := contDiff_const.add (contDiff_id.smul contDiff_const)
  have eqLine : line ρ x y = E ∘ path := funext fun t ↦ (congrArg E (path_eq t)).symm
  have loc : E =ᶠ[𝓝 (path s)] f := by rw [path_eq]; exact coincide ρ _ hit y
  have along : line ρ x y =ᶠ[𝓝 s] GlobalEmbedding.Offline.lineProfile f base vec := by
    rw [eqLine]
    exact loc.comp_tendsto cp.continuous.continuousAt.tendsto
  refine ⟨(GlobalEmbedding.Offline.lineProfile_contDiff regular base vec).contDiffAt.congr_of_eventuallyEq along,?_⟩
  intro j hj
  have deriv : iteratedDeriv j (line ρ x y) s =
      iteratedFDeriv ℝ j E (path s) (fun _ ↦ vec) := by
    have first := congrArg (fun L ↦ L (fun _ ↦ (1:ℝ))) ((along.iteratedFDeriv ℝ j).self_of_nhds)
    change iteratedDeriv j (line ρ x y) s =
      iteratedDeriv j (GlobalEmbedding.Offline.lineProfile f base vec) s at first
    rw [first,GlobalEmbedding.Offline.lineProfile_iteratedDeriv regular base vec j (by simp) s]
    exact congrArg (fun L ↦ L (fun _ ↦ vec)) ((loc.iteratedFDeriv ℝ j).self_of_nhds).symm
  have vecBound : ‖vec‖ ≤ 1+‖y‖ := by
    change ‖(((0 : ℝ), ((1 : ℝ), -y)), (0 : X))‖ ≤ 1 + ‖y‖
    simp only [Prod.norm_mk, norm_zero, norm_one, norm_neg]
    exact max_le (max_le (by linarith [norm_nonneg y]) (max_le (by linarith [norm_nonneg y]) (by linarith))) (by linarith [norm_nonneg y])
  have normBound := (iteratedFDeriv ℝ j E (path s)).le_opNorm (fun _ ↦ vec)
  have price : ‖iteratedFDeriv ℝ j E (path s)‖ ≤ h^((k:ℝ)*ν)*(C*Real.exp (-(«λ₀»/2)*‖y‖^2)) := by
    rw [path_eq]; exact all hh hν _ hit y j hj
  have vpow := (pow_le_pow_left₀ (norm_nonneg vec) vecBound j).trans
    (pow_le_pow_right₀ (by simp : 1 ≤ 1+‖y‖) hj)
  have raw := mul_le_mul price vpow (pow_nonneg (norm_nonneg _) _)
    (mul_nonneg (Real.rpow_nonneg hh.1.le _) (mul_nonneg hC.le (Real.exp_pos _).le))
  rw [deriv]
  apply normBound.trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply raw.trans
  have g := mul_le_mul_of_nonneg_left (absorb_gaussian_power m (half_pos «hλ») ‖y‖ (norm_nonneg _))
    (show 0 ≤ h^((k:ℝ)*ν)*C from mul_nonneg (Real.rpow_nonneg hh.1.le _) hC.le)
  rw [show «λ₀»/2/2 = «λ₀»/4 by ring] at g
  dsimp only [B]
  convert g using 1 <;> ring

/-- Genuine Taylor remainder for the shifted center path. The range
condition is checked along the segment in the original material class.
The derivative work is already paid before the observation, late
amplitude and radius are selected. -/
theorem comoving_growing_taylor (G : (ℝ × X) → PolynomialMark J n N) (sg : PolynomialMarkSmooth G)
    (χ : X → ℝ) (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ) (plateau : ∀ y, ‖y‖ < 1 → χ y = 1)
    (coordinate : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ) (u v : X)
    (K : Set (ℝ × X)) (hk : IsCompact K) {«λ₀» : ℝ} («hλ» : 0 < «λ₀»)
    (floor : ∀ p ∈ K, ∀ y, «λ₀»*‖y‖^2 ≤ (G p).damping y y) (q k : ℕ) :
    let line := fun (ρ : ℝ) (x y : X) (s : ℝ) ↦ (G (s,x+s • (-y))).windowDifference χ coordinate grade multi u v ρ y
    ∃ C > 0, Integrable (fun y : X ↦ C*Real.exp (-(«λ₀»/4)*‖y‖^2)) ∧
      ∀ {h ν d cap : ℝ}, h ∈ Ioc 0 1 → 0 ≤ ν → 0 < cap → d ∈ Icc 0 cap →
      ∀ x y, (∀ s ∈ Icc 0 cap, (s,x+s • (-y)) ∈ K) →
        ‖line (h^ν) x y d - materialTaylorPolynomial q (line (h^ν) x y) d‖ ≤
          (h^((k:ℝ)*ν)*(C*Real.exp (-(«λ₀»/4)*‖y‖^2)))*d^(q+1)/(q.factorial : ℝ) := by
  intro line
  obtain ⟨C,hC,int,price⟩ := comoving_growing_tail G sg χ hc hs plateau coordinate grade multi u v K hk «hλ» floor (q+1) k
  refine ⟨C,hC,int,?_⟩
  intro h ν d cap hh hν hcap hd x y track
  exact materialTaylor_remainder (line (h^ν) x y) hcap
    (fun s h ↦ (price hh hν x y s (track s h)).1.of_le (by simp))
    (fun s h ↦ (price hh hν x y s (track s h)).2 (q+1) le_rfl) hd

end Integrals

end CriticalEmbedding.Endpoint.GaussianPrimary

namespace CriticalEmbedding.Endpoint

open GaussianPrimary
open CriticalEmbedding.Phase1 Correction.Phase1 Convergence Convergence.Smoothing

variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {Ω : Type*} [MeasurableSpace Ω]
local notation "X" => E n
local notation "V" => E (criticalDim n)
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
  {D : NormalMeanChart (n := n) S k F e σ}
variable {A : (z : D.domain) → PhysicalMeanCover (n := n) D z.1 z.2 Ω}

section Native
variable {P J : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype J]

/-- Actual amplitudes for the positions passed to the placement interface.
The center must use x.width² for its wavelength. The parameter ρ rescales
the spatial cutoff only. -/
def GaussianPrimary.PolynomialMark.chartAmplitude (x : PolynomialMark J n (criticalDim n))
    (χ : X → ℝ) (coordinate : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ)
    (cut imag : Bool) (ρ : ℝ) (y : X) : V :=
  let a := x.chirped coordinate grade multi imag y
  relativeFactor (fun t ↦ x.damping t t) y • (if cut then χ (ρ • y) • a else a)

private theorem chartAmplitude_smooth (x : PolynomialMark J n (criticalDim n)) (χ : X → ℝ)
    (coordinate : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ) (cut imag : Bool)
    (ρ : ℝ) (hs : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (x.chartAmplitude χ coordinate grade multi cut imag ρ) := by
  have poly (c : J → V) : ContDiff ℝ ∞ (x.polynomial coordinate grade multi c) := by
    unfold PolynomialMark.polynomial
    fun_prop
  have phase : ContDiff ℝ ∞ (fun y : X ↦ x.chirp y y / 2) := by fun_prop
  have gaussian : ContDiff ℝ ∞ (relativeFactor (fun y : X ↦ x.damping y y)) :=
    relativeFactor_smooth (x.damping.contDiff.clm_apply contDiff_id)
  have wave : ContDiff ℝ ∞ (x.chirped coordinate grade multi imag) := by
    cases imag
    · exact (phase.cos.smul (poly _)).sub (phase.sin.smul (poly _))
    · exact (phase.sin.smul (poly _)).add (phase.cos.smul (poly _))
  cases cut
  · exact gaussian.smul wave
  · exact gaussian.smul ((hs.comp (contDiff_id.const_smul ρ)).smul wave)

/-- Native continuum observation of the original global material, with
the actual signed scalar and the same mark for both real and imaginary
placements. The smoothness and the positive quadratic floor produce the
price before h, ν, the observation window or the actual material source.
The native measure is the spatial Lebesgue measure of the original chart. -/
theorem MaterialPrimarySource.growing_window_native_integral (G : P → PolynomialMark J n (criticalDim n))
    (sg : PolynomialMarkSmooth G) (χ : X → ℝ) (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ)
    (plateau : ∀ y, ‖y‖ < 1 → χ y = 1)
    (coordinate : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ) (u v : X)
    (K : Set P) (hk : IsCompact K) {«λ₀» : ℝ} («hλ» : 0 < «λ₀»)
    (floor : ∀ p ∈ K, ∀ y, «λ₀»*‖y‖^2 ≤ (G p).damping y y) (N : ℕ) :
    ∃ charge ≥ 0, ∀ {h ν : ℝ}, h ∈ Ioc 0 1 → 0 ≤ ν → ∀ p ∈ K,
      ∀ U : Set X, MeasurableSet U → ∀ (L : MaterialPrimarySource A) (z : X) (θ : Ω),
      let x := G p
      let ρ := h^ν
      let d := x.width
      let c := x.chartAmplitude χ coordinate grade multi
      0 < d → L.nativeMeasure = volume → e ∈ IsManifold.maximalAtlas 𝓘(ℝ,X) ∞ M →
      (∀ y ∈ U, z+d • y ∈ e.target ∧ L.observation d z y = z+d • y ∧ L.scalar d z y θ = x.weight ∧
        ((L.realPosition d z θ ∘ (e.symm : X → M)) =ᶠ[𝓝 (z+d • y)]
          GaussianPrimary.realPosition x.frequency (c true false ρ) (c true true ρ) z d) ∧
        ((L.imagPosition d z θ ∘ (e.symm : X → M)) =ᶠ[𝓝 (z+d • y)]
          GaussianPrimary.imagPosition x.frequency (c true false ρ) (c true true ρ) z d)) →
      (∫ y in U, ‖L.transport (L.physicalRepresentative.resolved z y θ d) (D.stress.symm (symmetricSquareProduct X u v)) -
        x.weight*kernel x.frequency (c false false ρ) (c false true ρ) d y u v‖ ∂L.nativeMeasure) ≤
        h^((N:ℝ)*ν)*charge := by
  obtain ⟨charge,hc',paid⟩ := finite_polynomial_growing_integral G sg χ hc hs plateau coordinate grade multi
    u v K hk «hλ» floor 0 N
  refine ⟨charge,hc',?_⟩
  intro h ν hh hν p hp U hU L z θ x ρ d c hd measure chart placed
  have bound := (paid hh hν p hp U 0 le_rfl).2
  simp only [norm_iteratedFDeriv_zero] at bound
  rw [measure]
  apply le_trans _ bound
  apply le_of_eq
  apply setIntegral_congr_fun hU
  intro y hy
  obtain ⟨hit,observed,scalar,real,imag⟩ := placed y hy
  have ar := chartAmplitude_smooth x χ coordinate grade multi true false ρ hs
  have bi := chartAmplitude_smooth x χ coordinate grade multi true true ρ hs
  dsimp only
  rw [L.gaussian_position_reading x.frequency (c true false ρ) (c true true ρ) hd z y u v θ
    chart hit observed real imag (ar.differentiable (by simp) y) (bi.differentiable (by simp) y),scalar]
  congr 1
  change x.weight * _ - x.weight * _ = x.weight * (_ - _)
  exact (mul_sub _ _ _).symm

/-- The required upstream geometric handoff. Width, chart-center reading,
signed scalar and both whole chart position germs refer to the same mark.
There is no Hermitian equality or analytic price among these fields. -/
structure GrowingGaussianPlacement (L : MaterialPrimarySource A) (x : PolynomialMark J n (criticalDim n))
    (χ : X → ℝ) (coordinate : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ)
    (d ρ : ℝ) (z y : X) (θ : Ω) : Prop where
  width : x.width = d
  inside : z+d • y ∈ e.target
  observation : L.observation d z y = z+d • y
  scalar : L.scalar d z y θ = x.weight
  real : (L.realPosition d z θ ∘ (e.symm : X → M)) =ᶠ[𝓝 (z+d • y)]
    GaussianPrimary.realPosition x.frequency (x.chartAmplitude χ coordinate grade multi true false ρ)
      (x.chartAmplitude χ coordinate grade multi true true ρ) z d
  imag : (L.imagPosition d z θ ∘ (e.symm : X → M)) =ᶠ[𝓝 (z+d • y)]
    GaussianPrimary.imagPosition x.frequency (x.chartAmplitude χ coordinate grade multi true false ρ)
      (x.chartAmplitude χ coordinate grade multi true true ρ) z d

/-- Absolute error in the original two continuum integrals. The material
mark can depend on both the offset and the angular variable. The signed
density, center Jacobian, center shift, angular law and native spatial
measure are exactly those in physicalAmplitude. The only density price
is a bound for the absolute density times the mass of the angular law. -/
theorem MaterialPrimarySource.growing_window_continuum_tail (G : P → PolynomialMark J n (criticalDim n))
    (sg : PolynomialMarkSmooth G) (χ : X → ℝ) (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ)
    (plateau : ∀ y, ‖y‖ < 1 → χ y = 1)
    (coordinate : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ) (u v : X)
    (K : Set P) (hk : IsCompact K) {«λ₀» : ℝ} («hλ» : 0 < «λ₀»)
    (floor : ∀ p ∈ K, ∀ y, «λ₀»*‖y‖^2 ≤ (G p).damping y y) (N : ℕ) :
    ∃ charge ≥ 0, ∀ {h ν : ℝ}, h ∈ Ioc 0 1 → 0 ≤ ν →
      ∀ (L : MaterialPrimarySource A) (intensity : MeanIntensityField A) (mark : X → Ω → P) (d B : ℝ),
      let ρ := h^ν
      let z := fun y ↦ L.shiftedCenter y d
      let w := fun y ↦ |L.siteIntensity intensity (z y)*L.centerJacobian (z y)|
      let err := fun y θ ↦
        let x := G (mark y θ)
        let c := x.chartAmplitude χ coordinate grade multi
        ‖L.transport (L.physicalKernel (z y) y θ d) (D.stress.symm (symmetricSquareProduct X u v)) -
          x.weight*kernel x.frequency (c false false ρ) (c false true ρ) d y u v‖
      let outer := fun y ↦ w y*(∫ θ, err y θ ∂L.siteLaw (z y))
      0 < d → 0 ≤ B → L.nativeMeasure = volume → e ∈ IsManifold.maximalAtlas 𝓘(ℝ,X) ∞ M →
      AEStronglyMeasurable outer L.nativeMeasure →
      (∀ᵐ y ∂L.nativeMeasure, IsFiniteMeasure (L.siteLaw (z y)) ∧ w y*(L.siteLaw (z y)).real univ ≤ B ∧
        ∀ᵐ θ ∂L.siteLaw (z y), mark y θ ∈ K ∧
          GrowingGaussianPlacement L (G (mark y θ)) χ coordinate grade multi d ρ (z y) y θ) →
      Integrable outer L.nativeMeasure ∧ ∫ y, outer y ∂L.nativeMeasure ≤ h^((N:ℝ)*ν)*B*charge := by
  obtain ⟨C,hC,major,_,_,paid⟩ := finite_polynomial_growing_tail G sg χ hc hs plateau coordinate grade multi
    u v K hk «hλ» floor 0 N
  let g := fun y : X ↦ C*Real.exp (-(«λ₀»/2)*‖y‖^2)
  refine ⟨∫ y, g y,integral_nonneg (fun _ ↦ mul_nonneg hC.le (Real.exp_pos _).le),?_⟩
  intro h ν hh hν L intensity mark d B ρ z w err outer hd hB measure chart measurable bound
  let gain := h^((N:ℝ)*ν)
  have gainPos : 0 ≤ gain := Real.rpow_nonneg hh.1.le _
  have gp (y : X) : 0 ≤ g y := mul_nonneg hC.le (Real.exp_pos _).le
  have nonneg (y : X) : 0 ≤ outer y := mul_nonneg (abs_nonneg _) (integral_nonneg (fun θ ↦ norm_nonneg _))
  have price : ∀ᵐ y ∂L.nativeMeasure, outer y ≤ (gain*B)*g y := by
    filter_upwards [bound] with y hy
    letI : IsFiniteMeasure (L.siteLaw (z y)) := hy.1
    have innerBound : ∀ᵐ θ ∂L.siteLaw (z y), err y θ ≤ gain*g y := by
      filter_upwards [hy.2.2] with θ hθ
      let x := G (mark y θ)
      let c := x.chartAmplitude χ coordinate grade multi
      have read := L.gaussian_position_reading x.frequency (c true false ρ) (c true true ρ) hd
        (z y) y u v θ chart hθ.2.inside hθ.2.observation hθ.2.real hθ.2.imag
        ((chartAmplitude_smooth x χ coordinate grade multi true false ρ hs).differentiable (by simp) y)
        ((chartAmplitude_smooth x χ coordinate grade multi true true ρ hs).differentiable (by simp) y)
      rw [L.physicalRepresentative_at d hd,hθ.2.scalar] at read
      have gap : err y θ = ‖x.windowDifference χ coordinate grade multi u v ρ y‖ := by
        dsimp only [err]
        rw [read]
        change ‖x.weight*_ - x.weight*_‖ = ‖x.windowDifference χ coordinate grade multi u v ρ y‖
        rw [← mul_sub,PolynomialMark.windowDifference,hθ.2.width]
        rfl
      rw [gap]
      simpa only [norm_iteratedFDeriv_zero] using paid hh hν (mark y θ) hθ.1 y 0 le_rfl
    have integrate := integral_mono_of_nonneg (ae_of_all _ (fun θ ↦ (show 0 ≤ err y θ from norm_nonneg _)))
      (integrable_const (gain*g y)) innerBound
    rw [integral_const,smul_eq_mul] at integrate
    calc
      outer y ≤ w y*((L.siteLaw (z y)).real univ*(gain*g y)) := mul_le_mul_of_nonneg_left integrate (abs_nonneg _)
      _ = (w y*(L.siteLaw (z y)).real univ)*(gain*g y) := (mul_assoc _ _ _).symm
      _ ≤ B*(gain*g y) := mul_le_mul_of_nonneg_right hy.2.1 (mul_nonneg gainPos (gp y))
      _ = _ := by ring
  have raw : Integrable (fun y ↦ (gain*B)*g y) L.nativeMeasure := by rw [measure]; exact major.const_mul _
  have oi : Integrable outer L.nativeMeasure := raw.mono' measurable
    (price.mono fun y hy ↦ by simpa only [Real.norm_eq_abs,abs_of_nonneg (nonneg y)] using hy)
  refine ⟨oi,?_⟩
  calc
    _ ≤ ∫ y, (gain*B)*g y ∂L.nativeMeasure := integral_mono_ae oi raw price
    _ = _ := by rw [measure,integral_const_mul]

end Native
end CriticalEmbedding.Endpoint
end
