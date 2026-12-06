module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Data.Finsupp.Defs

/-! # Derivative of a carrier with signed integer multiplicities -/

public section

namespace CriticalEmbedding.ThirdBatch10

open scoped BigOperators Topology

private theorem scaled_exp_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {y : E} (hu : DifferentiableAt ℝ u y) (w : ℝ) :
    (-Complex.I * (w : ℂ) * (Complex.exp (Complex.I * (u y : ℂ)))⁻¹) •
      fderiv ℝ (fun z => Complex.exp (Complex.I * (u z : ℂ))) y =
      fderiv ℝ (fun z => ((w * u z : ℝ) : ℂ)) y := by
  let L := Complex.ofRealCLM.comp (fderiv ℝ u y)
  have hL : HasFDerivAt (fun z => (u z : ℂ)) L y :=
    Complex.ofRealCLM.hasFDerivAt.comp y hu.hasFDerivAt
  have hphase : HasFDerivAt (fun z => Complex.I * (u z : ℂ)) (Complex.I • L) y := by
    exact hL.const_mul Complex.I
  have hscaled : HasFDerivAt (fun z => ((w * u z : ℝ) : ℂ)) ((w : ℂ) • L) y := by
    simpa only [Complex.ofReal_mul] using hL.const_mul (w : ℂ)
  rw [hphase.cexp.fderiv, hscaled.fderiv, smul_smul, smul_smul]
  apply congrArg (fun c : ℂ => c • L)
  let a := Complex.exp (Complex.I * (u y : ℂ))
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  calc
    -Complex.I * (w : ℂ) * a⁻¹ * a * Complex.I =
        (-Complex.I * Complex.I) * (a⁻¹ * a) * (w : ℂ) := by ac_rfl
    _ = (w : ℂ) := by simp [neg_mul, Complex.I_mul_I, ha]

/-- Dividing the actual carrier differential by its carrier gives the weighted sum of
the surviving phase differentials. Every further material derivative has the same
wavelength ratios. -/
theorem normalized_carrier_fderiv_and_jet_bound
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ι →₀ ℤ) (φ : ι → E → ℝ) (wavelength : ι → ℝ)
    {w : ℝ} (hw : 0 < w)
    (hfast : ∀ l ∈ m.support, w ≤ wavelength l)
    (k : ℕ) (x : E)
    (hφ : ∀ l ∈ m.support, ContDiffAt ℝ (k + 1 : ℕ) (φ l) x) :
    let a : E → ℂ := fun y => Complex.exp (Complex.I *
      ((∑ l ∈ m.support, (m l : ℝ) * φ l y / wavelength l : ℝ) : ℂ))
    let κ : E → (E →L[ℝ] ℂ) := fun y =>
      (-Complex.I * (w : ℂ) * (a y)⁻¹) • fderiv ℝ a y
    κ x = Complex.ofRealCLM.comp
        (∑ l ∈ m.support, ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) x) ∧
      ‖iteratedFDeriv ℝ k κ x‖ ≤
        ∑ l ∈ m.support, |(m l : ℝ)| * (w / wavelength l) *
          ‖iteratedFDeriv ℝ (k + 1) (φ l) x‖ := by
  classical
  let u (y : E) : ℝ := ∑ l ∈ m.support, (m l : ℝ) * φ l y / wavelength l
  let a (y : E) : ℂ := Complex.exp (Complex.I * (u y : ℂ))
  let κ (y : E) : E →L[ℝ] ℂ := (-Complex.I * (w : ℂ) * (a y)⁻¹) • fderiv ℝ a y
  let b (l : ι) : ℝ := (m l : ℝ) * (w / wavelength l)
  let S (y : E) : ℝ := ∑ l ∈ m.support, b l • φ l y
  change κ x = Complex.ofRealCLM.comp (∑ l ∈ m.support, b l • fderiv ℝ (φ l) x) ∧ _
  have hS_eq : S = fun y => w * u y := by
    funext y
    simp only [S, u, b, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  have hu : ContDiffAt ℝ (k + 1 : ℕ) u x := by
    apply ContDiffAt.sum
    intro l hl
    simp only [div_eq_mul_inv]
    exact (contDiffAt_const.mul (hφ l hl)).mul contDiffAt_const
  have hterm (l : ι) (hl : l ∈ m.support) :
      ContDiffAt ℝ (k + 1 : ℕ) (fun y => b l • φ l y) x :=
    ContDiffAt.const_smul (b l) (hφ l hl)
  have hS : ContDiffAt ℝ (k + 1 : ℕ) S x := ContDiffAt.sum hterm
  have horder : ((k + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by
    simp
  have hlocal : κ =ᶠ[𝓝 x] fderiv ℝ (Complex.ofRealLI ∘ S) := by
    filter_upwards [hu.eventually (by simp)] with y hy
    rw [hS_eq]
    exact scaled_exp_derivative (hy.differentiableAt horder) w
  constructor
  · have hd (l : ι) (hl : l ∈ m.support) :
        DifferentiableAt ℝ (φ l) x := (hφ l hl).differentiableAt horder
    have hDS : fderiv ℝ S x = ∑ l ∈ m.support, b l • fderiv ℝ (φ l) x := by
      change fderiv ℝ (fun y => ∑ l ∈ m.support, b l • φ l y) x = _
      rw [fderiv_fun_sum (fun l hl => (hterm l hl).differentiableAt horder)]
      exact Finset.sum_congr rfl (fun l hl => fderiv_fun_const_smul (hd l hl) (b l))
    calc
      κ x = fderiv ℝ (Complex.ofRealLI ∘ S) x := hlocal.eq_of_nhds
      _ = Complex.ofRealCLM.comp (fderiv ℝ S x) :=
        (Complex.ofRealCLM.hasFDerivAt.comp x (hS.differentiableAt horder).hasFDerivAt).fderiv
      _ = _ := congrArg Complex.ofRealCLM.comp hDS
  · change ‖iteratedFDeriv ℝ k κ x‖ ≤ _
    calc
      ‖iteratedFDeriv ℝ k κ x‖ = ‖iteratedFDeriv ℝ k (fderiv ℝ (Complex.ofRealLI ∘ S)) x‖ :=
        congrArg norm (hlocal.iteratedFDeriv ℝ k).eq_of_nhds
      _ = ‖iteratedFDeriv ℝ (k + 1) (Complex.ofRealLI ∘ S) x‖ := norm_iteratedFDeriv_fderiv
      _ = ‖iteratedFDeriv ℝ (k + 1) S x‖ :=
        Complex.ofRealLI.norm_iteratedFDeriv_comp_left hS le_rfl
      _ ≤ _ := by
        change ‖iteratedFDeriv ℝ (k + 1) (fun y => ∑ l ∈ m.support, b l • φ l y) x‖ ≤ _
        rw [iteratedFDeriv_fun_sum_apply hterm]
        refine (norm_sum_le _ _).trans ?_
        exact Finset.sum_le_sum fun l hl => by
          rw [iteratedFDeriv_const_smul_apply' (hφ l hl), norm_smul, Real.norm_eq_abs]
          have hratio : 0 ≤ w / wavelength l :=
            div_nonneg hw.le (hw.le.trans (hfast l hl))
          simp only [b, abs_mul, abs_of_nonneg hratio, le_refl]

end CriticalEmbedding.ThirdBatch10
