import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex

/-!
A pointwise spatial value and derivative estimate for a divided response.
Only the increment moves in the mean value estimates. The base first-jet
class used to choose the derivative bounds may be nonconvex.
-/

noncomputable section

namespace CriticalEmbedding.Installation.DividedResponse

open Set Metric

variable {X G H : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Mean value estimate on one vertical ball, using ambient derivatives
also at its boundary. The base coordinate stays fixed. -/
private theorem verticalEstimate (f : G × G → H) (a z : G) (r C : ℝ)
    (hz : ‖z‖ ≤ r)
    (hd : ∀ w, ‖w‖ ≤ r → DifferentiableAt ℝ f (a, w))
    (hb : ∀ w, ‖w‖ ≤ r → ‖fderiv ℝ f (a, w)‖ ≤ C) :
    ‖f (a, z) - f (a, 0)‖ ≤ C * ‖z‖ := by
  let s : Set (G × G) := ({a} : Set G) ×ˢ closedBall 0 r
  have hs : Convex ℝ s := (convex_singleton a).prod (convex_closedBall (0 : G) r)
  have hreg : ∀ p ∈ s, DifferentiableAt ℝ f p := by
    rintro ⟨b, w⟩ ⟨hb, hw⟩
    obtain rfl : b = a := hb
    exact hd w (by simpa using hw)
  have hbound : ∀ p ∈ s, ‖fderiv ℝ f p‖ ≤ C := by
    rintro ⟨b, w⟩ ⟨hb', hw⟩
    obtain rfl : b = a := hb'
    exact hb w (by simpa using hw)
  have hzero : (a, (0 : G)) ∈ s := ⟨rfl, mem_closedBall_self ((norm_nonneg z).trans hz)⟩
  have hz' : (a, z) ∈ s := ⟨rfl, by simpa using hz⟩
  have h := hs.norm_image_sub_le_of_norm_fderiv_le hreg hbound hzero hz'
  change ‖f (a, z) - f (a, 0)‖ ≤ C * ‖(a - a, z - 0)‖ at h
  simpa using h

private theorem derivativeSplit (L L₀ : G × G →L[ℝ] H) (c d : ℝ)
    (hzero : ∀ u : G, L₀ (u, 0) = 0)
    (hc : ‖L - L₀‖ ≤ c) (hd : ‖L‖ ≤ d) (u v : G) :
    ‖L (u, v)‖ ≤ c * ‖u‖ + d * ‖v‖ := by
  have hsum : L (u, v) = (L - L₀) (u, 0) + L (0, v) := by
    rw [sub_apply, hzero, sub_zero, ← map_add]
    simp
  rw [hsum]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · simpa using ((L - L₀).le_opNorm (u, 0)).trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  · simpa using (L.le_opNorm (0, v)).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

/-- If the response vanishes at every zero increment, its spatial quotient
has a value and derivative bound uniform in the strictly positive scale.
The inputs on the vertical ball are the actual first and second iterated
derivative norms, as supplied by a compact numerical class. -/
theorem norm_and_fderiv_dividedResponse (R : G × G → H) (hdiag : ∀ b, R (b, 0) = 0)
    (A D : X → G) (x : X) (hA : DifferentiableAt ℝ A x) (hD : DifferentiableAt ℝ D x)
    (μ r C₁ C₂ : ℝ) (hμ : 0 < μ) (hsmall : μ * ‖D x‖ ≤ r)
    (hreg : ∀ w, ‖w‖ ≤ r → ContDiffAt ℝ 2 R (A x, w))
    (hfirst : ∀ w, ‖w‖ ≤ r → ‖iteratedFDeriv ℝ 1 R (A x, w)‖ ≤ C₁)
    (hsecond : ∀ w, ‖w‖ ≤ r → ‖iteratedFDeriv ℝ 2 R (A x, w)‖ ≤ C₂) :
    let Q := fun y => μ⁻¹ • R (A y, μ • D y)
    DifferentiableAt ℝ Q x ∧ ‖Q x‖ ≤ C₁ * ‖D x‖ ∧
      ‖fderiv ℝ Q x‖ ≤ C₂ * ‖D x‖ * ‖fderiv ℝ A x‖ + C₁ * ‖fderiv ℝ D x‖ := by
  let z := μ • D x
  have zn : ‖z‖ = μ * ‖D x‖ := by simp [z, norm_smul, abs_of_pos hμ]
  have hz := zn.trans_le hsmall
  have h0 : ‖(0 : G)‖ ≤ r := (norm_zero : ‖(0 : G)‖ = 0).trans_le ((norm_nonneg z).trans hz)
  have first (w : G) (hw : ‖w‖ ≤ r) : ‖fderiv ℝ R (A x, w)‖ ≤ C₁ := by
    simpa only [norm_iteratedFDeriv_one] using hfirst w hw
  have second (w : G) (hw : ‖w‖ ≤ r) : ‖fderiv ℝ (fderiv ℝ R) (A x, w)‖ ≤ C₂ := by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ R), norm_iteratedFDeriv_fderiv]
    exact hsecond w hw
  have diff (w : G) (hw : ‖w‖ ≤ r) := (hreg w hw).differentiableAt (by norm_num)
  have hv := verticalEstimate R (A x) z r C₁ hz diff first
  rw [hdiag, sub_zero, zn] at hv
  have hg := verticalEstimate (fderiv ℝ R) (A x) z r C₂ hz
    (fun w hw => ((hreg w hw).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    second
  let L := fderiv ℝ R (A x, z)
  let L₀ := fderiv ℝ R (A x, (0 : G))
  have hzero (u : G) : L₀ (u, 0) = 0 := by
    have hc := (diff 0 h0).hasFDerivAt.comp (A x)
      (ContinuousLinearMap.inl ℝ G G).hasFDerivAt
    change HasFDerivAt (fun b : G => R (b, 0)) _ (A x) at hc
    rw [show (fun b : G => R (b, 0)) = fun _ => 0 from funext hdiag] at hc
    exact congrArg (fun l : G →L[ℝ] H => l u) (hc.unique (hasFDerivAt_const 0 (A x)))
  have hC₁ : 0 ≤ C₁ := le_trans (norm_nonneg (fderiv ℝ R (A x, z))) (first z hz)
  have hC₂ : 0 ≤ C₂ :=
    le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ R) (A x, z))) (second z hz)
  let K := C₂ * ‖D x‖ * ‖fderiv ℝ A x‖ + C₁ * ‖fderiv ℝ D x‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let inner := (fderiv ℝ A x).prod (μ • fderiv ℝ D x)
  have hraw : HasFDerivAt (fun y => R (A y, μ • D y)) (L.comp inner) x :=
    (diff z hz).hasFDerivAt.comp x (hA.hasFDerivAt.prodMk (hD.hasFDerivAt.const_smul μ))
  have hder := hraw.const_smul μ⁻¹
  refine ⟨hder.differentiableAt, ?_, ?_⟩
  · change ‖μ⁻¹ • R (A x, z)‖ ≤ C₁ * ‖D x‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
    calc
      _ ≤ μ⁻¹ * (C₁ * (μ * ‖D x‖)) := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hμ.le)
      _ = _ := by field_simp
  · change ‖fderiv ℝ (μ⁻¹ • (fun y => R (A y, μ • D y))) x‖ ≤ K
    rw [hder.fderiv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
    have hrawNorm : ‖L.comp inner‖ ≤ μ * K := by
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hμ.le hK)
      intro v
      let u := fderiv ℝ A x v
      let w := fderiv ℝ D x v
      change ‖L (u, μ • w)‖ ≤ μ * K * ‖v‖
      have h := derivativeSplit L L₀ (C₂ * ‖z‖) C₁ hzero hg (first z hz) u (μ • w)
      rw [zn, norm_smul, Real.norm_of_nonneg hμ.le] at h
      calc
        _ ≤ C₂ * (μ * ‖D x‖) * ‖u‖ + C₁ * (μ * ‖w‖) := h
        _ ≤ C₂ * (μ * ‖D x‖) * (‖fderiv ℝ A x‖ * ‖v‖) +
              C₁ * (μ * (‖fderiv ℝ D x‖ * ‖v‖)) := by
                gcongr
                · exact (fderiv ℝ A x).le_opNorm v
                · exact (fderiv ℝ D x).le_opNorm v
        _ = _ := by dsimp [K]; ring
    calc
      _ ≤ μ⁻¹ * (μ * K) := mul_le_mul_of_nonneg_left hrawNorm (inv_nonneg.mpr hμ.le)
      _ = K := by field_simp

#print axioms norm_and_fderiv_dividedResponse

end CriticalEmbedding.Installation.DividedResponse
