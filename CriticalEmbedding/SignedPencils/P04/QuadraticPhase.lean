import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# A phase realizing the elected Hessian

The positive graph produced in manuscript 1956 is an actual symmetric
bilinear Hessian.  This file turns it into the explicit phase in the same
material coordinates, with the prescribed real first derivative.  It does
not assume that a phase with that Hessian has already been selected.
-/

namespace CriticalEmbedding.SignedPencils.P04

open scoped ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The polynomial phase in coordinates centered at the mark. -/
def quadraticPhase (ξ : E →L[ℝ] ℝ) (H : E →L[ℝ] E →L[ℝ] ℂ) (x : E) : ℂ :=
  (ξ x : ℂ) + (1 / 2 : ℝ) • H x x

theorem quadraticPhase_contDiff (ξ : E →L[ℝ] ℝ) (H : E →L[ℝ] E →L[ℝ] ℂ) :
    ContDiff ℝ ∞ (quadraticPhase ξ H) :=
  (Complex.ofRealCLM.comp ξ).contDiff.add
    ((H.contDiff.clm_apply contDiff_id).const_smul (1 / 2 : ℝ))

theorem quadraticPhase_hasFDerivAt (ξ : E →L[ℝ] ℝ) (H : E →L[ℝ] E →L[ℝ] ℂ)
    (hH : ∀ v w, H v w = H w v) (x : E) :
    HasFDerivAt (quadraticPhase ξ H) (Complex.ofRealCLM.comp ξ + H x) x := by
  have hquad : HasFDerivAt (fun y => H y y) (H x + H.flip x) x := by
    convert! H.hasFDerivAt.clm_apply (hasFDerivAt_id x) using 1
  have hflip : H.flip x = H x := by
    ext y
    exact hH y x
  have hhalf : (1 / 2 : ℝ) • (H x + H.flip x) = H x := by
    rw [hflip, ← two_smul ℝ (H x), smul_smul]
    norm_num
  convert! (Complex.ofRealCLM.comp ξ).hasFDerivAt.add
    (hquad.const_smul (1 / 2 : ℝ)) using 1
  simp only [hhalf]

theorem quadraticPhase_first_derivative (ξ : E →L[ℝ] ℝ)
    (H : E →L[ℝ] E →L[ℝ] ℂ) (hH : ∀ v w, H v w = H w v) :
    fderiv ℝ (quadraticPhase ξ H) 0 = Complex.ofRealCLM.comp ξ := by
  simpa using (quadraticPhase_hasFDerivAt ξ H hH 0).fderiv

theorem quadraticPhase_hessian (ξ : E →L[ℝ] ℝ) (H : E →L[ℝ] E →L[ℝ] ℂ)
    (hH : ∀ v w, H v w = H w v) (x : E) :
    fderiv ℝ (fderiv ℝ (quadraticPhase ξ H)) x = H := by
  have hd : fderiv ℝ (quadraticPhase ξ H) = fun y => Complex.ofRealCLM.comp ξ + H y :=
    funext fun y => (quadraticPhase_hasFDerivAt ξ H hH y).fderiv
  rw [hd]
  have h := (hasFDerivAt_const (Complex.ofRealCLM.comp ξ) x).add H.hasFDerivAt
  convert! h.fderiv using 1
  simp only [zero_add]

theorem quadraticPhase_im (ξ : E →L[ℝ] ℝ) (H : E →L[ℝ] E →L[ℝ] ℂ) (x : E) :
    (quadraticPhase ξ H x).im = (1 / 2 : ℝ) * (H x x).im := by
  simp [quadraticPhase]

/-- Positivity of the elected imaginary Hessian gives strict imaginary
positivity of the realized phase away from its marked center. -/
theorem quadraticPhase_im_pos (ξ : E →L[ℝ] ℝ) (H : E →L[ℝ] E →L[ℝ] ℂ)
    (hp : ∀ x : E, x ≠ 0 → 0 < (H x x).im) (x : E) (hx : x ≠ 0) :
    0 < (quadraticPhase ξ H x).im := by
  rw [quadraticPhase_im]
  exact mul_pos (by norm_num) (hp x hx)

end
end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.quadraticPhase_contDiff
#print axioms CriticalEmbedding.SignedPencils.P04.quadraticPhase_hasFDerivAt
#print axioms CriticalEmbedding.SignedPencils.P04.quadraticPhase_first_derivative
#print axioms CriticalEmbedding.SignedPencils.P04.quadraticPhase_hessian
#print axioms CriticalEmbedding.SignedPencils.P04.quadraticPhase_im
#print axioms CriticalEmbedding.SignedPencils.P04.quadraticPhase_im_pos
