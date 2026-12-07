import CriticalEmbedding.Coefficients.ProjectorMarkedCoordinates
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Natural derivatives of the original section at a zero

A change of equation frame is continuous at a root. Multiplication by
its varying part is of smaller order than the displacement because the
section vanishes there and has a derivative there. Thus at a marked
zero its derivative transforms by the ordinary value of the frame
change, even without differentiating the moving frame or choosing a
mark orientation.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.MarkedDerivativeNaturality

open Function Asymptotics Filter Set
open scoped Topology Classical

variable {P P' D D' : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P'] [NormedSpace ℝ P']
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup D'] [NormedSpace ℝ D']

theorem varying_remainder (f : P → D) (B : P →L[ℝ] D) (x : P) (hf : HasFDerivAt f B x) (zero : f x=0)
    (M : P → D →L[ℝ] D') (cont : ContinuousAt M x) :
    HasFDerivAt (fun p => (M p-M x) (f p)) (0 : P →L[ℝ] D') x := by
  obtain ⟨C,hC,bound⟩ := isBigO_iff'.mp hf.isBigO_sub
  apply hasFDerivAt_iff_isLittleO.mpr
  apply isLittleO_iff.mpr
  intro ε positive
  have home : ContinuousAt (fun p => ‖M p-M x‖) x := (cont.sub continuousAt_const).norm
  have near : ∀ᶠ p in 𝓝 x,‖M p-M x‖ < ε/C :=
    home.preimage_mem_nhds (Iio_mem_nhds (by simpa using div_pos positive hC))
  filter_upwards [bound,near] with p hp hm
  simp only [zero,sub_zero] at hp
  simp only [sub_self,ContinuousLinearMap.zero_apply,sub_zero]
  calc
    ‖(M p-M x) (f p)‖≤‖M p-M x‖*‖f p‖ := (M p-M x).le_opNorm _
    _≤(ε/C)*(C*‖p-x‖) := mul_le_mul hm.le hp (norm_nonneg _) (div_pos positive hC).le
    _=ε*‖p-x‖ := by rw [← mul_assoc,div_mul_cancel₀ _ hC.ne']

theorem frame_at_zero (f : P → D) (B : P →L[ℝ] D) (x : P) (hf : HasFDerivAt f B x) (zero : f x=0)
    (M : P → D →L[ℝ] D') (cont : ContinuousAt M x) :
    HasFDerivAt (fun p => M p (f p)) ((M x).comp B) x := by
  have rem := varying_remainder f B x hf zero M cont
  have main := (M x).hasFDerivAt.comp x hf
  have sum := rem.add main
  rw [zero_add] at sum
  apply sum.congr_of_eventuallyEq
  filter_upwards with p
  change M p (f p)=(M p-M x) (f p)+M x (f p)
  simp only [ContinuousLinearMap.sub_apply,sub_add_cancel]

/-- The marked derivative commutes with both the true coordinate
change of the mark and the true change of equation frame. -/
theorem chart_change (f : P → D) (f' : P' → D') (u : P → P') (x : P)
    (hf : DifferentiableAt ℝ f x) (hf' : DifferentiableAt ℝ f' (u x)) (hu : DifferentiableAt ℝ u x)
    (zero : f x=0) (M : P → D →L[ℝ] D') (co : ContinuousAt M x)
    (same : (f' ∘ u) =ᶠ[𝓝 x] (fun p => M p (f p))) :
    (fderiv ℝ f' (u x)).comp (fderiv ℝ u x)=(M x).comp (fderiv ℝ f x) :=
  (hf'.hasFDerivAt.comp x hu.hasFDerivAt).unique
    ((frame_at_zero f _ x hf.hasFDerivAt zero M co).congr_of_eventuallyEq same)

/-- In a parameter-only variation the mark and the equation-frame
change are fixed. The statement holds on the full parameter germ;
its proof also covers parameter variations followed by a linear slice. -/
theorem parameter_change (f : P → D) (f' : P' → D') (u : P → P') (x : P)
    (hf : DifferentiableAt ℝ f x) (hf' : DifferentiableAt ℝ f' (u x)) (hu : DifferentiableAt ℝ u x)
    (M : D →L[ℝ] D') (same : (f' ∘ u) =ᶠ[𝓝 x] (M ∘ f)) :
    (fderiv ℝ f' (u x)).comp (fderiv ℝ u x)=M.comp (fderiv ℝ f x) :=
  (hf'.hasFDerivAt.comp x hu.hasFDerivAt).unique ((M.hasFDerivAt.comp x hf.hasFDerivAt).congr_of_eventuallyEq same)

#print axioms frame_at_zero
#print axioms chart_change
#print axioms parameter_change

end CriticalEmbedding.Coefficients.MarkedDerivativeNaturality
