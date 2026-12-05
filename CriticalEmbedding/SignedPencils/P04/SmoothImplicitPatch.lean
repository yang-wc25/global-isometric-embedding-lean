import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! A continuous root branch of a smooth family with invertible vertical
derivative is smooth at every nearby parameter with the same regularity.
This supplies a common smooth pivot neighborhood in manuscript lines 1954–1956. -/

namespace CriticalEmbedding.SignedPencils.P04

open Filter Topology
open scoped ContDiff

variable {E V Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace E] [CompleteSpace V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem smoothAt_implicit_branch (f : E × V → Y) (g : E → V) (a : E)
    (hf : ContDiffAt ℝ ∞ f (a,g a)) (hg : ContinuousAt g a)
    (hinv : (fderiv ℝ f (a,g a) ∘L ContinuousLinearMap.inr ℝ E V).IsInvertible)
    (hroot : ∀ᶠ x in 𝓝 a, f (x, g x) = 0) : ContDiffAt ℝ ∞ g a := by
  let ψ := hf.implicitFunction (by simp) hinv
  have hc : ContinuousAt (fun x => (x,g x)) a := continuousAt_id.prodMk hg
  have huniq := hc.tendsto.eventually (hf.eventually_apply_eq_iff_implicitFunction (by simp) hinv)
  have h0 := hroot.self_of_nhds
  have heq : g =ᶠ[𝓝 a] ψ := by
    filter_upwards [huniq,hroot] with x hx hx'
    exact ((hx.mp (hx'.trans h0.symm))).symm
  exact (hf.contDiffAt_implicitFunction (by simp) hinv).congr_of_eventuallyEq heq

/-- A branch smooth at the mark and solving the equation near it is smooth
on one common neighborhood when the equation is smooth there and its
vertical derivative is invertible at the mark. -/
theorem smoothNear_implicit_branch (f : E × V → Y) (g : E → V) (a : E)
    (hf : ∀ᶠ w in 𝓝 (a,g a), ContDiffAt ℝ ∞ f w)
    (hg : ContDiffAt ℝ ∞ g a)
    (hinv : (fderiv ℝ f (a,g a) ∘L ContinuousLinearMap.inr ℝ E V).IsInvertible)
    (hroot : ∀ᶠ x in 𝓝 a, f (x,g x) = 0) :
    ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ g x := by
  let u (x : E) := (x, g x)
  have hcont : ContinuousAt u a := continuousAt_id.prodMk hg.continuousAt
  have hcontD : ContinuousAt (fun w => fderiv ℝ f w ∘L ContinuousLinearMap.inr ℝ E V) (u a) :=
    (hf.self_of_nhds.continuousAt_fderiv (by simp)).clm_comp continuousAt_const
  have hInvNear := hcont.tendsto.eventually (hcontD.tendsto.eventually hinv.eventually_nhds)
  have hc₁ : ContDiffAt ℝ 1 g a := hg.of_le (by simp)
  have hcNear := hc₁.eventually (by simp)
  filter_upwards [hcont.tendsto.eventually hf,hcNear,hInvNear,eventually_eventually_nhds.mpr hroot]
    with x hfx hgx hix hrx
  exact smoothAt_implicit_branch f g x hfx hgx.continuousAt hix hrx

#print axioms smoothAt_implicit_branch
#print axioms smoothNear_implicit_branch

end CriticalEmbedding.SignedPencils.P04
